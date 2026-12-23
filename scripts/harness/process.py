"""Child processes that end when they should, and what each one cost."""

from __future__ import annotations

import contextlib
import os
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import NamedTuple

POLL_S = 0.5
"""How often a wait on Windows looks for Ctrl-C, in seconds."""

OWN_GROUP: dict = {} if sys.platform == "win32" else {"start_new_session": True}
"""Popen arguments that let `end` reach everything the process starts."""


def end(proc: subprocess.Popen) -> None:
    """Kills a process, started with `OWN_GROUP`, and everything it started."""
    if sys.platform == "win32":
        subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True)
    else:
        with contextlib.suppress(OSError):
            os.killpg(proc.pid, signal.SIGKILL)


def isolated(cache: Path) -> dict[str, str]:
    """borer's environment with every cache in `cache`, packs and the update check off."""
    env = {
        k: v for k, v in os.environ.items() if k not in {"BORER_PACKS", "BORER_BUDGET", "BORER_RAW"}
    }
    return env | {
        "BORER_BUDGET": "0",
        "BORER_CACHE_DIR": str(cache / "index"),
        "BORER_SYMCACHE": str(cache / "symsrv"),
        "LOCALAPPDATA": str(cache),
        "XDG_CACHE_HOME": str(cache),
        "BORER_AUTO_PACKS": "0",
        "BORER_NO_UPDATE_CHECK": "1",
    }


class Usage(NamedTuple):
    """What a finished process used, as the system counted it."""

    cpu: int
    """User plus kernel time, in nanoseconds."""
    private: int | None
    """Most private bytes committed; None where the system keeps no such peak."""
    resident: int
    """Most bytes resident: the peak working set on Windows, the maximum
    resident set elsewhere."""


class Done(NamedTuple):
    """How a process ended."""

    code: int
    out: str
    err: str
    wall: int
    """From its start to its end, in nanoseconds."""
    usage: Usage


def run(
    argv: list[str],
    limit: float,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    show_errors: bool = False,
) -> Done:
    """Runs a process to its end and measures it.

    One that runs past `limit` seconds is killed with everything it started
    and ends this script; so does Ctrl-C. `show_errors` leaves its stderr on
    the terminal.
    """
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.perf_counter_ns()
        proc = subprocess.Popen(
            argv,
            cwd=cwd,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=out,
            stderr=None if show_errors else err,
            **OWN_GROUP,
        )
        try:
            usage = _finished(proc, limit)
        except subprocess.TimeoutExpired:
            end(proc)
            proc.wait()
            raise SystemExit(f"{' '.join(argv)} ran past {limit:g} s and was stopped") from None
        except BaseException:
            end(proc)
            proc.wait()
            raise
        wall = time.perf_counter_ns() - start
        texts = []
        for f in (out, err):
            f.seek(0)
            texts.append(f.read().decode("utf-8", "replace").replace("\r\n", "\n"))
        return Done(proc.returncode, *texts, wall, usage)


if sys.platform == "win32":
    import ctypes
    from ctypes import wintypes

    class _Memory(ctypes.Structure):
        """`PROCESS_MEMORY_COUNTERS`."""

        _fields_ = [
            ("size", wintypes.DWORD),
            ("faults", wintypes.DWORD),
            ("peak_working_set", ctypes.c_size_t),
            ("working_set", ctypes.c_size_t),
            ("peak_paged_pool", ctypes.c_size_t),
            ("paged_pool", ctypes.c_size_t),
            ("peak_nonpaged_pool", ctypes.c_size_t),
            ("nonpaged_pool", ctypes.c_size_t),
            ("commit", ctypes.c_size_t),
            ("peak_commit", ctypes.c_size_t),
        ]

    _kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    _kernel32.K32GetProcessMemoryInfo.argtypes = [
        wintypes.HANDLE,
        ctypes.POINTER(_Memory),
        wintypes.DWORD,
    ]
    _kernel32.GetProcessTimes.argtypes = [wintypes.HANDLE, *[ctypes.POINTER(wintypes.FILETIME)] * 4]

    def _finished(proc: subprocess.Popen, limit: float) -> Usage:
        """Waits for a process and reads its counters, which its open handle keeps."""
        deadline = time.monotonic() + limit
        while True:
            try:
                proc.wait(POLL_S)
                break
            except subprocess.TimeoutExpired:
                if time.monotonic() > deadline:
                    raise
        handle = int(proc._handle)
        memory = _Memory(size=ctypes.sizeof(_Memory))
        times = [wintypes.FILETIME() for _ in range(4)]
        if not _kernel32.K32GetProcessMemoryInfo(handle, ctypes.byref(memory), memory.size):
            raise ctypes.WinError(ctypes.get_last_error())
        if not _kernel32.GetProcessTimes(handle, *map(ctypes.byref, times)):
            raise ctypes.WinError(ctypes.get_last_error())
        ticks = sum((t.dwHighDateTime << 32) + t.dwLowDateTime for t in times[2:])
        return Usage(ticks * 100, memory.peak_commit, memory.peak_working_set)

else:

    def _finished(proc: subprocess.Popen, limit: float) -> Usage:
        """Waits for a process and reads what it used."""
        late = threading.Event()

        def stop() -> None:
            """Kills a process past its limit."""
            late.set()
            end(proc)

        timer = threading.Timer(limit, stop)
        timer.start()
        try:
            _, status, used = os.wait4(proc.pid, 0)
        finally:
            timer.cancel()
        proc.returncode = os.waitstatus_to_exitcode(status)
        if late.is_set():
            raise subprocess.TimeoutExpired(proc.args, limit)
        unit = 1 if sys.platform == "darwin" else 1024
        return Usage(round((used.ru_utime + used.ru_stime) * 1e9), None, used.ru_maxrss * unit)
