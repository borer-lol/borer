"""Waiting for a machine that does nothing else, before a measurement."""

from __future__ import annotations

import math
import sys
import time

import psutil

COMPILERS = {
    "cargo.exe",
    "rustc.exe",
    "clippy-driver.exe",
    "link.exe",
    "lld-link.exe",
    "rust-lld.exe",
    "cl.exe",
    "cargo",
    "rustc",
    "clippy-driver",
}
"""Processes that mean another build is running on the machine."""


STEP_S = 30
"""How long to sleep between two looks, in seconds."""
SAY_S = 300
"""How often a wait says it still waits, in seconds."""


def compilers() -> list[str]:
    """The compiler processes running now."""
    names = set()
    for p in psutil.process_iter(["name"]):
        name = (p.info["name"] or "").lower()
        if name in COMPILERS:
            names.add(name)
    return sorted(names)


def quiet(idle_pct: float, wait: bool = True, limit: float = math.inf) -> float:
    """Waits until no compiler runs and CPU is under idle_pct; returns that CPU %.

    Without `wait` it only reads the CPU %. Past `limit` seconds it raises
    `TimeoutError`, naming what kept the machine busy.
    """
    start = said = time.monotonic()
    while True:
        busy = compilers()
        cpu = psutil.cpu_percent(interval=3)
        if not wait or (not busy and cpu < idle_pct):
            return cpu
        now = time.monotonic()
        load = f"cpu {cpu}%, compilers: {', '.join(busy) or 'none'}"
        if now - start >= limit:
            raise TimeoutError(f"the machine was not quiet within {limit:g} s: {load}")
        if said == start or now - said >= SAY_S:
            print(f"  waiting for a quiet machine: {load}", file=sys.stderr, flush=True)
            said = now
        time.sleep(min(STEP_S, max(limit - (now - start), 0)))
