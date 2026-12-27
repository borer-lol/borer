"""Tests of scripts/harness/process.py on small Python processes."""

from __future__ import annotations

import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from harness import process  # noqa: E402

HELD = 64 << 20
"""Bytes the measured process holds, well over what Python itself needs."""

PARENT = """
import subprocess, sys, time
subprocess.Popen([sys.executable, "-c",
    "import sys, time; time.sleep(3); open(sys.argv[1], 'w').close()", sys.argv[1]])
time.sleep(60)
"""
"""A process whose child leaves a file behind if it is left alive."""


class Run(unittest.TestCase):
    """`run`: what it reads back, and that nothing outlives it."""

    def test_output_and_peak_are_the_child_s(self) -> None:
        code = f"import sys; x = bytearray({HELD}); print('out'); print('err', file=sys.stderr); sys.exit(3)"
        done = process.run([sys.executable, "-c", code], 60)
        self.assertEqual((done.code, done.out, done.err), (3, "out\n", "err\n"))
        self.assertGreater(done.usage.resident, HELD)
        self.assertEqual(done.usage.private is None, sys.platform != "win32")
        self.assertGreater(done.wall, 0)

    def test_a_late_process_ends_with_its_children(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            left = Path(folder) / "left"
            with self.assertRaisesRegex(SystemExit, "ran past 1 s"):
                process.run([sys.executable, "-c", PARENT, str(left)], 1)
            time.sleep(3)
            self.assertFalse(left.exists())

    def test_an_interrupt_ends_the_process(self) -> None:
        procs = []

        def interrupted(proc, _limit):
            procs.append(proc)
            raise KeyboardInterrupt

        with (
            mock.patch.object(process, "_finished", interrupted),
            self.assertRaises(KeyboardInterrupt),
        ):
            process.run([sys.executable, "-c", "import time; time.sleep(60)"], 60)
        self.assertIsNotNone(procs[0].poll())


class Isolated(unittest.TestCase):
    """`isolated`: no cache of the machine and no caller's pack reaches borer."""

    def test_every_cache_is_inside(self) -> None:
        with mock.patch.dict("os.environ", {"BORER_PACKS": "x", "BORER_RAW": "1", "KEPT": "1"}):
            env = process.isolated(Path("scratch"))
        self.assertNotIn("BORER_PACKS", env)
        self.assertNotIn("BORER_RAW", env)
        self.assertEqual(env["KEPT"], "1")
        for name in ("BORER_CACHE_DIR", "BORER_SYMCACHE", "LOCALAPPDATA", "XDG_CACHE_HOME"):
            self.assertEqual(Path(env[name]).parts[0], "scratch", name)


if __name__ == "__main__":
    unittest.main()
