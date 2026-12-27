"""Checks the build selected by the scripts without launching a process."""

from __future__ import annotations

import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from harness import client, root  # noqa: E402
from run import determinism  # noqa: E402


class BuildPath(unittest.TestCase):
    def test_explicit_target_ignores_stale_checkout_binary(self) -> None:
        name = "borer.exe" if os.name == "nt" else "borer"
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(root, "ROOT", Path(tmp)):
            old = Path(tmp, "target", "release", name)
            old.parent.mkdir(parents=True)
            old.touch()
            fresh = Path(tmp, "custom", "debug", name)
            fresh.parent.mkdir(parents=True)
            fresh.touch()
            with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": str(fresh.parent.parent)}):
                self.assertEqual(client.pick_exe([]), str(fresh))
            with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": ""}):
                self.assertEqual(client.pick_exe([]), str(old))

    def test_missing_explicit_binary_never_substitutes_another_build(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(root, "ROOT", Path(tmp)):
            fallback = Path(tmp, "target", "debug", "borer")
            fallback.parent.mkdir(parents=True)
            fallback.touch()
            missing = str(Path(tmp, "missing"))
            with (
                mock.patch.object(determinism, "entry_of", side_effect=AssertionError) as entry,
                contextlib.redirect_stdout(io.StringIO()) as out,
            ):
                self.assertEqual(determinism.main([missing]), 1)
            entry.assert_not_called()
            self.assertIn(missing, out.getvalue())
