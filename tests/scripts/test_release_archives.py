"""Release archive selection from SHA256SUMS for all three package formats."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from dev import packages  # noqa: E402

WINDOWS = "borer-v0.3.4-x86_64-pc-windows-msvc.zip"
DIGEST = "af" * 32


class ReleaseArchives(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.assets = Path(tmp.name)

    def write_sums(self, windows: str) -> None:
        lines = [
            windows,
            f"{DIGEST}  borer-v0.3.4-x86_64-unknown-linux-gnu.tar.gz",
            f"{DIGEST}  borer-v0.3.4-x86_64-apple-darwin.tar.gz",
            f"{DIGEST}  borer-v0.3.4-aarch64-apple-darwin.tar.gz",
            f"{DIGEST}  borer-app-v0.3.4-x86_64-pc-windows-msvc.msi",
        ]
        (self.assets / "SHA256SUMS").write_text("\n".join(lines), encoding="utf-8")

    def test_binary_marker_and_uppercase_digest(self) -> None:
        self.write_sums(f"{DIGEST.upper()} *{WINDOWS}")
        version, archives = packages.release(self.assets)
        self.assertEqual(version, "0.3.4")
        self.assertEqual(archives["x86_64-pc-windows-msvc"], (WINDOWS, DIGEST))

    def test_conflicting_checksums_do_not_overwrite_each_other(self) -> None:
        self.write_sums(f"{DIGEST} *{WINDOWS}\n{'b' * 64}  {WINDOWS}")
        with self.assertRaisesRegex(SystemExit, "2 archives for x86_64-pc-windows-msvc"):
            packages.release(self.assets)

    def test_invalid_rows_stop_before_writing_manifests(self) -> None:
        out = self.assets / "out"
        for row, error in (
            (DIGEST, "line 1"),
            (f"{DIGEST[:-1]}  {WINDOWS}", "invalid SHA-256"),
            (f"{'z' * 64}  {WINDOWS}", "invalid SHA-256"),
            (f"{DIGEST}  {WINDOWS.replace('.zip', '.tar.gz')}", "expected a .zip"),
        ):
            with self.subTest(row=row):
                self.write_sums(row)
                with self.assertRaisesRegex(SystemExit, error):
                    packages.manifests(self.assets, out)
                self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
