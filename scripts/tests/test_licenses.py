"""Tests of fallback license texts in scripts/dev/licenses.py."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from dev import licenses  # noqa: E402


class Fallback(unittest.TestCase):
    """Crates without license files use the available rust-docs texts."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="licenses-test-")
        self.addCleanup(tmp.cleanup)
        self.known = Path(tmp.name) / "rust-docs"
        self.known.mkdir()
        self.missing: list[str] = []

    def section(self, expression: str | None) -> str:
        package = {
            "name": "example",
            "version": "1.0.0",
            "manifest_path": str(self.known.parent / "Cargo.toml"),
            "source": "registry",
            "license": expression,
        }
        return licenses.crate_section(package, [], self.missing, self.known)

    def test_absent_text_is_named_in_the_entry_and_warning(self) -> None:
        section = self.section("0BSD")
        self.assertIn("rust-docs has no text for 0BSD.", section)
        self.assertEqual(self.missing, ["example 1.0.0 (rust-docs has no text for 0BSD)"])

    def test_missing_texts_do_not_hide_available_ones(self) -> None:
        (self.known / "MIT.txt").write_text("available text", encoding="utf-8")
        section = self.section("Zlib OR MIT OR 0BSD")
        self.assertIn("rust-docs has no text for 0BSD, Zlib.", section)
        self.assertIn("== MIT.txt ==\n\navailable text\n", section)

    def test_unstated_license_has_no_invented_identifiers(self) -> None:
        section = self.section(None)
        self.assertIn("license: not stated", section)
        self.assertNotIn("rust-docs has no text for", section)


if __name__ == "__main__":
    unittest.main()
