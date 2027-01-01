"""Tests of declared and fallback license texts in scripts/dev/licenses.py."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from dev import licenses  # noqa: E402


class CrateSection(unittest.TestCase):
    """Crates use their own license files before the available rust-docs texts."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="licenses-test-")
        self.addCleanup(tmp.cleanup)
        self.crate = Path(tmp.name) / "example"
        self.crate.mkdir()
        self.known = Path(tmp.name) / "rust-docs"
        self.known.mkdir()
        self.bundled: list[str] = []
        self.missing: list[str] = []

    def section(self, expression: str | None, declared: str | None = None) -> str:
        package = {
            "name": "example",
            "version": "1.0.0",
            "manifest_path": str(self.crate / "Cargo.toml"),
            "source": "registry",
            "license": expression,
            "license_file": declared,
        }
        return licenses.crate_section(package, self.bundled, self.missing, self.known)

    def test_shared_root_license_is_included_alongside_bundled_text(self) -> None:
        shared = self.crate.parent / "LICENSE-GPL"
        shared.write_text("shared text", encoding="utf-8")
        try:
            (self.crate / "LICENSE-GPL").symlink_to(Path("..") / shared.name)
        except (OSError, NotImplementedError) as error:
            self.skipTest(f"file symlinks unavailable: {error}")
        (self.crate / "fonts.txt").write_text("font text", encoding="utf-8")
        self.bundled.append("fonts.txt")
        section = self.section("GPL-3.0-or-later")
        self.assertIn("== LICENSE-GPL ==\n\nshared text\n", section)
        self.assertIn("== fonts.txt ==\n\nfont text\n", section)

    def test_nested_declared_file_supplies_the_actual_text(self) -> None:
        (self.crate / "legal").mkdir()
        (self.crate / "legal" / "MIT").write_text("crate text", encoding="utf-8")
        (self.known / "MIT.txt").write_text("fallback text", encoding="utf-8")
        section = self.section(None, "legal/MIT")
        self.assertIn("== legal/MIT ==\n\ncrate text\n", section)
        self.assertNotIn("fallback text", section)
        self.assertEqual(self.missing, [])

    def test_declared_root_file_is_relative_and_included_once(self) -> None:
        path = self.crate / "LICENSE"
        path.write_text("crate text", encoding="utf-8")
        section = self.section(None, str(path))
        self.assertIn("license: LICENSE\n", section)
        self.assertEqual(section.count("== LICENSE =="), 1)
        self.assertNotIn(str(self.crate), section)

    def test_outside_file_and_path_are_excluded(self) -> None:
        outside = self.crate.parent / "other.txt"
        outside.write_text("outside text", encoding="utf-8")
        for declared in ("../other.txt", str(outside)):
            with self.subTest(declared=declared):
                section = self.section(None, declared)
                self.assertNotIn("outside text", section)
                self.assertNotIn(declared, section)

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
