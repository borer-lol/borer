"""Regression cases for the repository's commit title check."""

from __future__ import annotations

import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from check import commits  # noqa: E402


class CommitTitles(unittest.TestCase):
    def test_summary_is_visible_and_has_no_final_period(self) -> None:
        self.assertEqual(commits.problems("(gate): check commit titles\n"), [])
        for summary in ("", "  ", "fix it. ", "fix\tit"):
            with self.subTest(summary=summary):
                self.assertTrue(commits.problems(f"(gate): {summary}"))

    def test_an_empty_message_does_not_hide_later_problems(self) -> None:
        log = (
            "abc\x1fauthor\x1f\0\n"
            "def\x1fauthor\x1f(gate): check\x1etitles\n\0\n"
            "fed\x1fauthor\x1f(docs): \n\0\n"
        )
        with (
            mock.patch.object(commits, "git", return_value=mock.Mock(returncode=0, stdout=log)),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            self.assertEqual(commits.main(["base"]), 1)
        self.assertIn("abc (empty title)", out.getvalue())
        self.assertIn("title is not plain ASCII", out.getvalue())
        self.assertIn("title has no summary", out.getvalue())
        self.assertIn("3 after base, 3 problems", out.getvalue())


if __name__ == "__main__":
    unittest.main()
