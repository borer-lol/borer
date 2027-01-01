"""Tests of worktree targets, caching and partial golden results in scripts/gate.py."""

from __future__ import annotations

import contextlib
import dataclasses
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

import gate  # noqa: E402


class Fixture(unittest.TestCase):
    """A temporary directory per test."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="gate-test-")
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def golden_step(self, corpus: Path) -> gate.Step:
        """The gate's golden step as planned with `BORER_GOLDEN_CORPUS` at
        `corpus`, reading only golden.py from the checkout so a key is quick."""
        with (
            mock.patch.dict(os.environ, {"BORER_GOLDEN_CORPUS": str(corpus)}),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            _, rest = gate.plan(False, False, str(self.tmp / "target"), True)
        step = next(s for s in rest if s.name == "golden")
        return dataclasses.replace(step, inputs=("scripts/run/golden.py",))


class SharedTarget(Fixture):
    """Linked worktrees keep separate builds even with identical checkout names."""

    def test_same_named_checkouts_use_their_git_directories(self) -> None:
        common = self.tmp / "main" / ".git"
        for name in ("borer", "borer2"):
            root = self.tmp / name / "borer"
            git_dir = common / "worktrees" / name
            with (
                self.subTest(name=name),
                mock.patch.object(gate, "ROOT", root),
                mock.patch.object(gate, "git", side_effect=[str(git_dir), str(common)]),
            ):
                expected = common.parent / "target" / "gate-worktrees" / name
                self.assertEqual(gate.shared_target(), str(expected))

    def test_builds_stay_out_of_the_worktree_source_directory(self) -> None:
        main = self.tmp / "main"
        root = main / "target-worktrees" / "topic"
        common = main / ".git"
        git_dir = common / "worktrees" / root.name
        with (
            mock.patch.object(gate, "ROOT", root),
            mock.patch.object(gate, "git", side_effect=[str(git_dir), str(common)]),
        ):
            target = Path(gate.shared_target())
        self.assertFalse(target.is_relative_to(root))
        self.assertTrue(target.is_relative_to(main / "target"))

    def test_main_checkout_keeps_the_default_target(self) -> None:
        with mock.patch.object(gate, "git", return_value=str(self.tmp / ".git")):
            self.assertIsNone(gate.shared_target())


class DisabledCache(Fixture):
    """A gate without caching runs all steps without reading files for cache keys."""

    def test_check_and_no_cache_never_collect_inputs(self) -> None:
        for flag in ("--check", "--no-cache"):
            fmt = gate.Step("fmt", ["fmt"], inputs=gate.RUST, rewrites=flag == "--no-cache")
            tests = gate.Step("test", ["test"], inputs=gate.RUST)
            with (
                self.subTest(flag=flag),
                mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": str(self.tmp)}),
                mock.patch.object(gate, "plan", return_value=([fmt], [tests])),
                mock.patch.object(gate.Runner, "run", return_value=gate.Outcome.PASSED) as run,
                mock.patch.object(gate, "Inputs") as inputs,
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
            ):
                self.assertEqual(gate.main([flag]), 0)
                self.assertEqual(run.call_args_list, [mock.call(fmt), mock.call(tests)])
                inputs.assert_not_called()


class GoldenKey(Fixture):
    """The golden step's key covers the corpus folder and each file's bytes."""

    def test_the_key_holds_while_nothing_changes(self) -> None:
        step = self.golden_step(self.tmp)
        (self.tmp / "notepad.exe").write_bytes(b"notepad")
        self.assertEqual(gate.Inputs().key(step), gate.Inputs().key(step))

    def test_a_corpus_file_that_appears_changes_the_key(self) -> None:
        step = self.golden_step(self.tmp)
        before = gate.Inputs().key(step)
        (self.tmp / "sqlite3.x64.dll").write_bytes(b"sqlite3")
        self.assertNotEqual(gate.Inputs().key(step), before)

    def test_new_bytes_of_the_same_size_and_time_change_the_key(self) -> None:
        pdb = self.tmp / "notepad.pdb"
        pdb.write_bytes(b"pdb one")
        st = pdb.stat()
        step = self.golden_step(self.tmp)
        before = gate.Inputs().key(step)
        pdb.write_bytes(b"pdb two")
        os.utime(pdb, ns=(st.st_atime_ns, st.st_mtime_ns))
        self.assertEqual((pdb.stat().st_size, pdb.stat().st_mtime_ns), (7, st.st_mtime_ns))
        self.assertNotEqual(gate.Inputs().key(step), before)

    def test_another_corpus_folder_changes_the_key(self) -> None:
        one, two = self.tmp / "one", self.tmp / "two"
        for folder in (one, two):
            folder.mkdir()
            (folder / "notepad.exe").write_bytes(b"notepad")
        self.assertNotEqual(
            gate.Inputs().key(self.golden_step(one)), gate.Inputs().key(self.golden_step(two))
        )


class GoldenOutcome(Fixture):
    """A golden run that skipped a binary is not cached and is named last."""

    def run_golden(self, last: str, code: int) -> tuple[str, gate.Cache, gate.Runner, str]:
        """Schedules the golden step with a command that prints `last` and
        exits `code`; returns the failed step, the cache, the runner and the key."""
        step = dataclasses.replace(
            self.golden_step(self.tmp / "corpus"),
            cmd=[sys.executable, "-c", f"print({last!r}); raise SystemExit({code})"],
        )
        runner = gate.Runner(self.tmp / "logs", strict=False)
        cache = gate.Cache(str(self.tmp / "cache.json"), True)
        inputs = gate.Inputs()
        with contextlib.redirect_stdout(io.StringIO()):
            failed = gate.schedule([step], runner, cache, inputs, False)
        return failed, cache, runner, inputs.key(step) or ""

    def test_an_all_skip_pass_is_not_cached_and_is_named(self) -> None:
        line = "compared 0 of 3 binaries (no corpus at C:/bench/corpus)"
        failed, cache, runner, _ = self.run_golden(line, 3)
        self.assertEqual((failed, cache.passed), ("", {}))
        self.assertEqual(
            gate.passed_line(1140, runner.notes),
            "GATE OK (1140s); golden compared 0 of 3 binaries (no corpus at C:/bench/corpus)",
        )

    def test_a_partly_skipped_pass_is_not_cached_and_is_named(self) -> None:
        line = "compared 1 of 3 binaries (skipped msvcrt32, sqlite3)"
        failed, cache, runner, _ = self.run_golden(line, 3)
        self.assertEqual((failed, cache.passed), ("", {}))
        self.assertEqual(
            gate.passed_line(1140, runner.notes),
            "GATE OK (1140s); golden compared 1 of 3 binaries (skipped msvcrt32, sqlite3)",
        )

    def test_a_full_pass_is_cached_and_the_line_is_plain(self) -> None:
        failed, cache, runner, key = self.run_golden("compared 3 of 3 binaries", 0)
        self.assertEqual((failed, cache.passed), ("", {"golden": key}))
        self.assertEqual(gate.passed_line(1140, runner.notes), "GATE OK (1140s)")

    def test_status_3_without_the_tally_line_fails(self) -> None:
        failed, cache, runner, _ = self.run_golden("Fatal Python error: Aborted", 3)
        self.assertEqual((failed, cache.passed, runner.notes), ("golden", {}, {}))

    def test_a_difference_fails_and_is_not_cached(self) -> None:
        failed, cache, runner, _ = self.run_golden("compared 3 of 3 binaries", 1)
        self.assertEqual((failed, cache.passed, runner.notes), ("golden", {}, {}))


class TestFolders(unittest.TestCase):
    """Every folder of `tests/` is an input of the steps that read it."""

    def test_each_folder_belongs_to_one_group(self) -> None:
        for folder in (gate.ROOT / "tests").iterdir():
            if not folder.is_dir():
                continue
            path = f"tests/{folder.name}/x"
            groups = [
                name
                for name, inputs in (
                    ("RUST", gate.RUST),
                    ("APP", gate.APP),
                    ("SCRIPTS", gate.SCRIPTS),
                )
                if path.startswith(inputs)
            ]
            expected = {"app": ["APP"], "scripts": ["SCRIPTS"]}.get(folder.name, ["RUST"])
            self.assertEqual(groups, expected, folder.name)


if __name__ == "__main__":
    unittest.main()
