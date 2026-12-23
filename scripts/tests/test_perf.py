"""Tests of scripts/run/perf.py and the verdict rule it judges by, over made-up
runs: nothing is built, started or timed."""

from __future__ import annotations

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from harness.process import Done, Usage  # noqa: E402
from harness.root import ROOT  # noqa: E402
from harness.verdict import Word, in_turn, judge  # noqa: E402
from run import perf  # noqa: E402


def row(size: int, cpu: int, answer: str = "a", **counts: int) -> perf.Row:
    """A row of the scenario `area/case` whose wall time is its processor time."""
    heap = {"blocks": None, "bytes": None, "peak": None} | counts
    return perf.Row("area/case", "steps", size, 3, cpu, cpu, cpu, cpu, answer=answer, **heap)


class Rule(unittest.TestCase):
    """`judge`: one case per word."""

    def word(self, *pairs: tuple[float, float]) -> Word:
        """The word the pairs get."""
        return judge(list(pairs)).word

    def test_slower(self) -> None:
        v = judge([(100, 120), (110, 130), (105, 125), (120, 118)])
        self.assertEqual((v.before, v.after, v.word), (100, 118, Word.SLOWER))
        self.assertAlmostEqual(v.ratio, 1.18)

    def test_faster(self) -> None:
        self.assertIs(self.word((120, 100), (130, 110), (125, 105), (118, 120)), Word.FASTER)

    def test_same(self) -> None:
        self.assertIs(self.word((100, 101), (103, 100), (150, 149)), Word.SAME)

    def test_noisy_when_the_pairs_disagree(self) -> None:
        self.assertIs(self.word((100, 120), (200, 121), (100, 190), (190, 125)), Word.NOISY)

    def test_noisy_when_only_the_least_moved(self) -> None:
        self.assertIs(self.word((100, 130), (130, 130), (131, 130)), Word.NOISY)

    def test_noisy_on_too_few_pairs(self) -> None:
        self.assertIs(self.word((100, 200), (100, 200)), Word.NOISY)

    def test_noise_that_could_hide_a_loss_is_told_from_noise_that_could_not(self) -> None:
        small = [(100, 106), (100, 94), (100, 107), (100, 95)]
        large = [(100, 130), (100, 95), (100, 125), (100, 96)]
        repeated = [(100, 94)] * 6 + [(100, 106)] * 3 + [(100, 130)] * 3
        for pairs, hides in ((small, False), (large, True), (small[:2], True), (repeated, True)):
            v = judge(pairs)
            self.assertEqual((v.word, v.could_hide), (Word.NOISY, hides), pairs)

    def test_sides_take_turns_starting(self) -> None:
        order: list[str] = []
        pairs = in_turn(
            range(3), lambda: order.append("old") or "o", lambda: order.append("new") or "n"
        )
        self.assertEqual(list(pairs), [("o", "n")] * 3)
        self.assertEqual(order, ["old", "new", "new", "old", "old", "new"])


class Rows(unittest.TestCase):
    """Reading, growing and comparing rows."""

    def test_rows_are_read_with_and_without_counts(self) -> None:
        text = (
            "# scenario\tunit\n"
            "load/pe\tfunctions\t10\t7\t1\t2\t3\t4\t5\t6\t7\tff\n"
            "load/pe\tfunctions\t20\t7\t1\t2\t3\t4\t-\t-\t-\tfe\n"
        )
        self.assertEqual(
            perf.rows_of(text),
            [
                perf.Row("load/pe", "functions", 10, 7, 1, 2, 3, 4, 5, 6, 7, "ff"),
                perf.Row("load/pe", "functions", 20, 7, 1, 2, 3, 4, None, None, None, "fe"),
            ],
        )

    def test_a_square_shows(self) -> None:
        line = [row(100, 10**6), row(400, 4 * 10**6)]
        square = [row(100, 10**6), row(400, 16 * 10**6)]
        self.assertAlmostEqual(perf.growths(line)["area/case"], 1)
        self.assertAlmostEqual(perf.growths(square)["area/case"], 2)
        self.assertIn("2.00 !", perf.report(square))
        self.assertNotIn("!", perf.report(line))

    def test_no_growth_is_read_off_quick_sizes_or_files(self) -> None:
        self.assertEqual(perf.growths([row(100, 10), row(400, 160)]), {})
        files = [row(k, 10**6)._replace(unit="file") for k in (0, 1)]
        self.assertEqual(perf.growths(files), {})

    def compared(self, old: perf.Row, new: perf.Row, pairs: int = 3) -> list[perf.Change]:
        """The changes between equal runs of both sides, one of them counting."""
        heap = {"blocks": 1, "bytes": 1, "peak": 1000}
        counts = [
            r._replace(**{k: getattr(r, k) or v for k, v in heap.items()}) for r in (old, new)
        ]
        return perf.compared([([old], [new])] * pairs, [([counts[0]], [counts[1]])])

    def test_a_different_answer_is_worse_than_any_speed(self) -> None:
        out = self.compared(row(1, 100), row(1, 50, answer="b"))
        self.assertEqual(
            [c.word for c in out if c.word not in ("faster", "same")], ["DIFFERENT ANSWER"]
        )
        self.assertEqual(perf.status(out), 1)
        self.assertIn("DIFFERENT ANSWER", perf.changes(out[::-1]).splitlines()[1])

    def test_the_answer_of_every_run_counts(self) -> None:
        same = ([row(1, 100)], [row(1, 100)])
        late = ([row(1, 100)], [row(1, 100, answer="b")])
        counted = [row(1, 100, a, blocks=1, bytes=1, peak=1) for a in "ab"]
        fine = ([counted[0]], [counted[0]])
        for runs, counts in (
            ([same, same, late], [fine]),
            ([same] * 3, [([counted[0]], [counted[1]])]),
            ([same] * 3, [fine, ([counted[1]], [counted[0]])]),
        ):
            out = perf.compared(runs, counts)
            self.assertEqual((out[0].what, perf.status(out)), ("answer", 1))

    def test_status_tells_worse_unsure_and_fine_apart(self) -> None:
        def status(after: int, pairs: int = 3, peak: int = 1000) -> int:
            return perf.status(self.compared(row(1, 100), row(1, after, peak=peak), pairs))

        self.assertEqual(status(100), 0)
        self.assertEqual(status(50), 0)
        self.assertEqual(status(200), 1)
        self.assertEqual(status(100, peak=1100), 1)
        self.assertEqual(status(100, pairs=2), 2)

    def test_nothing_compared_is_no_pass(self) -> None:
        self.assertEqual(perf.status([]), 2)
        one, two = ([row(k, 100, blocks=1, bytes=1, peak=1) for k in ks] for ks in ((1,), (1, 2)))
        for pair in ((one, two), (two, one), ([], one)):
            self.assertEqual(perf.status(perf.compared([pair] * 3, [pair])), 2)

    def test_a_scenario_on_one_side_is_no_pass(self) -> None:
        for there, sides in (("old", ("ran", "missing")), ("new", ("missing", "ran"))):

            def names(exe: Path, there: str = there) -> list[str]:
                return ["load/pe"] if exe.name == there else []

            with mock.patch.object(perf, "listed", names):
                out = perf.paired(Path("old"), Path("new"), [])
            self.assertEqual([(c.case, c.before, c.after) for c in out], [("load/pe", *sides)])
            self.assertEqual(perf.status(out), 2)


class Settled(unittest.TestCase):
    """`settled`: what is measured once more, and what of it counts."""

    @staticmethod
    def change(what: str, word: str, is_open: bool) -> perf.Change:
        """A row of the case `c`."""
        return perf.Change(
            "c", what, "", "", 1, word, word in ("larger", "DIFFERENT ANSWER"), is_open, is_open
        )

    def test_only_open_rows_are_replaced(self) -> None:
        first = [self.change("wall ms", "same", False), self.change("peak heap", "larger", True)]
        again = [self.change("wall ms", "slower", False), self.change("peak heap", "same", False)]
        out = perf.settled(first, lambda: again)
        self.assertEqual([c.word for c in out], ["same", "same"])

    def test_nothing_open_is_not_measured_again(self) -> None:
        first = [self.change("wall ms", "same", False)]
        self.assertIs(perf.settled(first, self.fail), first)

    def test_an_answer_that_changes_in_the_repeat_counts(self) -> None:
        first = [self.change("wall ms", "noisy", True)]
        again = [self.change("answer", "DIFFERENT ANSWER", False), *first]
        out = perf.settled(first, lambda: again)
        self.assertEqual(perf.status(out), 1)


class Names(unittest.TestCase):
    """Scenario patterns and labels."""

    def test_a_pattern_is_a_part_or_a_glob(self) -> None:
        names = ["load/pe", "load/elf", "decompile/pe"]
        self.assertEqual(perf.wanted(names, []), names)
        self.assertEqual(perf.wanted(names, ["load/"]), ["load/pe", "load/elf"])
        self.assertEqual(perf.wanted(names, ["*/pe"]), ["load/pe", "decompile/pe"])
        self.assertEqual(perf.wanted(names, ["none"]), [])

    def test_a_label_leaves_judge_its_own_directories(self) -> None:
        for label in (*perf.OWN, "Build", "WORKTREE", "commits."):
            with self.assertRaises(SystemExit):
                perf.kept(label)

    def test_a_label_names_one_directory(self) -> None:
        self.assertEqual(perf.kept("before-1.2").name, "before-1.2")
        for label in ("", "..", "a/b", "a\\b", "-x", "a."):
            with self.assertRaises(SystemExit):
                perf.kept(label)


class Why(unittest.TestCase):
    """Reading the engine's marks."""

    def test_only_marks_of_the_measured_part_count(self) -> None:
        text = (
            "borer timing: load parse 9ms\nperf marks begin\n"
            "borer timing: load parse 1.5ms\nborer timing: load parse 500µs\n"
            "borer timing: load finish 20ns\nperf marks end\nborer timing: load parse 9s\n"
        )
        spent = perf.spent(text)
        self.assertEqual(spent, {"load parse": (2, 2e6), "load finish": (1, 20.0)})

    def test_steps_are_the_difference_of_the_tables(self) -> None:
        head = "# step\truns\ttotal_ms\tmean_us\tshare_pct\n"
        text = (
            f"# steps before\n{head}lift\t2\t1.0\t500.0\t100.0\n\n"
            f"# steps after\n{head}lift\t5\t4.0\t800.0\t80.0\npolish\t1\t1.0\t1.0\t20.0\n\n"
            "# wall_ns\t1\tsteps\t1\t5\n"
        )
        self.assertEqual(perf.stepped(text), {"lift": (3, 3e6), "polish": (1, 1e6)})


def ran(answer: bytes = b"a", code: int = 0, ms: int = 100, private: int | None = 1000):
    """One run of borer that took `ms` milliseconds."""
    usage = Usage(ms * 10**6, private, 2000)
    return perf.Whole(Done(code, "", "", ms * 10**6, usage), answer)


class WholeFiles(unittest.TestCase):
    """Comparing runs of borer on a whole file."""

    def words(self, old: perf.Whole, new: perf.Whole) -> dict[str, str]:
        """Each cost's verdict over three equal pairs."""
        return {c.what: c.word for c in perf.whole_changes("info x", [(old, new)] * 3)}

    def test_an_index_differs_only_in_the_build_key(self) -> None:
        head, body = bytes(range(20)), b"records"
        old, new = (head + key * 8 + body for key in (b"o", b"n"))
        self.assertEqual(perf.unkeyed(old), head + body)
        self.assertEqual(perf.unkeyed(old), perf.unkeyed(new))
        self.assertNotEqual(perf.unkeyed(old), perf.unkeyed(new + b"!"))

    def test_every_cost_is_called_apart(self) -> None:
        self.assertEqual(
            self.words(ran(), ran(ms=50, private=2000)),
            {
                "wall ms": "faster",
                "cpu ms": "faster",
                "peak private": "larger",
                "peak resident": "same",
            },
        )

    def test_a_peak_the_system_does_not_keep_is_left_out(self) -> None:
        self.assertNotIn("peak private", self.words(ran(private=None), ran(private=None)))

    def test_a_different_answer_fails_a_faster_run(self) -> None:
        rows = perf.whole_changes("info x", [(ran(), ran(b"b", ms=50))] * 3)
        self.assertEqual((rows[0].what, rows[0].word), ("answer", "DIFFERENT ANSWER"))
        self.assertEqual(perf.status(rows), 1)

    def test_one_side_that_answers_two_ways_fails(self) -> None:
        rows = perf.whole_changes("info x", [(ran(), ran()), (ran(), ran(b"b")), (ran(), ran())])
        self.assertEqual(rows[0].word, "DIFFERENT ANSWER")

    def test_a_file_whose_entry_is_unread_says_so(self) -> None:
        with mock.patch.object(perf, "whole_run", lambda _exe, _args: ran()):
            rows = perf.whole(Path("old"), Path("new"), [Path("x")])
        self.assertIn(
            ("decompile x", "entry", "not compared"), [(c.case, c.what, c.word) for c in rows]
        )
        self.assertEqual(perf.status(rows), 2)

    def test_a_failed_run_is_not_timed(self) -> None:
        rows = perf.whole_changes("info x", [(ran(), ran(code=101))] * 3)
        self.assertEqual([(c.before, c.after, c.word) for c in rows], [("0", "101", "FAILED")])
        self.assertEqual(perf.status(rows), 1)

    def test_the_summary_shows_changes_and_counts_the_rest(self) -> None:
        text = perf.summary(perf.whole_changes("info x", [(ran(), ran(private=2000))] * 3))
        self.assertIn("larger", text)
        self.assertNotIn("wall", text)
        self.assertTrue(text.endswith("3 costs are the same, 0 are too noisy to tell"), text)


class Quiet(unittest.TestCase):
    """The wait before `whole` and `judge` measure."""

    def test_a_machine_that_stays_busy_ends_in_2(self) -> None:
        def busy(_idle: float, limit: float) -> float:
            raise TimeoutError(f"not quiet within {limit:g} s: rustc")

        machine = types.SimpleNamespace(quiet=busy)
        said = io.StringIO()
        with (
            mock.patch.dict(sys.modules, {"harness.quiet": machine}),
            mock.patch.object(sys.modules["harness"], "quiet", machine, create=True),
            contextlib.redirect_stderr(said),
            self.assertRaises(SystemExit) as end,
        ):
            perf.quiet(True)
        self.assertEqual(end.exception.code, 2)
        self.assertIn("rustc", said.getvalue())


class Trees(unittest.TestCase):
    """`judge`'s own worktree, in a repository made for the test."""

    def git(self, *args: str) -> str:
        """Runs git in the test's repository."""
        who = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"]
        return perf.git(self.repo, *who, *args)

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="perf-test-", ignore_cleanup_errors=True)
        self.addCleanup(tmp.cleanup)
        self.repo, self.tree = Path(tmp.name) / "repo", Path(tmp.name) / "tree"
        self.repo.mkdir()
        self.git("init", "--quiet", "--initial-branch", "work")
        self.commits = []
        for text in ("one", "two"):
            (self.repo / "file").write_text(text)
            self.git("add", "file")
            self.git("commit", "--quiet", "--message", text)
            self.commits.append(self.git("rev-parse", "HEAD"))

    def test_the_tree_moves_and_the_checkout_stays(self) -> None:
        (self.repo / "file").write_text("being edited")
        for commit, text in zip(self.commits, ("one", "two"), strict=True):
            perf.check_out(self.repo, self.tree, commit)
            self.assertEqual((self.tree / "file").read_text(), text)
            self.assertFalse((self.tree / "laid over").exists())
            (self.tree / "file").write_text("laid over")
            (self.tree / "laid over").write_text("")
        self.assertEqual(self.git("branch", "--show-current"), "work")
        self.assertEqual((self.repo / "file").read_text(), "being edited")

    def test_a_directory_that_is_no_worktree_is_refused(self) -> None:
        tree = self.repo / "inner"
        (tree / ".git").mkdir(parents=True)
        (self.repo / "file").write_text("being edited")
        with self.assertRaises(SystemExit):
            perf.check_out(self.repo, tree, self.commits[0])
        self.assertEqual((self.repo / "file").read_text(), "being edited")

    def test_only_judge_s_oldest_builds_are_dropped(self) -> None:
        commits = self.repo / "commits"
        ids = [f"{k:040x}" for k in range(perf.KEPT_COMMITS + 2)]
        for age, name in enumerate([*ids, "named"]):
            (commits / name).mkdir(parents=True)
            os.utime(commits / name, (age, age))
        perf.prune(commits, {ids[0]})
        left = {d.name for d in commits.iterdir()}
        self.assertEqual(left, {"named", ids[0], *ids[3:]})

    def test_the_harness_is_every_file_the_example_includes(self) -> None:
        files = perf.harness_files(ROOT)
        self.assertIn(Path("crates/borer/examples/perf/table.rs"), files)
        self.assertIn(Path("crates/borer-engine/tests/common/counting.rs"), files)
        tracked = subprocess.run(
            ["git", "ls-files"], cwd=ROOT, capture_output=True, text=True, check=True
        ).stdout.splitlines()
        self.assertLessEqual({f.as_posix() for f in files}, set(tracked))


if __name__ == "__main__":
    unittest.main()
