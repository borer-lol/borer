"""Tests of scripts/run/perf.py and the verdict rule it judges by, over made-up
runs: nothing is built, started or timed."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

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
        for pairs, hides in ((small, False), (large, True), (small[:2], True)):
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
        def names(exe: Path, _patterns: list[str]) -> list[str]:
            return ["load/pe"] if exe.name == "old" else []

        with mock.patch.object(perf, "scenarios", names):
            out = perf.paired(Path("old"), Path("new"), ["load/pe"])
        self.assertEqual([(c.before, c.after) for c in out], [("ran", "missing")])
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


if __name__ == "__main__":
    unittest.main()
