#!/usr/bin/env python3
"""Says whether a change made borer faster or slower, scenario by scenario.

    python scripts/run/perf.py list [name...]
    python scripts/run/perf.py run [name...]
    python scripts/run/perf.py save <label> [name...]
    python scripts/run/perf.py against <label> [name...]
    python scripts/run/perf.py why <scenario>

A name is a scenario's (`decompile/switch`), a part of one (`load/`) or a
pattern (`*/x86*`); none means every scenario. The scenarios are the example
`perf` of the crate borer (crates/borer/examples/perf, whose module comment
says how to add one), built with the `sweep` profile and nothing else.

`run` prints each scenario's cost at every size, and how it grows: the power
of the size the processor time follows between the two largest sizes, 1 for a
line and 2 for a square. `save` keeps the built example and its rows under a
label, in target/perf of the main checkout, so every worktree finds them.
`against` runs the kept example and this checkout's in turn. `why` runs one
scenario's measured part at its largest size and lists the engine's own phase
marks and decompile steps by time; a phase that runs inside another counts in
both, and steps add up over every thread.

Real binaries: name them in BORER_PERF_BIN, separated as PATH is, for the
`real/` scenarios, which are left out without it.

The gate and this script wait for each other, so neither disturbs the other's
numbers.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import math
import os
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from collections.abc import Callable
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from gate import machine_lock, shared_target  # noqa: E402
from harness.root import ROOT, main_checkout  # noqa: E402
from harness.verdict import RULE, Verdict, Word, in_turn, judge  # noqa: E402

LIMIT_S = 300
"""Longest one process of one scenario may run, in seconds."""
BUILD_LIMIT_S = 3600
"""Longest one build may take, in seconds."""
ROUNDS = 5
"""Timed rounds of a size in `run` and `save`."""
PAIRS = 6
"""Pairs of processes `against` runs per scenario."""
PAIR_ROUNDS = 3
"""Timed rounds of a size in each of those."""
WHY_ROUNDS = 5
"""How often `why` runs the measured part."""
SQUARE = 1.6
"""The growth from which a scenario is pointed out."""
GROWTH_FLOOR_NS = 50_000
"""Wall time under which a size is too quick to read growth from."""
LARGER = 0.02
"""How much more memory counts as larger; counts barely vary between runs."""
CYCLES = os.name == "nt"
"""Whether processor time is in cycles (Windows) and not in nanoseconds."""


class Row(NamedTuple):
    """One size of one scenario, as the example prints it."""

    name: str
    unit: str
    size: int
    rounds: int
    wall: int
    wall_median: int
    cpu: int
    cpu_median: int
    blocks: int | None
    bytes: int | None
    peak: int | None
    answer: str


def rows_of(text: str) -> list[Row]:
    """The rows in what `perf run` printed."""
    rows = []
    for line in text.splitlines():
        if line.startswith("#") or not line:
            continue
        name, unit, *numbers, answer = line.split("\t")
        rows.append(Row(name, unit, *(None if n == "-" else int(n) for n in numbers), answer))
    return rows


def growths(rows: list[Row]) -> dict[str, float]:
    """The power of its size each scenario's processor time follows, between its
    two largest sizes; none for one too quick to tell and for real binaries."""
    by_name = defaultdict(list)
    for r in rows:
        if r.unit != "file":
            by_name[r.name].append(r)
    out = {}
    for name, sizes in by_name.items():
        if len(sizes) < 2:
            continue
        small, large = sizes[-2:]
        if min(small.wall, large.wall) >= GROWTH_FLOOR_NS and min(small.cpu, large.cpu) > 0:
            out[name] = math.log(large.cpu / small.cpu) / math.log(large.size / small.size)
    return out


def table(head: list[str], body: list[list[str]]) -> str:
    """A plain table: a `#` header line, columns padded, numbers to the right."""
    rows = [["# " + head[0], *head[1:]], *body]
    widths = [max(len(r[i]) for r in rows) for i in range(len(head))]
    return "\n".join(
        "  ".join(
            c.ljust(w) if i == 0 else c.rjust(w)
            for i, (c, w) in enumerate(zip(r, widths, strict=True))
        ).rstrip()
        for r in rows
    )


def ms(ns: float) -> str:
    """Nanoseconds as milliseconds."""
    return f"{ns / 1e6:.3f}"


def cpu(ticks: float) -> str:
    """Processor time in the unit `CPU_UNIT` names."""
    return f"{ticks / 1e6:.3f}"


CPU_UNIT = "Mcycles" if CYCLES else "ms"
"""The unit `cpu` prints."""


def sized(n: float | None) -> str:
    """A byte count for a reader."""
    if n is None:
        return "-"
    for unit in ("B", "KiB", "MiB"):
        if n < 1024:
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} GiB"


def report(rows: list[Row]) -> str:
    """The table `run` prints."""
    grown = growths(rows)
    last = {r.name: r.size for r in rows}
    body = []
    for r in rows:
        growth = grown.get(r.name) if r.size == last[r.name] else None
        mark = "" if growth is None else f"{growth:.2f}" + (" !" if growth >= SQUARE else "")
        body.append(
            [r.name, f"{r.size} {r.unit}", ms(r.wall), ms(r.wall_median), cpu(r.cpu)]
            + [cpu(r.cpu_median), "-" if r.blocks is None else str(r.blocks)]
            + [sized(r.bytes), sized(r.peak), mark, r.answer]
        )
    head = ["scenario", "size", "wall ms", "median", f"cpu {CPU_UNIT}", "median"]
    head += ["allocations", "allocated", "peak heap", "growth", "answer"]
    return table(head, body)


def wanted(names: list[str], patterns: list[str]) -> list[str]:
    """The names a pattern matches, whole or in part; all of them for no pattern."""
    if not patterns:
        return names
    return [n for n in names if any(p in n or fnmatch.fnmatch(n, p) for p in patterns)]


def call(exe: Path, *args: str, timing: bool = False) -> subprocess.CompletedProcess[str]:
    """Runs the example, which starts no process of its own, and stops on a failure."""
    env = {k: v for k, v in os.environ.items() if k != "BORER_TIMING"}
    if timing:
        env["BORER_TIMING"] = "1"
    try:
        done = subprocess.run(
            [str(exe), *args],
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=LIMIT_S,
        )
    except subprocess.TimeoutExpired:
        raise SystemExit(
            f"perf {' '.join(args)} ran past its {LIMIT_S} s and was stopped"
        ) from None
    if done.returncode != 0:
        raise SystemExit(f"perf {' '.join(args)} failed ({done.returncode}):\n{done.stderr}")
    return done


def scenarios(exe: Path, patterns: list[str]) -> list[str]:
    """The names of the example's scenarios the patterns want."""
    lines = call(exe, "list").stdout.splitlines()
    names = wanted([line.split("\t")[0] for line in lines if not line.startswith("#")], patterns)
    if not names:
        raise SystemExit(f"no scenario matches {' '.join(patterns)}")
    return names


def cargo_target() -> str | None:
    """Where the gate builds this checkout, None for cargo's own choice: a linked
    worktree that lives at that very path builds in its ignored `target`."""
    shared = os.environ.get("CARGO_TARGET_DIR") or shared_target()
    return shared if shared and Path(shared) != ROOT else None


def build() -> Path:
    """Builds the example of this checkout, where the gate builds, and returns the
    executable's path."""
    target = cargo_target()
    command = ["cargo", "build", "-p", "borer", "--example", "perf", "--profile", "sweep"]
    done = subprocess.run(
        [*command, "--message-format=json-render-diagnostics"],
        cwd=ROOT,
        env=os.environ | ({"CARGO_TARGET_DIR": target} if target else {}),
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        timeout=BUILD_LIMIT_S,
    )
    if done.returncode != 0:
        raise SystemExit(f"{' '.join(command)} failed ({done.returncode})")
    for line in done.stdout.splitlines():
        message = json.loads(line) if line.startswith("{") else {}
        if message.get("executable") and message["target"]["name"] == "perf":
            return Path(message["executable"])
    raise SystemExit("cargo named no executable for the example perf")


def measured(exe: Path, names: list[str]) -> str:
    """What `perf run` prints for each scenario in turn, allocations counted."""
    out = []
    for name in names:
        print(f"  {name}", file=sys.stderr, flush=True)
        out.append(call(exe, "run", name, str(ROUNDS), "counts").stdout)
    return "".join(out)


def kept(label: str) -> Path:
    """The directory a label's example and rows are kept in."""
    if not re.fullmatch(r"\w([\w.-]*[\w-])?", label):
        raise SystemExit(f"a label is letters, digits and, but for its end, '.', not {label!r}")
    return main_checkout() / "target" / "perf" / label


def kept_exe(folder: Path) -> Path:
    """Where the example is in a label's directory."""
    return folder / ("perf.exe" if os.name == "nt" else "perf")


LOUD = ("answer",)
"""The rows no speed makes up for, which come first."""


class Change(NamedTuple):
    """One cost of one case on both sides."""

    case: str
    what: str
    before: str
    after: str
    ratio: float
    word: str
    bad: bool
    unsure: bool = False
    """Whether it is undecided and matters: the exit status is then 2."""
    open: bool = False
    """Whether measuring once more may change the verdict."""


def timed_change(case: str, what: str, v: Verdict, show) -> Change:
    """A time both sides took, as a row."""
    slower, hides = v.word is Word.SLOWER, v.could_hide
    word = v.word.value
    return Change(case, what, show(v.before), show(v.after), v.ratio, word, slower, hides, hides)


def counted_change(case: str, what: str, old: float, new: float, show) -> Change:
    """A count both sides made, as a row: threads vary it a little, so
    one that grew stays open until it is counted again."""
    ratio = new / old if old else (1.0 if new == old else math.inf)
    word = "larger" if ratio > 1 + LARGER else "smaller" if ratio < 1 - LARGER else "same"
    larger = word == "larger"
    return Change(case, what, show(old), show(new), ratio, word, larger, False, larger)


def answer_change(case: str, old: set[str], new: set[str]) -> list[Change]:
    """A row when the runs of both sides did not all give one answer."""
    if len(old | new) == 1:
        return []
    before, after = (" ".join(sorted(side)) for side in (old, new))
    return [Change(case, "answer", before, after, math.nan, "DIFFERENT ANSWER", True)]


def not_compared(case: str, what: str, old: str, new: str) -> Change:
    """A row for what has no answer on one side or both, which decides nothing."""
    return Change(case, what, old, new, math.nan, "not compared", False, True)


Pair = tuple[list[Row], list[Row]]
"""What one run of a scenario printed on the old side and on the new."""


def compared(runs: list[Pair], counts: list[Pair]) -> list[Change]:
    """What changed in one scenario, from the timed runs and the counting ones;
    the answers of all of them must agree."""
    out = []
    timed, counted = (
        [tuple({r.size: r for r in side} for side in pair) for pair in pairs]
        for pairs in (runs, counts)
    )
    named = {r.size: f"{r.name} {r.size} {r.unit}" for pair in runs for side in pair for r in side}
    for size, case in sorted(named.items()):
        ran = [all(size in pair[k] for pair in timed + counted) for k in (0, 1)]
        if not all(ran):
            out.append(not_compared(case, "size", *("ran" if r else "missing" for r in ran)))
            continue
        pairs = [(old[size], new[size]) for old, new in timed]
        heaps = [(old[size], new[size]) for old, new in counted]
        out += answer_change(case, *({p[k].answer for p in pairs + heaps} for k in (0, 1)))
        wall = judge([(a.wall, b.wall) for a, b in pairs])
        ticks = judge([(a.cpu, b.cpu) for a, b in pairs])
        out.append(timed_change(case, "wall ms", wall, ms))
        out.append(timed_change(case, f"cpu {CPU_UNIT}", ticks, cpu))
        for what, field, show in (
            ("allocations", "blocks", str),
            ("allocated", "bytes", sized),
            ("peak heap", "peak", sized),
        ):
            least = [min(getattr(p[k], field) for p in heaps) for k in (0, 1)]
            out.append(counted_change(case, what, *least, show))
    return out


def settled(first: list[Change], again: Callable[[], list[Change]]) -> list[Change]:
    """The rows, those still open measured once more; `again` measures, and
    judges both measurements together. An answer that changed only then counts."""
    if not any(c.open for c in first):
        return first
    second = {(c.case, c.what): c for c in again()}
    loud = [c for key, c in second.items() if c.what in LOUD]
    return loud + [
        second.get((c.case, c.what), c) if c.open else c for c in first if c.what not in LOUD
    ]


def changes(rows: list[Change]) -> str:
    """The table of both sides, different answers first."""
    ordered = sorted(rows, key=lambda c: c.what not in LOUD)
    body = [
        [c.case, c.what, c.before, c.after, "-" if math.isnan(c.ratio) else f"{c.ratio:.3f}"]
        + [c.word]
        for c in ordered
    ]
    return table(["case", "cost", "before", "after", "ratio", "verdict"], body)


def status(rows: list[Change]) -> int:
    """The exit status by `RULE`: 1 when something got worse, 2 when it could not
    tell or compared nothing, else 0."""
    if not rows:
        print("nothing was compared", file=sys.stderr)
    return 1 if any(c.bad for c in rows) else 2 if not rows or any(c.unsure for c in rows) else 0


def paired(old: Path, new: Path, names: list[str]) -> list[Change]:
    """Runs every scenario on both examples in turn and compares them."""
    theirs, ours = (set(scenarios(exe, [])) for exe in (old, new))
    out = []
    for name in names:
        print(f"  {name}", file=sys.stderr, flush=True)
        if name not in theirs or name not in ours:
            sides = ("ran" if name in side else "missing" for side in (theirs, ours))
            out.append(not_compared(name, "scenario", *sides))
            continue
        runs: list[Pair] = []
        counts: list[Pair] = []

        def measure(name=name, runs=runs, counts=counts) -> list[Change]:
            """Adds one measurement of the scenario and judges all there are."""

            def one(exe: Path, *how: str) -> list[Row]:
                """What one process of the scenario prints."""
                return rows_of(call(exe, "run", name, *how).stdout)

            timed = (lambda exe=exe: one(exe, str(PAIR_ROUNDS)) for exe in (old, new))
            runs.extend(in_turn(range(PAIRS), *timed))
            counts.append((one(old, "1", "counts"), one(new, "1", "counts")))
            return compared(runs, counts)

        out += settled(measure(), measure)
    return out


def spent(text: str) -> dict[str, tuple[int, float]]:
    """How often each phase between the marks of `perf why` ended, and its time in ns."""
    units = {"ns": 1.0, "µs": 1e3, "ms": 1e6, "s": 1e9}
    inside = text.partition("perf marks begin")[2].partition("perf marks end")[0]
    out: dict[str, tuple[int, float]] = {}
    for line in inside.splitlines():
        m = re.fullmatch(r"borer timing: (.+) ([\d.]+)(ns|µs|ms|s)", line.strip())
        if m:
            runs, ns = out.get(m[1], (0, 0.0))
            out[m[1]] = (runs + 1, ns + float(m[2]) * units[m[3]])
    return out


def stepped(text: str) -> dict[str, tuple[int, float]]:
    """How often each decompile step ran between the two tables of `perf why`,
    and its time in ns."""
    tables: list[dict[str, tuple[int, float]]] = []
    for line in text.splitlines():
        cells = line.split("\t")
        if line.startswith("# steps "):
            tables.append({})
        elif len(cells) == 5 and not line.startswith("#"):
            tables[-1][cells[0]] = (int(cells[1]), float(cells[2]) * 1e6)
    before, after = tables
    out = {}
    for step, (runs, ns) in after.items():
        was, had = before.get(step, (0, 0.0))
        if runs > was:
            out[step] = (runs - was, ns - had)
    return out


def why(exe: Path, name: str) -> str:
    """Where the measured part of a scenario spends its time."""
    done = call(exe, "why", name, str(WHY_ROUNDS), timing=True)
    end = done.stdout.splitlines()[-1].split("\t")
    whole = int(end[1])
    kinds = (("phase", spent(done.stderr)), ("step", stepped(done.stdout)))
    found = [(ns, kind, part, runs) for kind, all_ in kinds for part, (runs, ns) in all_.items()]
    body = [
        [part, kind, f"{runs / WHY_ROUNDS:g}", ms(ns / WHY_ROUNDS), f"{100 * ns / whole:.1f}%"]
        for ns, kind, part, runs in sorted(found, reverse=True)
    ]
    head = f"{name} at {end[3]} {end[2]}: {ms(whole / WHY_ROUNDS)} ms a run, over {WHY_ROUNDS}"
    return head + "\n" + table(["part", "kind", "runs", "ms a run", "of wall"], body)


def save(label: str, patterns: list[str]) -> None:
    """Builds this checkout's example and keeps it with its rows under a label."""
    folder = kept(label)
    exe = build()
    folder.mkdir(parents=True, exist_ok=True)
    shutil.copy2(exe, kept_exe(folder))
    rows = measured(kept_exe(folder), scenarios(exe, patterns))
    (folder / "rows.tsv").write_text(rows, encoding="utf-8")
    print(report(rows_of(rows)))
    print(f"kept as {label} in {folder}")


def against(label: str, patterns: list[str]) -> int:
    """Compares this checkout's example with a kept one."""
    old = kept_exe(kept(label))
    if not old.is_file():
        raise SystemExit(
            f"nothing is kept as {label}: run `perf.py save {label}` on that code first"
        )
    new = build()
    rows = paired(old, new, scenarios(new, patterns))
    print(changes(rows))
    return status(rows)


def arguments() -> argparse.ArgumentParser:
    """The command line."""
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog=RULE,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    commands = parser.add_subparsers(dest="command", required=True)

    def command(name: str, what: str) -> argparse.ArgumentParser:
        """Adds a command whose help also says how a change is called."""
        return commands.add_parser(
            name,
            help=what,
            description=what,
            epilog=RULE,
            formatter_class=argparse.RawDescriptionHelpFormatter,
        )

    for name, what in (
        ("list", "name every scenario, with its sizes"),
        ("run", "print what each scenario costs"),
        ("save", "keep the built example and its rows under a label"),
        ("against", "run a kept example and this checkout's in turn"),
    ):
        sub = command(name, what)
        if name in ("save", "against"):
            sub.add_argument("label")
        sub.add_argument("names", nargs="*", metavar="name")
    command("why", "list where one scenario spends its time").add_argument("scenario")
    return parser


def main() -> int:
    """Runs one command, holding the machine's gate slot."""
    sys.stdout.reconfigure(encoding="utf-8")
    args = arguments().parse_args()
    with machine_lock():
        if args.command == "save":
            save(args.label, args.names)
        elif args.command == "against":
            return against(args.label, args.names)
        else:
            exe = build()
            if args.command == "why":
                print(why(exe, args.scenario))
            elif args.command == "list":
                names = set(scenarios(exe, args.names))
                lines = call(exe, "list").stdout.splitlines()
                print("\n".join(x for x in lines if x[0] == "#" or x.split("\t")[0] in names))
            else:
                print(report(rows_of(measured(exe, scenarios(exe, args.names)))))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except KeyboardInterrupt:
        raise SystemExit(130) from None
