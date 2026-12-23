#!/usr/bin/env python3
"""Says whether a change made borer faster or slower, scenario by scenario.

    python scripts/run/perf.py list [name...]
    python scripts/run/perf.py run [name...]
    python scripts/run/perf.py save <label> [name...]
    python scripts/run/perf.py against <label> [name...]
    python scripts/run/perf.py why <scenario>
    python scripts/run/perf.py whole <label|exe> <label|exe> <binary>...
    python scripts/run/perf.py judge <git ref> [--against <ref>] [--only name] [binary...]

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

`whole` runs two borer executables in turn on real files: `info`, the first
`decompile` of the entry point and `index --no-pdb` on every core, each run a
new process with empty caches of its own, no packs and no update check. A
label names one that `save --borer` kept, a full commit id one that `judge` did. The index files of both
sides must agree byte for byte but for the build's own key. Peak memory is the
peak private commit and the peak working set on Windows, and the maximum
resident set elsewhere, where no private peak is kept. borer has no option for
the number of workers, so an index on one worker is not measured.

`judge` builds the scenarios and borer of a ref and of the one to compare it
with (where it left origin/dev, unless said), in a worktree and a target
directory of its own under target/perf of the main checkout, and keeps both
executables by commit, those of the newest few. Both sides run the scenarios of this checkout, laid over
each commit, so an older one needs none of its own. It prints what changed and
counts the rest; every row is in the TSV file it names.

The gate and this script wait for each other, so neither disturbs the other's
numbers. `whole` and `judge` first wait, without holding the gate up, until the
machine is quiet; after 10 minutes they say what kept it busy and exit 2.
"""

from __future__ import annotations

import argparse
import fnmatch
import hashlib
import json
import math
import os
import re
import shutil
import statistics
import sys
import tempfile
from collections import defaultdict
from collections.abc import Callable
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from gate import machine_lock, shared_target  # noqa: E402
from harness.process import Done, isolated, run  # noqa: E402
from harness.root import ROOT, main_checkout  # noqa: E402
from harness.verdict import RULE, Word, in_turn, judge  # noqa: E402

LIMIT_S = 300
"""Longest one process of one scenario may run, in seconds."""
WHOLE_LIMIT_S = 900
"""Longest one run of borer on a whole file may take, in seconds."""
GIT_LIMIT_S = 600
"""Longest one git command may take, in seconds."""
QUIET_LIMIT_S = 600
"""Longest wait for a quiet machine, in seconds."""
KEPT_COMMITS = 6
"""How many commits' builds `judge` keeps, the ones it compares included."""
IDLE_PCT = 10.0
"""Processor use under which the machine counts as quiet."""
BUILD_KEY = slice(20, 28)
"""The bytes of an index file that hold the key of the build that wrote it
(crates/borer/src/index.rs, `encode`): all that two builds may differ in."""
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


def call(exe: Path, *args: str, timing: bool = False) -> Done:
    """Runs the example and stops on a failure."""
    env = {k: v for k, v in os.environ.items() if k != "BORER_TIMING"}
    if timing:
        env["BORER_TIMING"] = "1"
    done = run([str(exe), *args], LIMIT_S, env=env)
    if done.code != 0:
        raise SystemExit(f"perf {' '.join(args)} failed ({done.code}):\n{done.err}")
    return done


def listed(exe: Path) -> list[str]:
    """The names of the example's scenarios."""
    lines = call(exe, "list").out.splitlines()
    return [line.split("\t")[0] for line in lines if not line.startswith("#")]


def scenarios(exes: list[Path], patterns: list[str]) -> list[str]:
    """The names of the scenarios any of the examples has that the patterns want."""
    names = wanted(list(dict.fromkeys(name for exe in exes for name in listed(exe))), patterns)
    if not names:
        raise SystemExit(f"no scenario matches {' '.join(patterns)}")
    return names


EXAMPLE = ("--example", "perf")
"""What cargo is asked to build for the scenarios."""
BORER = ("--bin", "borer")
"""What cargo is asked to build for whole files."""


def cargo_target() -> str | None:
    """Where the gate builds this checkout, None for cargo's own choice: a linked
    worktree that lives at that very path builds in its ignored `target`."""
    shared = os.environ.get("CARGO_TARGET_DIR") or shared_target()
    return shared if shared and Path(shared) != ROOT else None


def build(*what: str, root: Path = ROOT, target: Path | None = None) -> dict[str, Path]:
    """Builds parts of the crate borer in a checkout and returns the executables
    by name; without a `target` directory they are built where the gate builds."""
    command = ["cargo", "build", "-p", "borer", *what, "--profile", "sweep"]
    target = target or cargo_target()
    env = os.environ | ({"CARGO_TARGET_DIR": str(target)} if target else {})
    argv = [*command, "--message-format=json-render-diagnostics"]
    done = run(argv, BUILD_LIMIT_S, cwd=root, env=env, show_errors=True)
    if done.code != 0:
        raise SystemExit(f"{' '.join(command)} failed ({done.code}) in {root}")
    built = {}
    for line in done.out.splitlines():
        message = json.loads(line) if line.startswith("{") else {}
        if message.get("executable"):
            built[message["target"]["name"]] = Path(message["executable"])
    missing = set(what[1::2]) - set(built)
    if missing:
        raise SystemExit(f"cargo named no executable for {', '.join(sorted(missing))}")
    return built


def measured(exe: Path, names: list[str]) -> str:
    """What `perf run` prints for each scenario in turn, allocations counted."""
    out = []
    for name in names:
        print(f"  {name}", file=sys.stderr, flush=True)
        out.append(call(exe, "run", name, str(ROUNDS), "counts").out)
    return "".join(out)


OWN = ("worktree", "build", "commits")
"""The names in the store `judge` keeps for itself: its checkout, its target
directory and the builds it kept, by commit."""


def store() -> Path:
    """Where kept executables, their rows and `judge`'s own files live."""
    return main_checkout() / "target" / "perf"


def kept(label: str) -> Path:
    """The directory a label's executables and rows are kept in."""
    if not re.fullmatch(r"\w([\w.-]*[\w-])?", label) or label.casefold() in OWN:
        raise SystemExit(
            f"a label is letters, digits, '-', '_' and, but for its end, '.', "
            f"and none of {', '.join(OWN)}, not {label!r}"
        )
    return store() / label


def executable(folder: Path, name: str) -> Path:
    """Where the executable of a name is in a directory."""
    return folder / (f"{name}.exe" if os.name == "nt" else name)


def keep(exe: Path, to: Path) -> None:
    """Copies an executable into the store, whole or not at all."""
    to.parent.mkdir(parents=True, exist_ok=True)
    part = to.with_name(f"{to.name}.part")
    shutil.copy2(exe, part)
    os.replace(part, to)


LOUD = ("answer", "exit")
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


Show = Callable[[float], str]
"""How a cost is written."""


def spread(costs: list[float], show: Show) -> str:
    """The least of some runs, their median, and how far the worst is over the least."""
    least = min(costs)
    over = f", +{max(costs) / least - 1:.0%}" if least else ""
    return f"{show(least)} (median {show(statistics.median(costs))}{over})"


def paired_change(
    case: str, what: str, pairs: list[tuple[float, float]], show: Show, memory: bool = False
) -> Change:
    """A cost every pair measured on both sides, as a row."""
    v = judge(pairs)
    word = v.word.value
    if memory:
        word = {Word.SLOWER: "larger", Word.FASTER: "smaller"}.get(v.word, word)
    before, after = (spread(list(side), show) for side in zip(*pairs, strict=True))
    slower, hides = v.word is Word.SLOWER, v.could_hide
    return Change(case, what, before, after, v.ratio, word, slower, hides, hides)


def counted_change(case: str, what: str, old: float, new: float, show: Show) -> Change:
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
        out.append(paired_change(case, "wall ms", [(a.wall, b.wall) for a, b in pairs], ms))
        ticks = [(a.cpu, b.cpu) for a, b in pairs]
        out.append(paired_change(case, f"cpu {CPU_UNIT}", ticks, cpu))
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
    """The table of both sides, different answers and failures first."""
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


def paired(old: Path, new: Path, patterns: list[str]) -> list[Change]:
    """Runs every scenario the patterns want on both examples in turn and
    compares them; one that only one side has is a row of its own."""
    theirs, ours = (set(listed(exe)) for exe in (old, new))
    out = []
    for name in scenarios([new, old], patterns):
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
                return rows_of(call(exe, "run", name, *how).out)

            timed = (lambda exe=exe: one(exe, str(PAIR_ROUNDS)) for exe in (old, new))
            runs.extend(in_turn(range(PAIRS), *timed))
            counts.append((one(old, "1", "counts"), one(new, "1", "counts")))
            return compared(runs, counts)

        out += settled(measure(), measure)
    return out


class Whole(NamedTuple):
    """One run of borer on a whole file."""

    done: Done
    answer: bytes
    """What must agree: the index file without `BUILD_KEY`, else the output."""


def whole_run(exe: Path, args: list[str]) -> Whole:
    """Runs borer once in an empty directory that also holds its caches."""
    with tempfile.TemporaryDirectory(prefix="borer-perf-", ignore_cleanup_errors=True) as folder:
        done = run([str(exe), *args], WHOLE_LIMIT_S, cwd=Path(folder), env=isolated(Path(folder)))
        if "index" not in args or done.code != 0:
            return Whole(done, done.out.encode())
        files = list(Path(folder).rglob("*.pcidx"))
        if len(files) != 1:
            raise SystemExit(f"{exe} {' '.join(args)} left {len(files)} index files, not one")
        return Whole(done, unkeyed(files[0].read_bytes()))


def unkeyed(index: bytes) -> bytes:
    """An index file without the key of the build that wrote it."""
    return index[: BUILD_KEY.start] + index[BUILD_KEY.stop :]


def whole_changes(case: str, runs: list[tuple[Whole, Whole]]) -> list[Change]:
    """What changed in one command on one file, from each pair of runs."""
    olds, news = (list(side) for side in zip(*runs, strict=True))
    codes = [sorted({w.done.code for w in side}) for side in (olds, news)]
    if codes != [[0], [0]]:
        old, new = (" ".join(map(str, c)) for c in codes)
        return [Change(case, "exit", old, new, math.nan, "FAILED", True)]
    out = []
    answers = ({hashlib.sha256(w.answer).hexdigest()[:16] for w in s} for s in (olds, news))
    out += answer_change(case, *answers)
    used = [(a.done, b.done) for a, b in runs]
    out.append(paired_change(case, "wall ms", [(a.wall, b.wall) for a, b in used], ms))
    ticks = [(a.usage.cpu, b.usage.cpu) for a, b in used]
    out.append(paired_change(case, "cpu ms", ticks, ms))
    for what, field in (("peak private", "private"), ("peak resident", "resident")):
        peaks = [(getattr(a.usage, field), getattr(b.usage, field)) for a, b in used]
        if peaks[0][0] is not None:
            out.append(paired_change(case, what, peaks, sized, memory=True))
    return out


def whole(old: Path, new: Path, binaries: list[Path]) -> list[Change]:
    """Runs both borer executables in turn on each file and compares them."""
    out = []
    for binary in binaries:
        path = str(binary)
        info = [whole_run(exe, ["info", path]).done.out for exe in (old, new)]
        entry = re.search(r"entry: (0x[0-9a-f]+)", info[0])
        cases = [["info", path], ["--no-pdb", "index", path]]
        if entry:
            cases.insert(1, ["decompile", path, entry[1], "full", "0", "1000000"])
        else:
            unread = "info names no entry"
            out.append(not_compared(f"decompile {binary.name}", "entry", unread, unread))
        for args in cases:
            case = f"{next(a for a in args if a[0] != '-')} {binary.name}"
            print(f"  {case}", file=sys.stderr, flush=True)
            runs: list[tuple[Whole, Whole]] = []

            def measure(case=case, args=args, runs=runs) -> list[Change]:
                """Adds one measurement of the command and judges all there are."""
                both = (lambda exe=exe: whole_run(exe, args) for exe in (old, new))
                runs.extend(in_turn(range(PAIRS), *both))
                return whole_changes(case, runs)

            out += settled(measure(), measure)
    return out


def quiet(wait: bool) -> None:
    """Waits until the machine does nothing else, unless told not to; the gate's
    slot must be free meanwhile, since a gate cannot end while this holds it."""
    if wait:
        try:
            from harness import quiet as machine
        except ImportError:
            raise SystemExit(
                "waiting for a quiet machine needs psutil; --no-wait skips it"
            ) from None
        try:
            machine.quiet(IDLE_PCT, limit=QUIET_LIMIT_S)
        except TimeoutError as busy:
            print(f"{busy}; --no-wait runs all the same", file=sys.stderr)
            raise SystemExit(2) from None


def git(where: Path, *args: str) -> str:
    """Runs git in a checkout and returns its output, stopping on a failure."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    done = run(["git", *args], GIT_LIMIT_S, cwd=where, env=env)
    if done.code != 0:
        raise SystemExit(f"git {' '.join(args)} failed ({done.code}):\n{done.err}")
    return done.out.strip()


def check_out(repo: Path, tree: Path, commit: str) -> None:
    """Puts `judge`'s own worktree at a commit, detached, without a trace of the
    last one; no other checkout of the repository changes."""
    if not (tree / ".git").exists():
        git(repo, "worktree", "add", "--force", "--detach", str(tree), commit)
        return
    if not Path(git(tree, "rev-parse", "--show-toplevel")).samefile(tree):
        raise SystemExit(f"{tree} is no worktree of its own: delete it and run again")
    git(tree, "reset", "--hard", "--quiet")
    git(tree, "clean", "-fdq")
    git(tree, "checkout", "--quiet", "--detach", commit)


def harness_files(root: Path) -> list[Path]:
    """The files the example `perf` is made of, relative to the checkout: its
    directory, and what its `#[path]` lines share with the engine's tests."""
    folder = root / "crates" / "borer" / "examples" / "perf"
    files = sorted(folder.glob("*.rs"))
    shared = re.findall(r'#\[path = "(.+?)"\]', (folder / "main.rs").read_text(encoding="utf-8"))
    files += [(folder / p).resolve() for p in shared]
    return [f.resolve().relative_to(root.resolve()) for f in files]


def built(commit: str) -> tuple[Path, Path]:
    """The example and the borer executable of a commit, built unless kept."""
    files = harness_files(ROOT)
    text = b"".join(str(f.as_posix()).encode() + (ROOT / f).read_bytes() for f in files)
    folder = store() / "commits" / commit
    example = executable(folder, f"perf-{hashlib.sha256(text).hexdigest()[:12]}")
    borer = executable(folder, "borer")
    if not (example.is_file() and borer.is_file()):
        tree = store() / "worktree"
        check_out(ROOT, tree, commit)
        for f in files:
            (tree / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / f, tree / f)
        exes = build(*EXAMPLE, *BORER, root=tree, target=store() / "build")
        for stale in folder.glob("perf-*"):
            stale.unlink()
        keep(exes["perf"], example)
        keep(exes["borer"], borer)
    os.utime(folder)
    return example, borer


def prune(commits: Path, using: set[str]) -> None:
    """Drops all but the newest `KEPT_COMMITS` commits' builds, never one in use.
    What a person saved under a label is not in `commits`."""
    named = [d for d in commits.iterdir() if re.fullmatch("[0-9a-f]{40}", d.name)]
    newest = sorted(named, key=lambda d: (d.name in using, d.stat().st_mtime), reverse=True)
    for old in newest[KEPT_COMMITS:]:
        shutil.rmtree(old)


def summary(rows: list[Change]) -> str:
    """The rows that changed, and a line counting the rest."""
    quiet_words = [Word.SAME.value, Word.NOISY.value]
    rest = [sum(c.word == word for c in rows) for word in quiet_words]
    changed = [c for c in rows if c.word not in quiet_words]
    line = f"{rest[0]} costs are the same, {rest[1]} are {Word.NOISY.value}"
    return f"{changes(changed)}\n{line}" if changed else line


def judged(args: argparse.Namespace) -> int:
    """Compares two commits, scenario by scenario and file by file."""
    new = git(ROOT, "rev-parse", "--verify", f"{args.ref}^{{commit}}")
    base = args.against or git(ROOT, "merge-base", new, "origin/dev")
    old = git(ROOT, "rev-parse", "--verify", f"{base}^{{commit}}")
    if old == new:
        raise SystemExit(f"{args.ref} and {base} are one commit: name another with --against")
    binaries = existing(args.binaries)
    with machine_lock():
        (old_example, old_borer), (new_example, new_borer) = built(old), built(new)
        prune(store() / "commits", {old, new})
    quiet(args.wait)
    with machine_lock():
        rows = paired(old_example, new_example, args.only)
        rows += whole(old_borer, new_borer, binaries)
    out = store() / "commits" / new / f"against-{old[:12]}.tsv"
    head = "case\tcost\tbefore\tafter\tratio\tverdict\n"
    lines = [f"{c.case}\t{c.what}\t{c.before}\t{c.after}\t{c.ratio:.4f}\t{c.word}\n" for c in rows]
    out.write_text(f"# {head}{''.join(lines)}", encoding="utf-8")
    print(f"{new[:12]} against {old[:12]}\n{summary(rows)}\nevery row: {out}")
    return status(rows)


def existing(binaries: list[str]) -> list[Path]:
    """The files named, as absolute paths, since borer runs in another directory."""
    paths = [Path(b).resolve() for b in binaries]
    missing = [str(p) for p in paths if not p.is_file()]
    if missing:
        raise SystemExit(f"no such file: {', '.join(missing)}")
    return paths


def borer_of(named: str) -> Path:
    """The borer executable a path, a label or the full id of a judged commit names."""
    if Path(named).is_file():
        return Path(named).resolve()
    commit = re.fullmatch("[0-9a-f]{40}", named)
    exe = executable(store() / "commits" / named if commit else kept(named), "borer")
    if not exe.is_file():
        raise SystemExit(f"no borer is kept as {named}: `perf.py save {named} --borer` keeps one")
    return exe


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
    end = done.out.splitlines()[-1].split("\t")
    whole = int(end[1])
    kinds = (("phase", spent(done.err)), ("step", stepped(done.out)))
    found = [(ns, kind, part, runs) for kind, all_ in kinds for part, (runs, ns) in all_.items()]
    body = [
        [part, kind, f"{runs / WHY_ROUNDS:g}", ms(ns / WHY_ROUNDS), f"{100 * ns / whole:.1f}%"]
        for ns, kind, part, runs in sorted(found, reverse=True)
    ]
    head = f"{name} at {end[3]} {end[2]}: {ms(whole / WHY_ROUNDS)} ms a run, over {WHY_ROUNDS}"
    return head + "\n" + table(["part", "kind", "runs", "ms a run", "of wall"], body)


def save(label: str, patterns: list[str], borer: bool) -> None:
    """Builds this checkout's example and keeps it with its rows under a label,
    and the borer executable when asked."""
    folder = kept(label)
    exes = build(*EXAMPLE, *(BORER if borer else ()))
    for name, exe in exes.items():
        keep(exe, executable(folder, name))
    if not borer:
        executable(folder, "borer").unlink(missing_ok=True)
    example = executable(folder, "perf")
    rows = measured(example, scenarios([example], patterns))
    (folder / "rows.tsv").write_text(rows, encoding="utf-8")
    print(report(rows_of(rows)))
    print(f"kept as {label} in {folder}")


def against(label: str, patterns: list[str]) -> int:
    """Compares this checkout's example with a kept one."""
    old = executable(kept(label), "perf")
    if not old.is_file():
        raise SystemExit(
            f"nothing is kept as {label}: run `perf.py save {label}` on that code first"
        )
    new = build(*EXAMPLE)["perf"]
    rows = paired(old, new, patterns)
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
        if name == "save":
            sub.add_argument("--borer", action="store_true", help="keep the borer executable too")
        sub.add_argument("names", nargs="*", metavar="name")
    command("why", "list where one scenario spends its time").add_argument("scenario")
    sub = command("whole", "run two borer executables in turn on real files")
    sub.add_argument("old", help="a label or the path of a borer executable")
    sub.add_argument("new", help="the same for the other side")
    waits = [sub]
    sub.add_argument("binaries", nargs="+", metavar="binary")
    sub = command("judge", "build two commits and print what changed between them")
    sub.add_argument("ref", help="the commit to judge")
    sub.add_argument("--against", help="the commit before it (default: where it left origin/dev)")
    sub.add_argument(
        "--only", action="append", default=[], metavar="name", help="only the scenarios that match"
    )
    sub.add_argument("binaries", nargs="*", metavar="binary")
    for waiting in [*waits, sub]:
        waiting.add_argument(
            "--no-wait", dest="wait", action="store_false", help="run on a busy machine"
        )
    return parser


def main() -> int:
    """Runs one command; what builds or measures holds the machine's gate slot."""
    sys.stdout.reconfigure(encoding="utf-8")
    args = arguments().parse_args()
    if args.command == "judge":
        return judged(args)
    if args.command == "whole":
        sides, binaries = (borer_of(args.old), borer_of(args.new)), existing(args.binaries)
        quiet(args.wait)
        with machine_lock():
            rows = whole(*sides, binaries)
        print(changes(rows))
        return status(rows)
    with machine_lock():
        if args.command == "against":
            return against(args.label, args.names)
        if args.command == "save":
            save(args.label, args.names, args.borer)
            return 0
        exe = build(*EXAMPLE)["perf"]
        if args.command == "why":
            print(why(exe, args.scenario))
        elif args.command == "list":
            names = set(scenarios([exe], args.names))
            lines = call(exe, "list").out.splitlines()
            print("\n".join(x for x in lines if x[0] == "#" or x.split("\t")[0] in names))
        else:
            print(report(rows_of(measured(exe, scenarios([exe], args.names)))))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except KeyboardInterrupt:
        raise SystemExit(130) from None
