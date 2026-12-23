"""Whether a change is faster or slower, from runs of both sides in turn."""

from __future__ import annotations

import enum
import math
import statistics
from collections.abc import Callable, Iterable
from typing import NamedTuple, TypeVar

NOISE = 0.05
"""How far apart two sides are before it can be more than noise."""
AGREE = 0.75
"""The share of the pairs that must lean the way a change is called."""
HIDES = 0.10
"""The loss an undecided cost must not be able to hide."""
PAIRS_MIN = 3
"""Fewer pairs than this tell nothing."""

RULE = f"""\
How a change is called. Both sides run in turn (old new, new old, and so on),
so load on the machine falls on both; one old and one new run are a pair.
  slower  the least new cost is over the least old one by {NOISE:.0%} or more, so is
          the median of the pairs' ratios, and in {AGREE:.0%} of the pairs the new
          side cost more
  faster  the same the other way round
  same    the least costs and the median ratio are both within {NOISE:.0%}
  too noisy to tell  anything else, and fewer than {PAIRS_MIN} pairs
An undecided cost could hide a loss when the least new cost is over the least old
one by {HIDES:.0%} or more, or a quarter of its pairs lost that much, or there are too few pairs.
Those costs, and a count of memory that grew, are measured once more, and both
measurements count together.

Exit status of a comparison: 1 when something got slower, larger or different,
or failed. Else 2 when a cost that could hide a loss of {HIDES:.0%} is still
undecided, when something ran on one side only or not at all, or when nothing
was compared. Else 0: a noisy cost that could hide less does not count."""
"""The rule as the help prints it."""

Out = TypeVar("Out")


class Word(enum.Enum):
    """What the pairs say about a change."""

    FASTER = "faster"
    SLOWER = "slower"
    SAME = "same"
    NOISY = "too noisy to tell"


class Verdict(NamedTuple):
    """The least cost of each side, their ratio and what the pairs say."""

    before: float
    after: float
    ratio: float
    word: Word
    could_hide: bool
    """Whether it is undecided and could hide a loss of `HIDES`."""


def judge(pairs: list[tuple[float, float]]) -> Verdict:
    """Calls a change from each pair's cost before and after, by `RULE`."""
    before, after = (min(side) for side in zip(*pairs, strict=True))
    if before <= 0:
        grew = after > 0
        return Verdict(before, after, 1.0, Word.NOISY if grew else Word.SAME, grew)
    ratio = after / before
    each = sorted(new / old for old, new in pairs)
    middle = statistics.median(each)
    if len(pairs) < PAIRS_MIN:
        word = Word.NOISY
    elif max(ratio, middle) < 1 + NOISE and min(ratio, middle) > 1 - NOISE:
        word = Word.SAME
    elif min(ratio, middle) >= 1 + NOISE and sum(r > 1 for r in each) >= AGREE * len(each):
        word = Word.SLOWER
    elif max(ratio, middle) <= 1 - NOISE and sum(r < 1 for r in each) >= AGREE * len(each):
        word = Word.FASTER
    else:
        word = Word.NOISY
    worst = max(ratio, each[math.ceil(AGREE * len(each)) - 1])
    hides = word is Word.NOISY and (len(pairs) < PAIRS_MIN or worst >= 1 + HIDES)
    return Verdict(before, after, ratio, word, hides)


def in_turn(rounds: Iterable[int], old: Callable[[], Out], new: Callable[[], Out]):
    """Yields each round's (old, new) results, the side that starts alternating."""
    for k in rounds:
        if k % 2 == 0:
            before = old()
            yield before, new()
        else:
            after = new()
            yield old(), after
