#!/usr/bin/env python3
"""Check the messages of every commit not yet pushed against the commit convention.

    python scripts/check/commits.py [base]

A title is one line, `(tag): summary`, at most 72 characters of plain ASCII,
no period at the end. The tag is the area the change belongs to (AREAS), or,
when no single area fits, the kind of change (KINDS). (Lowercase is left to
review: a proper noun such as Qt may start a summary.) Nothing follows the
title: no body and no trailer, a co-author line included. The base is
the upstream of the current branch, or `origin/main`; with neither, there
is nothing pushed to compare with and the check passes, saying so.

Merge commits and commits a bot authored (Dependabot's, say) are skipped:
nobody on the project wrote those messages, and whoever merges a bot's
pull request writes the title that lands.
"""

from __future__ import annotations

import os
import subprocess
import sys

AREAS = (
    "engine",
    "loader",
    "lift",
    "decompile",
    "analysis",
    "emulate",
    "live",
    "server",
    "front",
    "app",
    "fixtures",
    "fuzz",
    "gate",
    "ci",
    "build",
    "deps",
    "release",
    "docs",
    "plugins",
)
KINDS = ("add", "fix", "improve", "refactor", "perf", "test", "chore", "revert")
TITLE_MAX = 72


def git(*args: str) -> subprocess.CompletedProcess[str]:
    """Run git and return the finished process, output as UTF-8 text."""
    return subprocess.run(["git", *args], capture_output=True, text=True, encoding="utf-8")


def has_commit(ref: str) -> bool:
    """Whether ref names a commit this clone holds."""
    return git("cat-file", "-e", f"{ref}^{{commit}}").returncode == 0


def base_ref(argv: list[str]) -> str | None:
    """The commit the unpushed range starts after, or None when none is known.

    An argument wins, then BORER_COMMITS_BASE (CI sets it to the commit the
    push started from, since after a push origin/main is the pushed commit
    itself), then the branch's upstream, then origin/main. A force push's
    start is fetched when the clone lacks it, since nothing reachable holds
    it any more; when it cannot be had the check fails rather than pass
    commits it never read.
    """
    if argv:
        return argv[0]
    env = os.environ.get("BORER_COMMITS_BASE", "").strip()
    if env and env.strip("0"):
        if not has_commit(env):
            git("fetch", "--quiet", "--no-tags", "origin", env)
        if has_commit(env):
            return env
        sys.exit(f"commits: the push started from {env}, which cannot be fetched; pass a base")
    for ref in ("@{upstream}", "origin/main"):
        if git("rev-parse", "--verify", "--quiet", ref).returncode == 0:
            return ref
    return None


def problems(message: str) -> list[str]:
    """Every way one commit message breaks the format, empty when it keeps it."""
    lines = message.rstrip("\n").split("\n")
    title, rest = lines[0], lines[1:]
    found: list[str] = []
    tag, sep, summary = title.partition("): ")
    if not sep or not tag.startswith("(") or tag[1:] not in AREAS + KINDS:
        found.append(f"title is not `(tag): summary` with a tag from {', '.join(AREAS + KINDS)}")
    elif not summary.strip():
        found.append("title has no summary")
    if len(title) > TITLE_MAX:
        found.append(f"title is {len(title)} characters, the cap is {TITLE_MAX}")
    if not title.isascii() or not title.isprintable():
        found.append("title is not plain ASCII")
    if title.rstrip().endswith("."):
        found.append("title ends with a period")
    if any(line.strip() for line in rest):
        found.append("text below the title; a commit is its title, with no body or trailer")
    return found


def main(argv: list[str]) -> int:
    base = base_ref(argv)
    if base is None:
        print("commits: no upstream or origin/main to compare with; nothing checked")
        return 0
    log = git("log", "--no-merges", "--format=%h%x1f%an%x1f%B%x00", f"{base}..HEAD")
    if log.returncode != 0:
        print(log.stderr.strip())
        return 1
    bad = 0
    records = [r.strip("\n") for r in log.stdout.split("\0") if r.strip()]
    for record in records:
        short, author, message = record.split("\x1f", 2)
        if author.endswith("[bot]"):
            continue
        title = message.partition("\n")[0] or "(empty title)"
        for problem in problems(message):
            bad += 1
            print(f"{short} {title}\n    {problem}")
    print(f"commits: {len(records)} after {base}, {bad} problems")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
