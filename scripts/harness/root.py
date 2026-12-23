"""The checkout these helpers belong to.

A script may live in a subdirectory. The root is the directory that holds
both `Cargo.toml` and `crates`, not the script's parent.
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path


def repo_root() -> Path:
    """Returns the borer checkout this file belongs to."""
    for parent in Path(__file__).resolve().parents:
        if (parent / "Cargo.toml").is_file() and (parent / "crates").is_dir():
            return parent
    raise SystemExit("borer repo root not found")


ROOT = repo_root()


def main_checkout() -> Path:
    """The checkout every linked worktree of this repository belongs to; this one without git."""
    common = subprocess.run(
        ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    ).stdout.strip()
    return Path(common).parent if common else ROOT


def built_exe(profile: str) -> str:
    """Returns the native executable path under Cargo's selected target directory."""
    target = os.environ.get("CARGO_TARGET_DIR") or ROOT / "target"
    name = "borer.exe" if os.name == "nt" else "borer"
    return os.path.abspath(os.path.join(target, profile, name))
