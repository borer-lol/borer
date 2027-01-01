#!/usr/bin/env python3
"""Rebuild the MCP server and install it at the path .mcp.json pins.

    python scripts/dev/refresh_mcp.py

Builds the server with the shipped `dist` profile in a side target directory.
The new copy replaces `target/mcp/borer` (`borer.exe` on Windows) once it is
complete. On Windows a connected client can keep the old copy locked, so
the script moves it aside if needed.

Restart the MCP client afterwards: a running session keeps the binary it
launched, whatever the file on disk now holds.
"""

from __future__ import annotations

import contextlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from harness.root import ROOT  # noqa: E402


def displace(path: Path) -> str | None:
    """Moves a running server out of the way so a new one can take its path.

    Windows refuses to overwrite the image of a running process but allows
    renaming it: the open handles a connected client holds follow the file,
    and the next launch reads whatever now sits at the pinned path. Stale
    copies are cleaned up on the following run, once nothing holds them.

    Args:
        path: The pinned server path.

    Returns:
        The old server's new path, or None if it could not be moved.
    """
    if path.is_symlink() or not path.is_file():
        return None
    for n in range(64):
        stale = f"{path}.old{n}"
        if os.path.exists(stale):
            try:
                os.remove(stale)
            except OSError:
                continue
        try:
            os.replace(path, stale)
        except OSError:
            continue
        return stale
    return None


def main() -> int:
    """Build the release server and copy it to the pinned path."""
    exe = "borer.exe" if sys.platform == "win32" else "borer"
    build_dir = ROOT / "target" / "mcpbuild"
    built = build_dir / "dist" / exe
    installed = ROOT / "target" / "mcp" / exe
    cmd = ["cargo", "build", "-p", "borer", "--profile", "dist", "--target-dir", str(build_dir)]
    print(f"[run ] {' '.join(cmd)}", flush=True)
    if subprocess.run(cmd, cwd=ROOT).returncode != 0:
        return 1
    if not built.is_file():
        print(f"[FAIL] {built} was not produced")
        return 1
    installed.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=installed.parent) as tmp:
        staged = shutil.copy2(built, tmp)
        try:
            os.replace(staged, installed)
        except PermissionError:
            if sys.platform != "win32":
                raise
            old = displace(installed)
            if old is None:
                print(f"[FAIL] {installed} could not be moved aside")
                return 1
            # On Windows neither rename overwrites a concurrent installation.
            try:
                os.rename(staged, installed)
            except OSError:
                with contextlib.suppress(FileExistsError):
                    os.rename(old, installed)
                raise
            print("[note] a connected client held the old server; it was moved aside")
    head = subprocess.run(
        ["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True, text=True
    )
    stamp = head.stdout.strip() or "unknown"
    print(f"[ok  ] installed {installed} at {stamp}")
    print("restart the MCP client to pick it up")
    return 0


if __name__ == "__main__":
    sys.exit(main())
