#!/usr/bin/env python3
"""Build the shipped borer server with profile-guided optimization.

    python scripts/dev/pgo.py --target x86_64-pc-windows-msvc

The release workflow runs this for each target in place of a plain `cargo build
--profile dist`. It builds an instrumented binary (target/pgo/generate), trains it
by running `index` over system binaries this runner has (`TRAINING`), merges the
profiles with the toolchain's llvm-profdata (the `llvm-tools` component), builds
the shipped binary with them into the usual place (target/<target>/dist), and
builds an untrained one (target/pgo/plain). Every training binary is then indexed
by both, and the script fails unless each function's name and text agree: a
trained binary may only be faster, never answer differently.

A target this host cannot run (x86_64-apple-darwin on Apple silicon without
Rosetta) cannot train, so it is built untrained into the usual place and a notice
says so. Every `index` run gets an empty cache, no packs and no symbol server
(scripts/run/golden.py), so nothing on the runner changes the answer.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from dev import licenses, packages  # noqa: E402
from harness.root import ROOT  # noqa: E402
from run import golden  # noqa: E402

MAC = ["/bin/zsh", "/usr/bin/ssh", "/usr/lib/dyld"]
"""Universal system binaries on GitHub's macOS images; borer reads their x86-64 slice."""

TRAINING = {
    "x86_64-pc-windows-msvc": [
        r"C:\Windows\System32\notepad.exe",
        r"C:\Windows\System32\ntdll.dll",
        r"C:\Windows\System32\kernel32.dll",
    ],
    "x86_64-unknown-linux-gnu": [
        "/usr/bin/bash",
        "/usr/bin/ssh",
        "/usr/lib/x86_64-linux-gnu/libc.so.6",
    ],
    "aarch64-apple-darwin": MAC,
    "x86_64-apple-darwin": MAC,
}
"""The binaries each target's instrumented build indexes, present on its runner."""

SHIPPED = ROOT / "target"
"""The target directory of the shipped build, where the release packs it from."""

WORK = SHIPPED / "pgo"
"""Where the instrumented and untrained builds and the profiles go."""


def host() -> str:
    """The triple of the machine this runs on."""
    for line in licenses.run(ROOT, "rustc", "-vV").splitlines():
        if line.startswith("host: "):
            return line.removeprefix("host: ")
    raise SystemExit("rustc -vV names no host")


def runs_here(target: str, machine: str) -> bool:
    """Whether a binary built for `target` runs on `machine`."""
    if target == machine:
        return True
    if (machine, target) == ("aarch64-apple-darwin", "x86_64-apple-darwin"):
        return subprocess.run(["arch", "-x86_64", "/usr/bin/true"]).returncode == 0
    return False


def build(target: str, flags: list[str], target_dir: Path) -> Path:
    """Builds the dist server for `target` with these rustc flags into `target_dir`,
    which wins over CARGO_TARGET_DIR, and returns the binary."""
    env = {k: v for k, v in os.environ.items() if k not in {"RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"}}
    if flags:
        env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join(flags)
    argv = ["cargo", "build", "--locked", "--profile", "dist", "-p", "borer", "--target", target]
    subprocess.run([*argv, "--target-dir", str(target_dir)], cwd=ROOT, env=env, check=True)
    return target_dir / target / "dist" / packages.binary(target)


def profdata(machine: str) -> Path:
    """The toolchain's llvm-profdata."""
    exe = "llvm-profdata.exe" if "windows" in machine else "llvm-profdata"
    sysroot = Path(licenses.run(ROOT, "rustc", "--print", "sysroot"))
    tool = sysroot / "lib" / "rustlib" / machine / "bin" / exe
    if not tool.is_file():
        raise SystemExit(f"{tool} is missing; `rustup component add llvm-tools` installs it")
    return tool


def train(binary: Path, inputs: list[golden.Target], raw: Path, merged: Path, tool: Path) -> None:
    """Indexes each input with the instrumented `binary` and merges its profiles."""
    shutil.rmtree(raw, ignore_errors=True)
    for target in inputs:
        print(f"pgo: training on {target.binary}", flush=True)
        golden.index(str(binary), target)
    profiles = sorted(raw.glob("*.profraw"))
    if not profiles:
        raise SystemExit(f"training wrote no profile into {raw}")
    subprocess.run([tool, "merge", "-o", merged, *profiles], check=True)


def compare(trained: Path, plain: Path, inputs: list[golden.Target]) -> None:
    """Fails unless both binaries index every input to the same records, and to some."""
    for target in inputs:
        ours, theirs = golden.index(str(trained), target), golden.index(str(plain), target)
        if not ours:
            raise SystemExit(f"{target.binary} indexed to no functions; it trains nothing")
        if ours != theirs:
            raise SystemExit(f"the trained build indexes {target.binary} differently")
        print(f"pgo: {target.binary}: {len(ours)} functions identical", flush=True)


def main() -> None:
    """Builds the shipped binary of the target the arguments name."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--target", required=True, choices=sorted(TRAINING))
    target = parser.parse_args().target
    machine = host()
    if not runs_here(target, machine):
        print(f"::notice::{target} cannot run on {machine}; it ships without PGO", flush=True)
        build(target, [], SHIPPED)
        return
    inputs = []
    for path in map(Path, TRAINING[target]):
        if not path.is_file():
            raise SystemExit(f"training binary {path} is missing on this runner")
        inputs.append(golden.Target(path.name, path, None))
    raw, merged = WORK / "raw", WORK / "merged.profdata"
    instrumented = build(target, [f"-Cprofile-generate={raw}"], WORK / "generate")
    train(instrumented, inputs, raw, merged, profdata(machine))
    flags = [f"-Cprofile-use={merged}", "-Cllvm-args=-pgo-warn-missing-function"]
    compare(build(target, flags, SHIPPED), build(target, [], WORK / "plain"), inputs)
    print(f"pgo: {target} trained on {', '.join(t.tag for t in inputs)}", flush=True)


if __name__ == "__main__":
    main()
