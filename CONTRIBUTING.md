# Contributing to borer

Thanks for helping. Before you open a pull request:

- Open it against `dev`. `main` only moves when a release is cut.
- Run `python scripts/gate.py`. It runs what CI runs, and CI must pass.
- Follow [`borer.rules`](borer.rules): commit titles look like
  `(area): summary`, one concern per commit.
- Never commit a pack (`packs/*.borer`) or anything from one.

## Where a test goes

Integration tests are in `tests/`, one folder per category. Each folder except
`scripts` and `support` is a test target of the crate named here (`app` and
`live` have one target per file). Unit tests stay in `src/`, beside the code
they test.

| Folder | What it tests | Crate |
| --- | --- | --- |
| `loader` | reading PE, ELF and Mach-O files, dumps, debug information | `borer-engine` |
| `lift` | decoders, lifters and emulators of each architecture | `borer-engine` |
| `decompile` | the decompiled text of every architecture | `borer-engine` |
| `analysis` | functions, classes, references, search, protections, edits | `borer-engine` |
| `output` | listings, views and answers | `borer-engine` |
| `hostile` | damaged input, with time and memory bounds | `borer-engine` |
| `perf` | timings, ignored unless asked for | `borer-engine` |
| `sweep` | whole binaries, ignored unless asked for | `borer-engine` |
| `server` | the MCP server and the CLI | `borer` |
| `live` | reading a running process: `cpu` has a process of its own | `borer-live` |
| `app` | the desktop app, run from `app/` | `borer-app` |
| `scripts` | the Python scripts | none |
| `support` | images, writers and checks the other folders share | none |

Run one category, or the tests in it whose path holds a word:

```text
cargo test -p borer-engine --test decompile
cargo test -p borer-engine --test decompile shifts
python -m unittest discover -s tests/scripts
```

A new file needs a `mod` line in its folder's `main.rs` or `mod.rs`. A new
category also needs a `[[test]]` entry in its crate's `Cargo.toml`.

`app` and `live` have no `main.rs`, because their tests cannot share a process:
one sets the app's folders, one runs on the main thread, one counts processor
time. Each new file there needs its own `[[test]]` entry in
`app/borer-app/Cargo.toml` or `crates/borer-live/Cargo.toml`. Without the entry
Cargo never compiles it.

## License of contributions

Borer's original source code, including the desktop app source, is available
under the [MIT License](LICENSE). Third-party code retains its own terms.
See the [desktop distribution terms](README.md#license).

By submitting a contribution (code, documentation, tests or anything else) you
agree that:

1. you wrote it, or otherwise have the right to submit it;
2. you license your original contribution under the MIT License; and
3. you grant imjustprism a perpetual, worldwide, non-exclusive, royalty-free,
   irrevocable license to use, modify, sublicense and relicense it, including
   under commercial or other license terms.

You keep the copyright in your contribution. If you cannot agree to this,
please open an issue describing the change instead of a pull request.
