# Contributing to borer

Thanks for helping. Before you open a pull request:

- Open it against `dev`. `main` only moves when a release is cut.
- Run `python scripts/gate.py`. It runs what CI runs, and CI must pass.
- Follow [`borer.rules`](borer.rules): commit titles look like
  `(area): summary`, one concern per commit.
- Never commit a pack (`packs/*.borer`) or anything from one.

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
