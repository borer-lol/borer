<!-- Target dev. Keep private reports out of public PRs. See https://github.com/borer-lol/borer/blob/dev/.github/SECURITY.md -->
<!-- Redact credentials, personal details and local paths before pasting output or uploading screenshots. -->
## What changes and why?

<!-- Describe the problem, who sees it, and the behavior before and after. Link a related issue if there is one. -->

## How to verify

<!-- Give the smallest reproducible steps, expected result and actual result. List commands run, results and any checks skipped. -->
<!-- For a fix, name the regression test that fails before the change. For performance work, include tests/perf results on the same input and host before and after. -->

## Review notes

<!-- Name affected components and anything that could break. Delete this section if there is nothing to flag. -->
<!-- Show changed CLI output or MCP schemas. For visible desktop changes, include the OS and screenshots. For engine changes, flag any effect on accuracy or determinism. -->

## Before review

- [ ] This PR targets `dev`. Each commit covers one concern and follows the [commit format](https://github.com/borer-lol/borer/blob/dev/CONTRIBUTING.md).
- [ ] `python scripts/gate.py` passed.
- [ ] I excluded private data, proprietary samples, packs and anything derived from packs.
- [ ] I agree to the [contribution license terms](https://github.com/borer-lol/borer/blob/dev/CONTRIBUTING.md#license-of-contributions).
