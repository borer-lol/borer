# Turning on the package managers

The [release workflow](../.github/workflows/release.yml) publishes Rust crates
from source. It uses [packages.py](../scripts/dev/packages.py) to build the
npm packages and PyPI wheels from the release archives and generate the
Homebrew and Scoop manifests from `SHA256SUMS`.

All five channels went live with v0.2.6. Each section below describes how to
set up a channel again and check that it works. GitHub secrets and variables
go under the borer repository's Settings > Secrets and variables > Actions.

`borer` is taken on npm, so the npm packages live under the scope
`@imjustprism`, which is the npm user named `imjustprism`. The npm token
expires on 2027-01-26; renew it, or move npm to trusted publishing.

## 1. crates.io: `cargo install borer`, `cargo binstall borer`

1. Sign in at https://crates.io with the GitHub account `imjustprism` and
   verify an email address (crates.io refuses to publish without one).
2. Account Settings > API Tokens > New Token: name `borer release`, scopes
   `publish-new` and `publish-update`, crate pattern `borer*` (it covers
   `borer`, `borer-engine`, `borer-front` and `borer-live`).
3. Add it as the secret `CARGO_REGISTRY_TOKEN`.

The crates job publishes `borer-engine`, `borer-front`, `borer-live` and `borer`
in that order. On a rerun it skips versions already listed in the crates.io
index and publishes only the missing ones. If the index lookup fails, the
job stops.

Verify: `cargo binstall borer --no-confirm` (it takes the release archive
named in `[package.metadata.binstall]` of `crates/borer/Cargo.toml`).

## 2. npm: `npm install -g @imjustprism/borer`, `npx -y @imjustprism/borer`

1. Create the account `imjustprism` at https://www.npmjs.com (its name is
   the scope) and turn on two-factor authentication.
2. Access Tokens > Generate New Token > Granular Access Token: name
   `borer release`, Packages and scopes: Read and write, All packages (the
   five names do not exist yet, so they cannot be picked one by one), and
   allow it to bypass two-factor authentication for publishing. Note its
   expiry date: npm limits how long a write token lives, and an expired one
   fails the npm job until it is replaced.
3. Add it as the secret `NPM_TOKEN`.

The next tag publishes `@imjustprism/borer-win32-x64`,
`@imjustprism/borer-linux-x64`, `@imjustprism/borer-darwin-x64`,
`@imjustprism/borer-darwin-arm64` and then `@imjustprism/borer`, each
public and with provenance. After the first publish, the token can be narrowed to those
five packages, or replaced by npm trusted publishing (each package's
Settings > Trusted Publisher: GitHub Actions, `borer-lol/borer`,
workflow `release.yml`), which needs no secret but a change to the npm job.

Verify: `npx -y @imjustprism/borer --version`

## 3. PyPI: `pipx install borer`, `uvx borer`

PyPI publishing uses trusted publishing, so there is no token to store.

1. Create an account at https://pypi.org and turn on two-factor
   authentication.
2. Open the existing [borer publishing settings](https://pypi.org/manage/project/borer/settings/publishing/).
   Add a GitHub publisher with owner `borer-lol`, repository `borer`, workflow
   name `release.yml` and environment name `pypi`. Check the owner again
   after a repository transfer.
3. Add the repository variable (Variables tab, not Secrets) `PYPI_PUBLISH`
   with the value `true`. The `pypi` environment is created by the first
   run; it needs no settings.

The next tag uploads the four wheels (Windows x64, manylinux x86_64, macOS
x86_64 and arm64); a rerun skips the files PyPI already has.

Verify: `uvx borer --version`

## 4. Homebrew: `brew install imjustprism/tap/borer`

1. Create the public repository `imjustprism/homebrew-tap` with a README
   (so it has a default branch). Copy `packaging/homebrew/borer.rb` to
   `Formula/borer.rb` in it and push: that makes v0.2.5 installable at once.
2. Create a fine-grained personal access token (GitHub Settings > Developer
   settings > Fine-grained tokens): name `borer tap`, resource owner
   `imjustprism`, only the repository `imjustprism/homebrew-tap`,
   permission Contents: Read and write. It expires; renew it before then.
3. Add it as the secret `HOMEBREW_TAP_TOKEN`.

Each tag then commits the new `Formula/borer.rb` to the tap.

Verify: `brew install imjustprism/tap/borer && brew test borer`

## 5. Scoop: `scoop install imjustprism/borer`

1. Create the public repository `imjustprism/scoop-bucket` with a README.
   Copy `packaging/scoop/borer.json` to `bucket/borer.json` in it and push.
2. Create a fine-grained personal access token as in step 4, for the
   repository `imjustprism/scoop-bucket` only, Contents: Read and write.
3. Add it as the secret `SCOOP_BUCKET_TOKEN`.

Each tag then commits the new `bucket/borer.json`. The manifest also carries
`checkver` and `autoupdate`, so Scoop's own updater (Excavator) can bump it
from GitHub releases if the token ever lapses.

Verify:

```powershell
scoop bucket add imjustprism https://github.com/imjustprism/scoop-bucket
scoop install imjustprism/borer; borer --version
```

## Afterwards

- The next `v*` tag runs everything; the `registries` job of that run lists
  which publishers were on (`crates=true` and so on). A job left off shows
  as skipped and the release stays green.
- To try a package, use a checkout of the matching tag so that the package
  metadata and license match the release. Run
  `gh release download <tag> -R borer-lol/borer -D dist`, then
  `python scripts/dev/packages.py npm dist out` (or `wheels dist out`,
  `manifests dist`).
