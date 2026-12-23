<p align="center">
  <a href="https://borer.lol">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="brand/banner-dark.png">
      <img alt="borer: reverse engineering tool built for humans and AI" src="brand/banner-light.png" width="100%">
    </picture>
  </a>
</p>

<p align="center">
  <a href="https://github.com/borer-lol/borer/releases/latest"><img alt="Release" src="https://img.shields.io/github/v/release/borer-lol/borer?style=flat-square&labelColor=0b0c0e&color=26272b&label=release&logo=github&logoColor=EEEDE8"></a>
  <a href="https://github.com/borer-lol/borer/actions/workflows/ci.yml?query=branch%3Adev"><img alt="CI" src="https://github.com/borer-lol/borer/actions/workflows/ci.yml/badge.svg?branch=dev"></a>
  <a href="#license"><img alt="MIT license for Borer source" src="https://img.shields.io/badge/license-MIT-26272b?style=flat-square&labelColor=0b0c0e&color=26272b"></a>
</p>

borer is a reverse engineering tool for people and AI agents, written in Rust.
It disassembles, decompiles and emulates compiled programs, as a desktop app, a
command line tool and an MCP server.

- **Formats:** PE, ELF, Mach-O, raw code and memory dumps
- **Architectures:** x86, x86-64, arm64, 32-bit ARM and RISC-V
- **Runs on:** Windows, macOS and Linux

borer is at an early stage, and its commands and output still change between
releases.

## Install

macOS and Linux:

```bash
curl -fsSL https://borer.lol/install | sh
```

Windows (PowerShell):

```powershell
irm https://borer.lol/install.ps1 | iex
```

This installs the command line tool and adds the MCP server to the AI clients it
finds. `borer setup --apply` adds it again later. By hand, most clients take:

```json
{ "mcpServers": { "borer": { "command": "/path/to/borer", "args": [] } } }
```

The desktop app is on the
[releases page](https://github.com/borer-lol/borer/releases/latest). To build
the command line tool from source, run `cargo build --release`.

## Use

```bash
borer triage    program.exe                  # what the file is and where to start
borer decompile program.exe <address|name>   # one function as pseudo-C
borer help                                   # every command
```

The [documentation](https://borer.lol/docs) covers the rest. To contribute, see
[CONTRIBUTING.md](CONTRIBUTING.md).

## Thanks

Greptile reviews borer's code for free through its open source program.

[![Greptile: The War on Bugs](https://www.greptile.com/badge.svg)](https://www.greptile.com/?utm_source=oss_badge&utm_medium=readme&utm_campaign=greptile_for_open_source)

## License

borer's source code is under the [MIT License](LICENSE). The desktop app links
GPL-licensed components of Zed, so its executable is distributed under the
[GNU GPL v3](packaging/borer-app/COPYING). Third-party notices are in
[NOTICE](NOTICE).
