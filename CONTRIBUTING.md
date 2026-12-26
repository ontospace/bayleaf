# Contributing to bayleaf

Maintainer architecture and parity rules live in [AGENTS.md](AGENTS.md).

## Prerequisites

- [mise](https://mise.jdx.dev): `mise install` sets up the pinned Rust, `just`, and Z3 from [`mise.toml`](mise.toml)
- `just`
- Differential oracle tests use the upstream Dafny nightly pinned in [`.dafny-version`](.dafny-version) (`just setup-dafny` installs it to `.dafny-bin/dafny/dafny`) and Z3 `4.12.1`

## Build and test commands

All commands are defined in the [Justfile](Justfile):

| Command | Purpose |
|---|---|
| `just fmt` | Format Rust code. |
| `just fmt-check` | Verify formatting. |
| `just lint` | Run clippy with workspace-strict lints. |
| `just check` | Type-check the workspace. |
| `just test` | Run workspace unit and integration tests. |
| `just deny` | Check dependency advisories, licenses, bans, and sources (needs network). |
| `just setup-dafny` | Download the pinned upstream Dafny nightly oracle into `.dafny-bin/dafny/dafny`. |
| `just setup-dafny-tests` | Sparse-checkout the pinned upstream Dafny nightly `LitTest` suite. |
| `just compat` | Run differential oracle checks against the pinned upstream Dafny nightly and a Dafny corpus. |
| `just test-dafny` | Run `compat-harness --upstream-parse` across the pinned upstream Dafny nightly `LitTest` suite. |
| `just parity` | Run smoke, mutation, upstream parse, compile, and verify suites. |
| `just sync-dafny` | Pull updated assets from the latest (or specified) upstream Dafny nightly. |
| `just test-all` | Run Rust tests, corpus checks, and upstream Dafny `LitTest` suite. |
| `just ci` | Run formatting, lints, tests, deny, and package graph checks. |

## Code style and safety

- `#![forbid(unsafe_code)]` workspace-wide.
- Never use `unwrap()` outside tests (`unwrap_used = "deny"`).
- Never slice strings directly (`string_slice = "deny"`).
- Keep error spans in UTF-16 code units (0-based in diagnostics, 1-based in logs).
