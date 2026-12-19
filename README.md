# bayleaf

Pure-Rust, drop-in replacement for Dafny `4.11.0` (`dafny` CLI, diagnostics, parser, and verification pipeline).

[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

> Pure-Rust (`#![forbid(unsafe_code)]`, zero third-party workspace dependencies) drop-in replacement for Dafny `4.11.0`: CLI, parser, name/type resolution, Boogie 3.5.5 lowering & WP VCGen, warm Z3 worker pool + SHA-256 cache, `format` / `audit` / `measure-complexity`, multi-target codegen (`rs`, `js`, `py`, `go`, `cs`, `java`), `bayleaf-lsp` stdio server, experimental tools (`doc`, `generate-tests`, `find-dead-code`, `merge-coverage-reports`), and selectable `--backend=bayleaf` support in LemmaScript ([midspiral/LemmaScript#542](https://github.com/midspiral/LemmaScript/pull/542)).

## Architecture

```mermaid
flowchart LR
    DFY[".dfy / dfyconfig.toml"] --> CORE["bayleaf-core<br/>CLI, UTF-16 spans, diagnostics"]
    CORE --> SYN["bayleaf-syntax<br/>Config-aware lexer, parser & dfyconfig.toml"]
    SYN --> RES["bayleaf-resolve<br/>Modules, types, characteristics"]
    RES --> REW["bayleaf-rewrite<br/>ForallStmt, induction, triggers, match"]
    REW --> BOG["bayleaf-boogie<br/>Boogie 3.5.5 AST & Dafny translator"]
    BOG --> VC["bayleaf-vc<br/>DSA, WP VCGen, uses-pruning, VCExpr erasure"]
    VC --> SMT["bayleaf-smt<br/>Warm Z3 pool, LPT scheduling, SHA-256 cache"]
    RES --> CG["bayleaf-codegen<br/>DAST & 6 targets (rs/js/py/go/cs/java)"]
    CORE --> LSP["bayleaf-lsp<br/>JSON-RPC stdio & gutter status"]
```

## Benchmarks

Measured sequentially against Dafny `4.11.0` (.NET) using `--release` builds on **Apple M2 Max (`Darwin arm64`)**, `rustc 1.100.0`, and **Z3 `5.5.0`**:

| Workload | Dafny `4.11.0` | `bayleaf` (`--release`) | Speedup |
|---|---:|---:|---:|
| CLI cold start (`--version`, 10-run avg) | `109.94 ms` | `3.52 ms` | **`31.3x`** |
| Resolve (`10` `onto-new` files, `--bench`) | `4.173 s` | `0.040 s` | **`103.1x`** |
| Verify cold (`--no-cache`, `10` `<=500L` files, `--bench-verify`) | `10.563 s` | `0.572 s` | **`18.5x`** |
| Verify warm (SHA-256 VC cache, same `10` files, `--bench-verify`) | `10.563 s` | `0.191 s` | **`55.5x`** |

Full-corpus throughput on `onto-new/.lemmascript`:
- Parse & resolve all `265/265` `.dfy` files in **`1.374 s`**; load & validate `DafnyStandardLibraries.doo` in **`155.7 ms`**.
- Cold verify (`--no-cache`) across all `265` `.dfy` files in **`25.231 s`**.

Reproduce locally:

```bash
cargo build --release --workspace
./target/release/compat-harness --bench
./target/release/compat-harness --bench-verify
```

## Current Capability Status

| Surface | Status | Verified Highlights |
|---|---|---|
| `--version`, `--help`, exit codes (`0..5`) | Implemented | `5/5` CLI/smoke parity vs Dafny `4.11.0`, UTF-16 diagnostic spans |
| `resolve` & `format` | Implemented | `1769/1769` (`100.0%`) upstream LitTest parse/resolve (`355` negative matched), `265/265` `onto-new` |
| `verify` (Boogie 3.5.5 + Z3) | Implemented | `718/721` (`99.6%`, `0` SMT-LIB errors) upstream LitTest verify, `12/12` mutation checks, `265/265` verdict parity on `onto-new` (`264` verified + `1` matching exit `4`) |
| `audit`, `measure-complexity` | Implemented | Verification assumption/assurance audit & S-expression complexity report |
| `translate`, `build`, `run`, `test` | Implemented | `45/45` Rust (`rs`) and `45/45` JavaScript (`js`) upstream LitTest `comp` parity; `py`, `go`, `cs`, `java` targets |
| `server` (LSP) & experimental commands | Implemented | Incremental `publishDiagnostics`, gutter status, `doc`, `generate-tests`, `find-dead-code`, `merge-coverage-reports` |
| LemmaScript integration (`--backend=bayleaf`) | Implemented | [midspiral/LemmaScript#542](https://github.com/midspiral/LemmaScript/pull/542) (`yocontra/LemmaScript` `feat/bayleaf-backend`) |

## Quick start

```bash
cargo build --release --bin bayleaf
./target/release/bayleaf --version
./target/release/bayleaf resolve path/to/file.dfy
./target/release/bayleaf verify path/to/file.dfy
```

To invoke `bayleaf` as a drop-in `dafny` replacement on `PATH`, symlink `dafny -> bayleaf` (`bayleaf` accepts Dafny CLI invocations uniformly, including `argv[0] == "dafny"`).

With the `yocontra/LemmaScript` fork (`feat/bayleaf-backend`):

```bash
lsc check --backend=bayleaf path/to/file.ts
# or specify a non-PATH binary:
LSC_BAYLEAF_BINARY=/path/to/bayleaf lsc check --backend=bayleaf path/to/file.ts
```

## Keeping Parity with Upstream Dafny

`bayleaf` tracks a single pinned upstream tag in [.dafny-version](.dafny-version) (`v4.11.0`) with one-command diffing and syncing against `dafny-lang/dafny`:

```bash
just upstream-check                  # check latest dafny-lang/dafny release vs .dafny-version
just upstream-diff                   # generate crate-mapped Markdown diff + DafnyPrelude.bpl diff + LitTests
just sync-dafny latest --run-parity  # pull .dafny-tests, DafnyPrelude.bpl, stdlib .doo archives, and run parity
```

GitHub Actions runs [`.github/workflows/upstream-watch.yml`](.github/workflows/upstream-watch.yml) weekly to open a crate-mapped sync issue when new upstream releases land, and [`.github/workflows/compat.yml`](.github/workflows/compat.yml) reads `.dafny-version` dynamically. See [docs/upstream-sync.md](docs/upstream-sync.md) for details.

## Development

See [docs/roadmap.md](docs/roadmap.md) for the release history and compatibility milestones, [CONTRIBUTING.md](CONTRIBUTING.md), and [AGENTS.md](AGENTS.md) for workspace lints, compatibility tiers, and differential testing:

```bash
just setup-dafny-tests   # fetch pinned Dafny 4.11.0 LitTest suite into .dafny-tests/
just parity              # run smoke, mutation, upstream-parse, comp-lit, and verify-lit parity gates
```
