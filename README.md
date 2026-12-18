# bayleaf

Pure-Rust, drop-in replacement for Dafny `4.11.0` (`dafny` CLI, diagnostics, parser, and verification pipeline).

[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

> **Status: Phases 0–8 Complete.**
> Pure-Rust (`#![forbid(unsafe_code)]`, zero external crates in the main workspace) drop-in replacement for Dafny `4.11.0`: CLI, parser, name/type resolution, Boogie 3.5.5 lowering & WP VCGen, warm Z3 worker pool + SHA-256 cache, `format` / `audit` / `measure-complexity`, multi-target codegen (`rs`, `js`, `py`, `go`, `cs`, `java`), `bayleaf-lsp` stdio server, experimental tools (`doc`, `generate-tests`, `find-dead-code`, `merge-coverage-reports`), and selectable `--backend=bayleaf` support in [yocontra/LemmaScript](https://github.com/yocontra/LemmaScript/tree/feat/bayleaf-backend).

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

## Current Capability Status

| Surface | Status | Verified Highlights |
|---|---|---|
| `--version`, `--help`, exit codes (`0..5`) | Implemented | Exact Dafny `4.11.0` CLI parity & UTF-16 diagnostic spans |
| `resolve` & `format` | Implemented | Config-aware lexer/parser, `--print` / `--check` formatting |
| `verify` (Boogie 3.5.5 + Z3) | Implemented | `256/256` on `onto-new/.lemmascript`, `100/100` 10-seed parity, `12/12` mutation checks |
| Performance (`onto-new` subsets) | Verified | `32.3x` cold / `250.1x` warm on 10-file subset; `39.6x` on 18 `scripts/lib/*.dfy` files |
| `audit`, `measure-complexity` | Implemented | Verification assumption/assurance audit & S-expression complexity report |
| `translate`, `build`, `run`, `test` | Implemented | DAST lowering + `rs`, `js`, `py`, `go`, `cs`, `java` codegen |
| `server` (LSP) & experimental commands | Implemented | Incremental `publishDiagnostics`, gutter status, `doc`, `generate-tests`, `find-dead-code`, `merge-coverage-reports` |
| LemmaScript integration (`--backend=bayleaf`) | Implemented | Forked `feat/bayleaf-backend`; `3/3` self-check (`4.14x` end-to-end vs `dafny`), `97/108` `examples/*.dfy` |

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

## Development

See [docs/roadmap.md](docs/roadmap.md) for the full Phase 0–8 execution record, [CONTRIBUTING.md](CONTRIBUTING.md), and [AGENTS.md](AGENTS.md) for workspace lints, compatibility tiers, and differential testing:

```bash
just setup-dafny-tests   # fetch pinned Dafny 4.11.0 LitTest suite into .dafny-tests/
just test-all            # run Rust tests, LemmaScript corpus, and upstream Dafny LitTest suite
```
