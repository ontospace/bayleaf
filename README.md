# bayleaf

Pure-Rust, drop-in replacement for Dafny `4.11.0` (`dafny` CLI, diagnostics, parser, and verification pipeline).

[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

> **Status: Phase 0–1 (CLI, Diagnostics, and Full Dafny 4.11.0 Parser).**
> `bayleaf` currently implements exact Dafny `4.11.0` CLI option handling, UTF-16 diagnostic formatting, `--version`, `--help`, and `resolve` (lexing and parsing). Verification lowering (`verify`), `.doo` standard library resolution, formatting, codegen, and LSP are staged across subsequent phases and currently fail closed rather than claiming unimplemented behavior.

## Architecture

```mermaid
flowchart LR
    DFY[".dfy / dfyconfig.toml"] --> CORE["bayleaf-core<br/>CLI, UTF-16 spans, diagnostics"]
    CORE --> SYN["bayleaf-syntax<br/>Config-aware lexer & Dafny 4.11.0 parser"]
    SYN --> RES["bayleaf-resolve<br/>Modules, types, characteristics"]
    RES --> REW["bayleaf-rewrite<br/>ForallStmt, induction, triggers, match"]
    REW --> BOG["bayleaf-boogie<br/>Boogie 3.5.5 AST & Dafny translator"]
    BOG --> VC["bayleaf-vc<br/>DSA, WP VCGen, uses-pruning, VCExpr erasure"]
    VC --> SMT["bayleaf-smt<br/>Warm Z3 pool, LPT scheduling, BLAKE3 cache"]
```

## Current Capability Status

| Surface | Status | Notes |
|---|---|---|
| `--version`, `--help` | Implemented | Exact `4.11.0` version output |
| CLI options & exit codes (`0..5`) | Implemented | `--allow-warnings:false`, `--unicode-char:false` deprecation error |
| UTF-16 spans & diagnostics | Implemented | 0-based diagnostics, 1-based log coords |
| `resolve` (lex + parse + includes) | Implemented | Full Dafny 4.11.0 grammar (`@Attribute`, `{:attr}`, `lemma`, `datatype`, `trait`, `module`) |
| Type resolution & name checking | Planned (Phase 2–3) | Crate boundary defined in `bayleaf-resolve` |
| `verify` (Boogie 3.5.5 + Z3) | Planned (Phase 2–4) | Fails closed until lowering lands |
| `format`, `translate`, `server` | Planned (Phase 5–7) | Not yet implemented |

## Quick start

```bash
cargo build --release --bin bayleaf
./target/release/bayleaf --version
./target/release/bayleaf resolve path/to/file.dfy
```

To invoke `bayleaf` as a drop-in `dafny` replacement on `PATH`, symlink `dafny -> bayleaf`.

## Development

See [docs/roadmap.md](docs/roadmap.md) for the full phased plan (including LemmaScript integration and upstream PR), [CONTRIBUTING.md](CONTRIBUTING.md), and [CLAUDE.md](CLAUDE.md) for workspace lints, compatibility tiers, and differential testing:

```bash
just setup-dafny-tests   # fetch pinned Dafny 4.11.0 LitTest suite into .dafny-tests/
just test-all            # run Rust tests, LemmaScript corpus, and upstream Dafny LitTest suite
```
