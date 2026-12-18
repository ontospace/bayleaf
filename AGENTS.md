# bayleaf Developer Guide

`bayleaf` is a pure-Rust (`#![forbid(unsafe_code)]`), drop-in replacement for Dafny `4.11.0` targeting Boogie `3.5.5` semantics and external Z3 execution over pipes. See [docs/roadmap.md](docs/roadmap.md) for the full phased plan through LemmaScript fork validation and upstream PR, and [docs/upstream-sync.md](docs/upstream-sync.md) for pulling upstream `dafny-lang/dafny` updates.

## Compatibility Baseline

- **Golden Oracle:** Dafny `4.11.0` + Boogie `3.5.5` + pinned Z3 (`4.12.1` in CI oracle, `5.5.0` local Homebrew parity).
- **Tier 1 (Hard Gate):** CLI flags, all 6 `ExitValue` codes (`0..5`), `--allow-warnings:false` default, UTF-16 `(line,col)` coordinates (0-based diagnostics, 1-based `--log-format`/`--bprint`), summary lines, `--log-format text|csv|trx`, and identical verification verdicts.
- **Tier 2 (Strict Byte-for-Byte Surface):** Machine-parsed logs, caret snippets, primary parse/resolve/verify diagnostics (excluding cascading post-error recovery noise and Z3 timing/rlimit counts).
- **Tier 3 (Accelerated Mode):** Warm Z3 worker pool, LPT scheduling, sound SHA-256 `unsat`-only VC cache, and opt-in `--fast-smt`.

## Workspace Layout

- `crates/bayleaf-core`: UTF-16/UTF-8 spans, diagnostics, `ExitValue (0..5)`, CLI options, SHA-256 helper, VSTest `--log-format` writer.
- `crates/bayleaf-syntax`: Config-aware lexer (`\uXXXX` vs `\U{XXXX}`), lossless CST/AST, full Dafny 4.11.0 parser, `dfyconfig.toml` project config, `.doo` & include loader.
- `crates/bayleaf-resolve`: Name/type resolution (Phase 2–3).
- `crates/bayleaf-rewrite`: Post-resolve rewriters (`ForallStmt`, `Induction`, `QuantifierSplitter`, `AutoTriggers`, `NestedMatch`) (Phase 2–3).
- `crates/bayleaf-boogie`: Boogie `3.5.5` AST, `DafnyPrelude.bpl`, Dafny->Boogie lowering (Phase 2–4).
- `crates/bayleaf-vc`: CFG, `ExpandLambdas`, DSA/WP VCGen, `uses {}` pruning, `VCExpr` type erasure, SMT-LIB2 emission, model localization (Phase 2–4).
- `crates/bayleaf-smt`: External Z3 pipe orchestration, `(reset)`/assertion-batch pool, LPT scheduler, sound SHA-256 `unsat` cache (Phase 2–4).
- `crates/bayleaf-codegen`: Target-neutral DAST lowering and multi-target codegen (`rs`, `js`, `py`, `go`, `cs`, `java`).
- `crates/bayleaf-lsp`: Zero-dependency JSON-RPC stdio LSP server and gutter status provider.
- `crates/bayleaf-driver` & `crates/bayleaf-cli`: End-to-end command dispatch (drop-in compatible when invoked as `dafny` via symlink / `argv[0] == "dafny"`).
- `tools/compat-harness`: Differential oracle against `/opt/homebrew/bin/dafny`, LemmaScript `.dfy` corpus, and the official upstream Dafny `4.11.0` `LitTest` suite (`.dafny-version`, `just setup-dafny-tests`, `just test-dafny`).

## Performance SLA

- **Cold small/medium (`<= 500` lines, ~92% of LemmaScript) & multi-file sweeps:** `>= 10x` faster than Dafny `4.11.0`.
- **Cold large (`> 1000` lines, strict SMT parity):** `>= 4x–6x` faster and `>= 85%` of raw-Z3 Amdahl ceiling.
- **Incremental (single-function edit, warm daemon + cache):** `>= 15x–50x` faster.

## Safety & Lint Rules

1. `#![forbid(unsafe_code)]` workspace-wide.
2. Zero `unwrap()` outside tests (`unwrap_used = "deny"`).
3. Never slice `&str` directly (`string_slice = "deny"`).
4. Always run `just ci` (`fmt-check`, `lint`, `test`, `deny`) before committing.
