# bayleaf Developer Guide

`bayleaf` is a pure-Rust (`#![forbid(unsafe_code)]`), drop-in replacement for the pinned upstream Dafny nightly in [.dafny-version](.dafny-version) (currently `nightly-2026-12-28-60a6cc8` / `4.11.1+60a6cc8`), targeting Boogie `3.5.8` semantics with Z3 bundled in-process (vendored `z3` crate). An external Z3 process over pipes is used only with `--solver-path` or `BAYLEAF_Z3_PATH`. See [docs/upstream-sync.md](docs/upstream-sync.md) for pulling upstream `dafny-lang/dafny` nightly updates.

## Hard Rule: 1:1 Parity with Dafny

`bayleaf` tracks and pins the latest upstream `dafny-lang/dafny` nightly in [.dafny-version](.dafny-version) (no longer pinned to `4.11.0`) and must behave exactly like that pinned nightly. This rule has priority over compatibility with older `bayleaf` versions, speed, and convenience.

- **Same behavior:** verdicts, exit codes, diagnostics (text and position), summary lines, option defaults, output file names and layout, and the behavior of compiled programs. If Dafny rejects a program or a target, `bayleaf` rejects it too.
- **Dafny decides:** take expected results from a real run of the pinned upstream Dafny nightly (`just setup-dafny` installs it to `.dafny-bin/dafny/dafny`), never from `bayleaf` output or from memory.
- **A difference is a bug:** fix it. Do not document it as intended, and do not add an exception, unless the project owner approves that exception.

## Compatibility Baseline

- **Golden Oracle:** Pinned upstream Dafny nightly (`.dafny-version`, currently `nightly-2026-12-28-60a6cc8` / `4.11.1+60a6cc8`) + Boogie `3.5.8` + Z3 (`4.12.1` and `4.16.0` bundled in upstream nightly; stdlib `.doo` manifests target `4.16.0`; `5.5.0` local Homebrew parity).
- **Tier 1 (Hard Gate):** CLI flags, all 6 `ExitValue` codes (`0..5`), `--allow-warnings:false` default, UTF-16 `(line,col)` coordinates (0-based diagnostics, 1-based `--log-format`/`--bprint`), summary lines, `--log-format text|csv|trx`, and identical verification verdicts.
- **Tier 2 (Strict Byte-for-Byte Surface):** Machine-parsed logs, caret snippets, primary parse/resolve/verify diagnostics (excluding cascading post-error recovery noise and Z3 timing/rlimit counts).
- **Tier 3 (Accelerated Mode):** Warm Z3 worker pool, LPT scheduling, and sound SHA-256 VC cache (`unsat` and deterministic `sat` results). `--fast-smt` is accepted but has no effect.

## Workspace Layout

- `crates/bayleaf-core`: UTF-16/UTF-8 spans, diagnostics, `ExitValue (0..5)`, CLI options, SHA-256 helper, VSTest `--log-format` writer.
- `crates/bayleaf-syntax`: Config-aware lexer (`\uXXXX` vs `\U{XXXX}`), AST, full Dafny parser, `dfyconfig.toml` project config, `.doo` & include loader.
- `crates/bayleaf-resolve`: Name/type resolution.
- `crates/bayleaf-rewrite`: Post-resolve rewriters (`ForallStmt`, `Induction`, `QuantifierSplitter`, `AutoTriggers`, `NestedMatch`).
- `crates/bayleaf-boogie`: Boogie `3.5.8` AST, `DafnyPrelude.bpl`, Dafny->Boogie lowering (including lambda lifting).
- `crates/bayleaf-vc`: CFG, DSA/WP VCGen, `uses {}` pruning, `VCExpr` type erasure, SMT-LIB2 emission, model localization.
- `crates/bayleaf-prover`: Pure-Rust proof utilities and fast-path prover helpers (no external solver process I/O).
- `crates/bayleaf-smt`: In-process Z3 workers (each VC as SMT-LIB2 in a new context) by default, external Z3 pipe orchestration as an override, `(reset)`/assertion-batch pool, LPT scheduler, sound SHA-256 VC cache.
- `crates/bayleaf-codegen`: Target-neutral DAST lowering and multi-target codegen (`rs`, `js`, `py`, `go`, `cs`, `java`).
- `crates/bayleaf-lsp`: Zero-dependency JSON-RPC stdio LSP server and gutter status provider.
- `crates/bayleaf-wasm`: `wasm32-unknown-unknown` bindings for in-memory parsing, resolution, formatting, project analysis, Boogie and VC compilation, and report formatting (isolated from `smt`/`driver`/`lsp`/`codegen`).
- `crates/bayleaf-codegen-wasm`: Separate, lazy-loaded WebAssembly bindings for multi-target codegen, so that `bayleaf-wasm` stays small (isolated from `smt`/`driver`/`lsp`).
- `playground`: Browser playground on both WebAssembly crates, deployed to GitHub Pages by `.github/workflows/pages.yml` (`just playground-wasm`, `just playground-dev`, `just playground-build`, `just playground-test`).
- `crates/bayleaf-driver` & `crates/bayleaf-cli`: End-to-end command dispatch (drop-in compatible when invoked as `dafny` via symlink / `argv[0] == "dafny"`).
- `tools/compat-harness`: Differential oracle against the pinned upstream Dafny nightly `dafny` binary and `LitTest` suite (`.dafny-version`, `just setup-dafny`, `just setup-dafny-tests`, `just test-dafny`).
- `layer-rules.json` & `docs/architecture/package-graph.md`: Declared package layer rules and auto-generated Mermaid dependency graph (`just graph` / `just graph-check`).

## Performance SLA

- **Cold small/medium (`<= 500` lines) & multi-file sweeps:** `>= 10x` faster than upstream Dafny.
- **Cold large (`> 1000` lines, strict SMT parity):** `>= 4x–6x` faster and `>= 85%` of raw-Z3 Amdahl ceiling.
- **Incremental (single-function edit, warm daemon + cache):** `>= 15x–50x` faster.

## Safety & Lint Rules

1. `#![forbid(unsafe_code)]` workspace-wide.
2. Zero `unwrap()` outside tests (`unwrap_used = "deny"`).
3. Never slice `&str` directly (`string_slice = "deny"`).
4. Always run `just ci` (`fmt-check`, `lint`, `test`, `deny`, `graph-check`) before committing.
