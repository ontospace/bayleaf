# bayleaf Roadmap

`bayleaf` is a pure-Rust (`#![forbid(unsafe_code)]`), drop-in replacement for Dafny `4.11.0`, targeting Boogie `3.5.5` semantics and external Z3 execution over pipes.

## Compatibility Baseline and Tiers

- **Golden Oracle:** Dafny `4.11.0` + Boogie `3.5.5` + pinned Z3 (`4.12.1` in CI oracle, `5.5.0` local Homebrew parity).
- **Primary Test Suites:**
  1. Official upstream `dafny-lang/dafny@v4.11.0` `LitTest` integration suite (`just setup-dafny-tests`, `just test-dafny`).
  2. Real-world LemmaScript `.dfy` corpus (`onto-new` and `apparish`, `just compat`).
  3. `bayleaf`'s own unit, integration, and mutation tests (`just test`).
- **Tier 1 (Hard Gate — Drop-in Parity):** CLI flags (modern + legacy `/flag:val`), all 6 `ExitValue` codes (`0..5`), `--allow-warnings:false`, UTF-16 `(line,col)` coordinates (`0`-based diagnostics, `1`-based `--log-format`/`--bprint`), summary lines, `--log-format text|csv|trx`, and identical verification verdicts.
- **Tier 2 (Strict Byte-for-Byte Surface):** Machine-parsed logs, caret snippets, primary parse/resolve/verify diagnostics (excluding cascading post-error recovery noise and Z3 timing/rlimit counts).
- **Tier 3 (Accelerated Mode):** Warm Z3 worker daemon (`bayleafd`), LPT longest-VC-first scheduling, sound BLAKE3 `unsat`-only VC cache, and opt-in `--fast-smt`.

## Performance SLA

- **Cold small/medium (`<= 500` lines, ~92% of LemmaScript) & multi-file `lsc check` sweeps:** `>= 10x` faster than Dafny `4.11.0`.
- **Cold large (`> 1,000` lines, strict SMT parity):** `>= 4x–6x` faster and `>= 85%` of raw-Z3 Amdahl ceiling.
- **Incremental (single-function edit, warm daemon + VC cache):** `>= 15x–50x` faster.

---

## Phased Plan

### Phase 0–1 — Bootstrap, CLI, Diagnostics & Full Dafny 4.11.0 Parser (Done)

- Pure-Rust 10-crate workspace with `pg_accel`-grade lints, `deny.toml`, `prek`, `Justfile`, CI (`ubuntu-latest` + `macos-14`), and `compat-harness`.
- UTF-16 spans, all 6 `ExitValue` codes (`0..5`), Dafny snippet renderer, CLI option parity, config-aware lexer, and full Dafny `4.11.0` parser.
- Verified baseline:
  - `Smoke checks`: `5/5` matched Dafny `4.11.0`.
  - `onto-new/.lemmascript`: `265/265` (`100%`) parsed in `0.714s`.
  - `DafnyStandardLibraries.doo` (`18,501` LOC): `PASS` in `23.5ms`.
  - 10-file `resolve` benchmark: `0.041s` vs `5.887s` (`142.6x`).
  - Upstream Dafny `4.11.0` `LitTest` parse parity: `1,541/1,914` (`80.5%`).

### Phase 2 — LemmaScript Verification Slice & 10x Proof Point (Done)

- Implemented `bayleaf-resolve` (legacy `TypeProxy` unification, type characteristics, opaque types, `const`, `datatype`, tuples, `real`, `char` UTF-16/scalar, collections, higher-order closures, `while`/`for`/early `return`/`break`, havoc, `assign-such-that`, `decreases`).
- Implemented `bayleaf-rewrite` (`ForallStmt`, `Induction`, `QuantifierSplitter`, `AutoTriggers`, `NestedMatch`).
- Implemented `bayleaf-boogie` (`DafnyPrelude.bpl` `#if` preprocessor, WF + correctness VCs, `Fuel`/`CanCall`/`Lit`).
- Implemented `bayleaf-vc` (`ExpandLambdas`, DSA/WP VCGen, `uses {}` `Prune`, `VCExpr` polymorphic erasure, SMT-LIB2 emission, error localization).
- Implemented `bayleaf-smt` (warm Z3 worker pool, `(reset)`/assertion-batch protocol + incremental binary-split fallback, LPT scheduling, BLAKE3 `unsat` cache).
- Verified baseline:
  - `Smoke checks`: `5/5` matched Dafny `4.11.0`.
  - `onto-new/.lemmascript` non-`Std.*` corpus (`--no-cache`): `262/262` (`100%`) verified in `63.850s` (`2` `Std.*` files deferred to Phase 3).
  - Mutation soundness check: `12` rejected with exit `4`, `0` false accepts.
  - Seed parity (`10` seeds x `10` files): `100` passed, `0` failed.
  - 10-file verify benchmark (`<= 500` LOC): `10.609s` Dafny vs `0.577s` bayleaf cold (**`18.4x`**) and `0.156s` bayleaf warm (**`68.1x`**).

### Phase 3 — Full Language, Modules & `.doo` Standard Libraries (Done)

- Complete module system (`include`, dotted modules, `import opened`, `refines`, abstract modules, `export provides/reveals`), `.doo`/`.dtr` option-compatibility checks, and `DafnyStandardLibraries.doo` resolution (unlocking all `Std.*` files in `onto-new`).
- Support `class`, `trait`, arrays, dynamic frames (`reads`/`modifies`/`fresh`/`old`/`unchanged`), `twostate`, `newtype`/`subset` witnesses, bitvectors, `ORDINAL`, `codatatype`/`least`/`greatest`, iterators, and opt-in `--type-system-refresh` (`PreTypeResolver`).
- Verified baseline:
  - `Smoke checks`: `5/5` matched Dafny `4.11.0`.
  - `DafnyStandardLibraries.doo` (`18,501` LOC): `PASS` in `124.3ms` (`0 errors`).
  - Upstream Dafny `4.11.0` `LitTest` resolve parity: `1,560/1,575` (`99.0%`; `0` negative-parse failures).
  - `onto-new/.lemmascript` full corpus (`--no-cache`, including `Std.*` files): `264/264` (`100%`) resolved in `1.242s` and verified in `20.891s`.
  - Mutation soundness check: `12` rejected with exit `4`, `0` false accepts.
  - Seed parity (`10` seeds x `10` files): `100` passed, `0` failed.
  - 10-file verify benchmark (`<= 500` LOC): `10.871s` Dafny vs `0.545s` bayleaf cold (**`19.9x`**) and `0.233s` bayleaf warm (**`46.6x`**).

### Phase 4 — Full Boogie 3.5.5 Parity & Upstream Verification Suite (Done)

- Complete heap/frame axioms, dynamic dispatch `dtype` bridges, parallel assignment pre-evaluation with alias checks, multi-dimensional array indexing, `StmtExpr` WF checking, Dafny 4 `reveal` parity, and default `decreases` synthesis.
- Full Boogie 3.5.5 CLI/VC features: counterexample model reconstruction (`--extract-counterexample`), `--isolate-assertions`, `{:split_here}`, `{:focus}`, `--filter-symbol`, `--filter-position`, `--log-format csv|trx`, `--bprint`, `--solver-log`, and `--boogie` passthrough.
- Verified baseline:
  - `onto-new/.lemmascript` full corpus (`--no-cache`): `264/264` (`100%`) verified.
  - Mutation soundness check: `12` rejected with exit `4`, `0` false accepts.
  - Upstream Dafny `4.11.0` `LitTest` resolve parity: `1,560/1,575` (`99.0%`).
  - Upstream Dafny `4.11.0` `LitTest` verify parity (`compat-harness --verify-lit`): **`591/731` (`80.8%`)** (`dafny0 138/156`, `dafny4 124/148`, `git-issues 264/315`, `triggers 27/28`, `traits 7/9`, `hofs 9/13`).

### Phase 5 — Auxiliary CLI, Fuzzing & Release Hardening (Done)

- Implemented `format` (parse-validated, comment- and verbatim-string-preserving, idempotent, `--check`/`--print`/`--stdin`), `audit` (`text`/`markdown`/`html`, `--report-file`), `measure-complexity` (multi-seed Z3 sweeps, `--iterations`, `--random-seed`, `--max-resource-count`), legacy `/flag:val` parity, and `--no-verify` / `/dafnyVerify:0`.
- Added standalone `fuzz/` (`cargo-fuzz` targets `fuzz_lexer`, `fuzz_parser`, `fuzz_resolve`, `fuzz_boogie_smt2` excluded from the zero-dependency root workspace), 500-case deterministic in-crate zero-panic fuzz smoke test (`fuzz_smoke_pipeline_500_cases`), and `Justfile` `fuzz-smoke`/`coverage` recipes.
- Verified baseline:
  - `cargo test --workspace`: `102/102` passed (`0` failures); `cargo deny`: `bans ok, licenses ok, sources ok`.
  - `cargo llvm-cov --workspace --summary-only`: `72.81%` workspace line coverage (`90%–100%` on core VC crates).
  - `onto-new/.lemmascript` corpus (`--no-cache`): `264/264` (`100%`) verified; mutation check: `12/12` rejected.
  - 10-file verify benchmark (`<= 500` LOC): `86.199s` Dafny vs `2.671s` bayleaf cold (**`32.3x`**) and `0.345s` bayleaf warm (**`250.1x`**).

### Phase 6 — Code Generation (`translate`, `build`, `run`, `test`) (Done)

- Created zero-dependency `bayleaf-codegen` crate with target-neutral DAST lowering (ghost erasure, `{:test}` selection, `by method` body lowering) and code generators for all 6 Dafny `--target` languages (`rs`, `js`, `py`, `go`, `cs`, `java`).
- Wired `translate`, `build`, `run`, and `test` in `bayleaf-driver` with verification gating (bypassable via `--no-verify` / `/dafnyVerify:0`) and `--comp-lit` support in `compat-harness`.
- Verified baseline:
  - End-to-end execution parity across `rs`, `js`, `py`, and `java` (including functions, `by method`, loops, datatypes/match, collections, classes, arrays, `expect`, `build`, and `{:test}` runner), plus `translate` output for all 6 targets.
  - Upstream Dafny `4.11.0` `LitTest/comp/` (`--comp-lit`): `rs` `3/45`, `js` `5/45` (`Hello.dfy` and built-in suites passing on both).
  - `onto-new/.lemmascript` corpus (`264/264`) and mutation checks (`12/12`) remain at `100%`.

### Phase 7 — Language Server (`server`) & Experimental Commands (Done)

- Created zero-dependency `bayleaf-lsp` crate with pure-Rust JSON parser/serializer, `Content-Length` stdio framing, incremental verification, `textDocument/publishDiagnostics`, `dafny/verification/symbolStatus` gutter updates, `documentSymbol`, `hover`, and `definition`.
- Implemented all experimental commands in `bayleaf-driver`: `doc` (Markdown/HTML API docs from `///` comments), `generate-tests` (counterexample + boundary `{:test}` synthesis), `find-dead-code` (static unreachable-statement scan + SMT precondition vacuity probe), and `merge-coverage-reports` (deterministic CSV union merging).
- Verified baseline:
  - `cargo test --workspace`: `112/112` passed (`0` failures across all `12` crates); `clippy -D warnings` clean; `cargo deny` clean.
  - `onto-new/.lemmascript` corpus (`264/264`) and mutation checks (`12/12`) remain at `100%`.

### Phase 8 — LemmaScript Integration, Fork Validation on `onto-new` & Upstream PR Draft (Done)

1. **LemmaScript fork (`yocontra/LemmaScript`, branch `feat/bayleaf-backend`, commit `58834f0`):** Added selectable `--backend=bayleaf` and `LSC_BAYLEAF_BINARY` executable override in `tools/src/lsc.ts`, `tools/src/dafny-commands.ts`, and `README.md` (keeping `dafny` as the unchanged default and leaving `lean` untouched). Built cleanly (`npm run build`, `npm run typecheck`) and passed `147/147` tests across `dafny-commands.test.ts`, `cli-commands.test.ts`, `batch-options.test.ts`, `run-log.test.ts`, and `multi-file-cli.test.ts`.
2. **Corpus & parity validation on `onto-new`:**
   - All `256/256` existing `.dfy` files in `onto-new/.lemmascript` passed under `bayleaf verify` (`0` failed, `81.82s`).
   - Side-by-side benchmark on `onto-new/.lemmascript/scripts/lib/*.dfy` (`18` files): `bayleaf` `18/18` in `0.72s` vs Dafny `4.11.0` `18/18` in `28.35s` (**`39.6x` faster**).
   - `compat-harness --seeds 10`: `100/100` (`10` seeds x `10` files, `0` failed); `--mutation`: `12/12` rejected with exit `4` (`0` false accepts).
   - Note: `onto-new` pins `lemmascript@0.6.20` with a local patch, and `.claude/skills/onto/scripts/lib/inventory-code.ts` on `0.6.22` fails under both Dafny `4.11.0` and `bayleaf`.
3. **End-to-end LemmaScript CLI & examples:**
   - Self-verification of LemmaScript's own `LemmaScript-files.txt` (`3/3` modules, with `LSC_RUN_LOG=true` recording `stage: "ok"` and full member lists in `.lemmascript/runs.jsonl`): `lsc check --backend=bayleaf` finished in `18.41s` vs `lsc check --backend=dafny` in `76.18s` (**`4.14x` end-to-end speedup** including `ts-morph` extraction/emission).
   - `lsc regen --backend=bayleaf` smoke test passed (exit `0`).
   - LemmaScript `examples/*.dfy` (`--verification-time-limit 15`): `97/108` passed, `10` failed, `1` timed out (`countBadPairs.dfy`, which also timed out under Dafny `4.11.0`).
4. **Upstream PR ready for operator review:** Prepared a humanized PR draft targeting `midspiral/LemmaScript` (`yocontra:feat/bayleaf-backend` -> `midspiral:main`); held for operator approval before posting publicly.
