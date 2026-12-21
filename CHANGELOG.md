# Changelog

## [0.3.0] - 2026-12-21

- Cold verification is `2.17x` faster than `v0.2.0` (`28.9x` faster than Dafny `4.11.0`, `0.478 s` vs `13.796 s`; `74.6x` warm at `0.185 s`; `35.6x` resolve at `0.158 s`; `16.0x` CLI cold start at `7.3 ms`).
- Added gated datatype/container rank axioms, interned ground sequence displays (`$SeqLit#N`), model-free disjunctive VC batching with selector guards, fast-capped incremental/non-incremental solver scheduling, and CLI exit skipping AST/Boogie drop teardown.
- Fixed datatype constructor/destructor name collisions, exact self-result calls in function `ensures` falsely marking functions recursive, opaque `reveal_` constants pulling uncalled axioms into `CheckWellformed`, stale char-index cast types, and `arith.solver=6` fallback for incomplete real arithmetic.
- Verified `100.0%` parity against upstream Dafny `4.11.0` LitTests (`1769/1769` parse/resolve, `721/721` verify with `0` errors, `45/45` compile/execute on all 6 targets `rs`/`js`/`py`/`go`/`cs`/`java`, `12/12` mutation checks with `0` false accepts, `5/5` CLI smoke checks), plus `575/575` real-world LemmaScript proofs with zero external Z3 or .NET dependencies.
- Added LemmaScript `PATH` override documentation (global symlink, per-command shim, and GitHub Actions workflow) to `README.md`.

## [0.1.0] - 2026-12-18

- Pure-Rust (`#![forbid(unsafe_code)]`, zero third-party workspace dependencies) drop-in replacement for Dafny `4.11.0`, published as 11 crates on crates.io (`bayleaf-core` through `bayleaf-cli`) and as prebuilt `aarch64-apple-darwin` and `x86_64-unknown-linux-gnu` release binaries.
- Full CLI, UTF-16 diagnostic spans, exit codes `0..5`, config-aware lexer/parser, name/type resolution, Boogie `3.5.5` lowering and WP VCGen, warm Z3 worker pool, and SHA-256 `unsat` cache.
- Code generation for `rs`, `js`, `py`, `go`, `cs`, and `java` (`45/45` Rust and `45/45` JavaScript upstream LitTest `comp` parity), plus `bayleaf-lsp`, `format`, `audit`, `measure-complexity`, and experimental commands (`doc`, `generate-tests`, `find-dead-code`, `merge-coverage-reports`).
- Parity results: `1769/1769` (`100.0%`) upstream LitTest parse/resolve, `718/721` (`99.6%`, `0` SMT-LIB errors) upstream LitTest verify, `12/12` mutation checks, and `5/5` CLI smoke checks.
- Benchmarks vs Dafny `4.11.0` (Apple M2 Max, `Darwin arm64`, `rustc 1.100.0`, Z3 `5.5.0`, `--release`): `31.3x` CLI cold start, `103.1x` resolve, `18.5x` cold verify, and `55.5x` warm verify.
- Upstream Dafny sync tooling (`scripts/sync_upstream_dafny.sh`, `Justfile` recipes, `.github/workflows/upstream-watch.yml`, and `docs/upstream-sync.md`).
