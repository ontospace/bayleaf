# Changelog

## [0.1.0] - 2026-12-18

- Pure-Rust (`#![forbid(unsafe_code)]`, zero third-party workspace dependencies) drop-in replacement for Dafny `4.11.0`, published as 11 crates on crates.io (`bayleaf-core` through `bayleaf-cli`) and as prebuilt `aarch64-apple-darwin` and `x86_64-unknown-linux-gnu` release binaries.
- Full CLI, UTF-16 diagnostic spans, exit codes (`0..5`), config-aware lexer/parser, name/type resolution, Boogie `3.5.5` lowering and WP VCGen, warm Z3 worker pool, and SHA-256 `unsat` cache.
- Code generation for `rs`, `js`, `py`, `go`, `cs`, and `java` (`45/45` Rust and `45/45` JavaScript upstream LitTest `comp` parity), plus `bayleaf-lsp`, `format`, `audit`, `measure-complexity`, and experimental commands (`doc`, `generate-tests`, `find-dead-code`, `merge-coverage-reports`).
- Parity results: `1769/1769` (`100.0%`) upstream LitTest parse/resolve, `718/721` (`99.6%`, `0` SMT-LIB errors) upstream LitTest verify, `12/12` mutation checks, `5/5` CLI smoke checks, and `265/265` verdict parity on `onto-new/.lemmascript`.
- Benchmarks vs Dafny `4.11.0` (Apple M2 Max, `Darwin arm64`, `rustc 1.100.0`, Z3 `5.5.0`, `--release`): `31.3x` CLI cold start, `103.1x` resolve, `18.5x` cold verify, and `55.5x` warm verify.
- Upstream Dafny sync tooling (`scripts/sync_upstream_dafny.sh`, `Justfile` recipes, `.github/workflows/upstream-watch.yml`, and `docs/upstream-sync.md`).
- Selectable `--backend=bayleaf` support submitted to LemmaScript (`midspiral/LemmaScript#542`).
