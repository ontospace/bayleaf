# bayleaf

A pure-Rust, drop-in replacement for upstream Dafny nightly (currently pinned to `nightly-2026-12-28-60a6cc8` in [.dafny-version](.dafny-version)) with `#![forbid(unsafe_code)]`. Across the 950-job external Dafny proof corpus (`DafnyBench`, `HumanEval-Dafny`, `e-voting`, `DafnyMPI`), cold `bayleaf` achieves a **`12.71x` geometric mean speedup** (`21.57x` median across the `831` matched jobs, **`0` timeouts**, **`0` crashes**; see [Benchmarks](#benchmarks)). It runs in **Cloudflare Workers and any environment** via WebAssembly (`@ontoapp/bayleaf`), with single-binary native builds (statically bundled Z3 and the pinned Dafny nightly standard library) when supported.

[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Playground](https://img.shields.io/badge/playground-try%20in%20browser-10b981.svg)](https://ontospace.github.io/bayleaf/)

## Playground

Try Dafny nightly directly in your browser (100% client-side WebAssembly, no server required): **[https://ontospace.github.io/bayleaf/](https://ontospace.github.io/bayleaf/)**

- Live parse/resolve diagnostics, hover signatures, go-to-definition, outline, and formatter
- Pure-Rust fast-path proofs (`bayleaf-prover` with per-assertion slicing, assertion narrowing, exact Dual Simplex, `IteTrue`/`IteFalse`, and ground BitVec evaluation) + lazy-loaded Z3 WASM with counterexamples
- Multi-file `include` tabs and bundled Dafny nightly standard library (`Std.*`)
- Boogie `3.5.8` IR, SMT-LIB2 delta, and `--log-format json` inspection
- Lazy-loaded 6-target translation (`rs`, `js`, `py`, `go`, `cs`, `java`) and sandboxed JS execution (`Main()` and `{:test}`)
- Compressed URL-hash permalinks (`#v1=...`)

Run locally (needs Node.js 22; `wasm-opt` from binaryen is optional and makes the modules smaller):

```bash
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --version 0.2.130 --locked
(cd playground && npm ci)
just playground-wasm
just playground-dev
```

## Install

### npm / WebAssembly (recommended — works anywhere)

`@ontoapp/bayleaf` ships `bayleaf` compiled to WebAssembly with zero filesystem, OS thread, or subprocess dependencies. It runs on **Cloudflare Workers (`workerd`), browsers, Bun, Node, and any JS/WASM environment**, and pairs naturally with native binaries when supported.

```bash
npm install -D @ontoapp/bayleaf
# or
bun add -D @ontoapp/bayleaf
```

This also installs the `bayleaf` and `dafny` CLI commands in `node_modules/.bin/`, automatically loading a cached SHA-256-verified native binary when available and falling back to the bundled WebAssembly solver otherwise (`BAYLEAF_MODE=wasm` forces WASM; `BAYLEAF_NO_DOWNLOAD=1` skips automatic download).

```ts
import { resolveDafny, compileToVcs, compileToVcsBatched, verifyDafnyWasm } from "@ontoapp/bayleaf"

const source = `
method Inc(x: int) returns (y: int)
  requires x >= 0
  ensures y > x
{
  y := x + 1;
}
`

// 1. Parse and resolve in-memory (zero solver needed)
const resolved = resolveDafny(source, "model.dfy")

// 2. Compile to SMT-LIB2 verification conditions (or disjunctive batches with per-VC fallbacks)
const compiled = compileToVcs(source, "model.dfy", 30)
const batched = compileToVcsBatched(source, "model.dfy", 30)

// 3. Verify end-to-end with any SMT solver backend (e.g. Z3 WASM or native Z3)
const result = await verifyDafnyWasm(source, "model.dfy", mySmtSolver, {
  timeoutSecs: 30,
  extractCounterexample: true,
})
```

### Prebuilt native binary

When native binaries are supported (CLI usage, CI, local development), download a prebuilt archive from [GitHub Releases](https://github.com/ontospace/bayleaf/releases) and place `bayleaf` on your `PATH`. No external Z3 or Dafny installation is required — both Z3 and the pinned Dafny nightly standard library are statically bundled inside `bayleaf`.

```bash
# macOS (Apple Silicon)
curl -fsSL https://github.com/ontospace/bayleaf/releases/latest/download/bayleaf-aarch64-apple-darwin.tar.gz \
  | tar -xz -C ~/.local/bin

# macOS (Intel)
curl -fsSL https://github.com/ontospace/bayleaf/releases/latest/download/bayleaf-x86_64-apple-darwin.tar.gz \
  | tar -xz -C ~/.local/bin

# Linux (x86_64)
curl -fsSL https://github.com/ontospace/bayleaf/releases/latest/download/bayleaf-x86_64-unknown-linux-gnu.tar.gz \
  | tar -xz -C ~/.local/bin

# Linux (ARM64)
curl -fsSL https://github.com/ontospace/bayleaf/releases/latest/download/bayleaf-aarch64-unknown-linux-gnu.tar.gz \
  | tar -xz -C ~/.local/bin
```

### From crates.io

Building from source requires `cmake` and a C++ compiler to compile the statically linked Z3 library:

```bash
cargo install bayleaf-cli
```

To override the bundled solver with a custom Z3 executable, pass `--solver-path <path>` or set `BAYLEAF_Z3_PATH`.

## Usage

```bash
bayleaf --version
bayleaf resolve path/to/file.dfy
bayleaf verify path/to/file.dfy
bayleaf run -t rs --enforce-determinism path/to/file.dfy
```

To use `bayleaf` as a transparent drop-in `dafny` replacement, symlink `dafny -> bayleaf` on your `PATH`.

## Using with LemmaScript

[LemmaScript](https://github.com/lemmascript/lemmascript) invokes `dafny` from `PATH` when running `--backend=dafny`. Because `bayleaf` ships Z3 and the pinned Dafny nightly standard library inside a single native binary, no LemmaScript fork, .NET runtime, or separate Z3 install is required.

### Global override

Symlink `bayleaf` as `dafny` in a directory on your `PATH` (before any existing `dafny` binary):

```bash
ln -sf "$(command -v bayleaf)" ~/.local/bin/dafny
dafny --version
lsc check --backend=dafny path/to/file.ts
```

### Per-command `PATH` shim

If you want to keep an existing `dafny` installation untouched, place the symlink in a private shim directory and prepend it to `PATH` for LemmaScript commands:

```bash
mkdir -p .cache/bayleaf-bin
ln -sf "$(command -v bayleaf)" .cache/bayleaf-bin/dafny
PATH="$PWD/.cache/bayleaf-bin:$PATH" lsc check --backend=dafny path/to/file.ts
```

### GitHub Actions

```yaml
- name: Install bayleaf as dafny
  run: |
    mkdir -p "$HOME/.local/bin"
    curl -fsSL https://github.com/ontospace/bayleaf/releases/latest/download/bayleaf-x86_64-unknown-linux-gnu.tar.gz \
      | tar -xz -C "$HOME/.local/bin"
    ln -sf "$HOME/.local/bin/bayleaf" "$HOME/.local/bin/dafny"
    echo "$HOME/.local/bin" >> "$GITHUB_PATH"
- run: lsc check --backend=dafny path/to/file.ts
```

## Capabilities & Upstream Dafny Nightly Parity

- `bayleaf` aims to keep 1:1 parity with the pinned upstream Dafny nightly (exit codes, diagnostics, verification verdicts, and compiled output). However, upstream Dafny is prone to crashing on some inputs (unhandled `.NET` exceptions, `SIGABRT`, or Boogie internal errors); in those cases, `bayleaf` will not crash — it finishes cleanly or reports a normal diagnostic, and records the upstream crash in [KNOWN_BUGS.md](KNOWN_BUGS.md).
- Defects of pinned upstream Dafny nightly, and how `bayleaf` behaves for each, are in [KNOWN_BUGS.md](KNOWN_BUGS.md).
- Drop-in CLI (`argv[0]` dispatch when symlinked as `dafny`), modern and legacy `/flag:val` options, exit codes `0..5`, UTF-16 diagnostic spans, and exact upstream Dafny nightly diagnostics and related locations.
- Full command surface: `verify`, `resolve`, `translate`, `build`, `run`, `test`, `format`, `audit`, `measure-complexity`, `server` (LSP), `doc`, `generate-tests`, `find-dead-code`, and `merge-coverage-reports`.
- Known difference: `find-dead-code` can report a block in a loop body as reachable where Dafny reports it as potentially unreachable, because Dafny changes its Boogie program between two probes. The order of the lines can also be different.
- Single-threaded, zero-filesystem WebAssembly build (`@ontoapp/bayleaf` / `bayleaf-wasm`) for Cloudflare Workers (`workerd`), browsers, Bun, and Node, with native binaries when supported.
- Bundled upstream Dafny nightly standard library `.doo` archives and statically linked in-process Z3 solver on native targets.
- Code generation across all six Dafny targets: Rust (`rs`), JavaScript (`js`), Python (`py`), Go (`go`), C# (`cs`), and Java (`java`).
- Verified against the pinned upstream Dafny nightly (`nightly-2026-12-28-60a6cc8`) LitTest suite:
  - Parse and resolve: `1870/1870` (`100.0%`, `368` negative parse/resolve cases matched, `126` non-standalone/CLI tests skipped)
  - Verify: `869/869` (`100.0%`, `0` timeouts, `0` SMT-LIB errors, `700` non-verify/error tests skipped)
  - Compile and execute: `44/44` on `rs` and `45/45` on `js` (`100.0%`). A test that Dafny refuses for a target passes if `bayleaf` refuses it with the same exit code; for features that Dafny does not support, the first error must also be the same.
  - Mutation soundness: `12/12` broken proofs rejected with exit code `4`, `0` false accepts
- Release builds use fat LTO (`lto = "fat"`, `codegen-units = 1`) and Profile-Guided Optimization (`just build-pgo`), plus an `Unsat`-only shared-preamble Z3 fast path and bounded pure-Rust prover slicing (explicit `{:rlimit}` VCs always go to Z3).

## Benchmarks

### External 950-job Dafny proof corpus (cold vs pinned upstream nightly)

Measured with `./target/release/compat-harness --diff-corpus --cold` (`workers=6`, default `--verification-time-limit:30`, release build with statically bundled Z3 `5.4.1`) against pinned upstream Dafny nightly `nightly-2026-12-28-60a6cc8` (`4.11.1+60a6cc8`) on Apple M2 Max (12 cores, 64 GiB RAM, macOS 27.0.1). Note: concurrent local TypeScript verification work was running on the same machine, so this is not an isolated/uncontended run.

- **All `949` timed jobs** (`950` total, `1` upstream Dafny crash, **`0` timeouts**, **`0` `bayleaf` crashes**, **`0` missing**): **`12.71x` geometric mean speedup** (`847/949` / `89.3%` are `>= 2x` faster; `56` in `1.0x..2.0x`; `46` `< 1.0x`).
- **`831` exact-match jobs**: `823.69 s` (`bayleaf`) vs `2,137.40 s` (Dafny) — **`2.59x` aggregate total-time speedup**, **`15.41x` geometric mean**, **`21.57x` median**, **`48.69x` p90**.

Per-suite breakdown across the `848` non-`known_diff` timed jobs:

| Suite | Timed jobs | Upstream Dafny total | `bayleaf` total | Aggregate | Geometric mean | Median |
|---|---:|---:|---:|---:|---:|---:|
| `DafnyBench` | `714` | `2,024.15 s` | `969.60 s` | `2.09x` | **`15.96x`** | `22.73x` |
| `HumanEval-Dafny` | `109` | `272.01 s` | `165.45 s` | `1.64x` | **`9.13x`** | `14.19x` |
| `e-voting` | `20` | `245.10 s` | `343.40 s` | `0.71x` | **`3.40x`** | `5.11x` |
| `DafnyMPI` | `5` | `58.37 s` | `1.32 s` | `44.31x` | **`44.98x`** | `40.24x` |
| **Non-`known_diff` total** | **`848`** | **`2,599.63 s`** | **`1,479.77 s`** | **`1.76x`** | **`14.41x`** | **`20.91x`** |
| **All timed jobs (incl. `101` `known_diff`)** | **`949`** | — | — | — | **`12.71x`** | — |

Reproduce:

```bash
just setup-dafny && just setup-dafny-corpus && cargo build --release --bin bayleaf --bin compat-harness
./target/release/compat-harness --diff-corpus --cold
```

Measured sequentially with `--release` builds on Apple Silicon (`Darwin arm64`), `rustc 1.100.1`, and statically bundled Z3 `5.4.1`:

### `bayleaf v0.7.0` (PGO + fat LTO) vs `v0.6.1`

| Workload | `v0.6.1` | `v0.7.0` | Speedup |
|---|---:|---:|---:|
| CLI cold start (`--version`, 20-run avg) | `21.2 ms` | `10.8 ms` | **`1.97x`** |
| Upstream LitTest parse/resolve (`1,767` files, fat LTO) | `109.42 s` | `33.18 s` | **`3.30x`** |
| Upstream LitTest verify (`807` files, fat LTO) | `599.67 s` (2 timeouts) | `247.23 s` (0 timeouts) | **`2.43x`** |
| Standard libraries (`--standard-libraries`, 3 files) | `12.31 s` | `5.78 s`–`7.97 s` | **`1.54x–2.13x`** |
| `dafny1` cold passing (7 files) | `27.14 s` | `19.64 s` | **`1.38x`** |
| Hard/failing parity suite (9 files cold) | `71.11 s` | `48.59 s` | **`1.46x`** |
| `dafny1/BinaryTree.dfy` | `5.43 s` | `1.50 s` | **`3.63x`** |
| `dafny1/ListReverse.dfy` | `123.5 ms` | `33.4 ms`–`39.7 ms` | **`3.11x–3.70x`** |
| `dafny1/FindZero.dfy` | `210.7 ms` | `73.8 ms` | **`2.86x`** |
| `dafny1/SchorrWaite.dfy` VC prep / prover | `840.4 / 1,455.3 ms` | `75.2 / 228.8 ms` | **`11.18x / 6.36x`** |
| `dafny1/PriorityQueue.dfy` | `15.21 s` (`rc=4`) | `8.08 s` (`rc=0`) | **`1.88x` (now passes)** |
| `ghost/Aliasing.dfy` (pure-Rust prover, 2/2) | `43.5 ms` | `11.0 ms` (`2.6 ms` in-proc) | **`3.95x`** |
| `bayleaf-wasm` unit tests (`.wasm`: `2.68 MB` gzipped) | `33.60 s` | `4.88 s` | **`6.89x`** |

### `bayleaf v0.7.0` (PGO + fat LTO) vs upstream Dafny (`compat-harness --bench-parity`)

| File | Upstream Dafny | `bayleaf v0.7.0` | Speedup | Exit |
|---|---:|---:|---:|---:|
| `ghost/Aliasing.dfy` | `3,126 ms` | `14 ms` | **`230.98x`** | `0=0` |
| `dafny0/DTypes.dfy` | `8,629 ms` | `224 ms` | **`38.52x`** | `4=4` |
| `dafny3/Inc.dfy` | `7,492 ms` | `290 ms` | **`25.80x`** | `4=4` |
| `VSI-Benchmarks/b3.dfy` | `5,303 ms` | `2,966 ms` | **`1.79x`** | `0=0` |
| `wishlist/git-issue-6158.dfy` | `5,793 ms` | `3,476 ms` | `1.67x` | `4!0` |
| `vstte2012/Combinators.dfy` | `13,487 ms` | `10,501 ms` | **`1.28x`** | `0=0` |
| `dafny1/PriorityQueue.dfy` | `9,495 ms` | `12,229 ms` | `0.78x` | `0=0` |
| `git-issues/git-issue-867.dfy` | `6,845 ms` | `9,267 ms` | `0.74x` | `4=4` |
| `dafny0/LegacyConversions.dfy` | `5,293 ms` | `15,250 ms` | `0.35x` | `4=4` |
| `dafny0/MultiSets.dfy` | `4,126 ms` | `15,822 ms` | `0.26x` | `4=4` |
| **Geometric mean (10 files)** | — | — | **`2.92x`** | — |

On the earlier small-file Dafny `4.11.0` comparison (`<= 500` lines, Apple M2 Max), `bayleaf` was `16.0x` faster on CLI cold start (`7.3 ms` vs `116.9 ms`), `35.6x` faster on resolve (`0.158 s` vs `5.631 s`), `28.9x` faster on cold verify (`0.478 s` vs `13.796 s`), and `74.6x` faster with a warm SHA-256 VC cache (`0.185 s` vs `13.796 s`).

Reproduce against the upstream Dafny test suite or your own directory of `.dfy` files:

```bash
just setup-dafny-tests
just build-pgo
cargo build --release --bin compat-harness
./target/release/compat-harness --bench --corpus path/to/dfy-dir
./target/release/compat-harness --bench-verify --corpus path/to/dfy-dir
./target/release/compat-harness --bench-parity
```

## Architecture

`bayleaf` mirrors Dafny's compiler pipeline in pure Rust (`#![forbid(unsafe_code)]`), replacing .NET startup and per-VC solver subprocesses with PGO + fat-LTO binaries, an independently proof-checked pure-Rust prover (`bayleaf-prover`, shared with `bayleaf-wasm`), an in-process Z3 worker pool with an `Unsat`-only shared-preamble fast path, longest-VC-first scheduling, and a sound SHA-256 cache of proof results.

```mermaid
flowchart LR
    DFY[".dfy / dfyconfig.toml"] --> CORE["bayleaf-core<br/>CLI, UTF-16 spans, diagnostics"]
    CORE --> SYN["bayleaf-syntax<br/>Lexer, parser & dfyconfig.toml"]
    SYN --> RES["bayleaf-resolve<br/>Modules, types, characteristics"]
    RES --> REW["bayleaf-rewrite<br/>Induction, triggers, match"]
    REW --> BOG["bayleaf-boogie<br/>Boogie 3.5.8 lowering"]
    BOG --> VC["bayleaf-vc<br/>DSA, WP VCGen, pruning, erasure"]
    VC --> PRV["bayleaf-prover<br/>Pure-Rust proof-checked fast path"]
    PRV --> SMT["bayleaf-smt<br/>In-process Z3 pool & SHA-256 cache"]
    PRV --> WASM["bayleaf-wasm (@ontoapp/bayleaf)<br/>CF Workers, browser, Bun, Node"]
    RES --> CG["bayleaf-codegen<br/>rs/js/py/go/cs/java"]
    CORE --> LSP["bayleaf-lsp<br/>stdio LSP server"]
```

## Upstream Dafny Sync

`bayleaf` pins its target upstream Dafny nightly release in [.dafny-version](.dafny-version) (`nightly-2026-12-28-60a6cc8`) and includes scripts to check, diff, and pull upstream test suites, `DafnyPrelude.bpl`, and `.doo` archives. See [docs/upstream-sync.md](docs/upstream-sync.md).

## License

MIT. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
