# bayleaf

A pure-Rust, drop-in replacement for Dafny `4.11.0`. It ships as a single native binary with `#![forbid(unsafe_code)]`, a statically bundled Z3 solver, and the Dafny `4.11.0` standard library built in. No separate Z3 or Dafny installation is required.

[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

## What works

- Drop-in CLI (`argv[0]` dispatch when symlinked as `dafny`), modern and legacy `/flag:val` options, exit codes `0..5`, and UTF-16 diagnostic spans.
- Verification (`verify`), resolution (`resolve`), formatting (`format`), auditing (`audit`), complexity sweeps (`measure-complexity`), language server (`server`), and experimental commands (`doc`, `generate-tests`, `find-dead-code`, `merge-coverage-reports`).
- Bundled Dafny `4.11.0` standard library `.doo` archives.
- Code generation commands (`translate`, `build`, `run`, `test`) targeting `rs`, `js`, `py`, `go`, `cs`, and `java`.
- Upstream Dafny `4.11.0` LitTest suite results:
  - Parse/resolve: `1769/1769` (`100.0%`, `355` negative cases matched, `110` non-standalone/CLI tests skipped)
  - Compile: `45/45` Rust (`rs`) and `45/45` JavaScript (`js`) (`17` extern/multi-file/error tests skipped)
  - Verify: `718/721` (`99.6%`, `0` SMT-LIB errors)

## Known limits

- Python, Go, C#, and Java backends have not yet been verified against the full upstream `comp` suite.
- Multi-file and `extern` compilation tests are skipped by the compatibility harness.
- Secondary diagnostic phrasing and post-error recovery noise can differ from Dafny `4.11.0`. Primary spans, exit codes, and machine-parsed log formats match.

## Install

No external Z3 or Dafny installation is required. Both Z3 and the Dafny `4.11.0` standard library are bundled inside `bayleaf`.

### Prebuilt binary (recommended)

Download a prebuilt archive from [GitHub Releases](https://github.com/ontospace/bayleaf/releases) and put `bayleaf` on your `PATH`:

```bash
# macOS (Apple Silicon)
curl -fsSL https://github.com/ontospace/bayleaf/releases/latest/download/bayleaf-aarch64-apple-darwin.tar.gz \
  | tar -xz -C ~/.local/bin

# Linux (x86_64)
curl -fsSL https://github.com/ontospace/bayleaf/releases/latest/download/bayleaf-x86_64-unknown-linux-gnu.tar.gz \
  | tar -xz -C ~/.local/bin
```

### From crates.io

Building from source requires `cmake` and a C++ compiler to compile the bundled Z3 library statically:

```bash
cargo install bayleaf-cli
```

To use a custom Z3 binary instead of the bundled solver, pass `--solver-path <path>` or set `BAYLEAF_Z3_PATH`.

## Usage

```bash
bayleaf --version
bayleaf resolve path/to/file.dfy
bayleaf verify path/to/file.dfy
bayleaf run -t rs path/to/file.dfy
```

To use `bayleaf` as a drop-in `dafny` replacement, symlink `dafny -> bayleaf` on your `PATH`.

## Benchmarks

Measured sequentially against Dafny `4.11.0` (.NET) with `--release` builds on Apple M2 Max (`Darwin arm64`), `rustc 1.100.0`, and Z3 `5.5.0`:

| Workload | Dafny `4.11.0` | `bayleaf` | Speedup |
|---|---:|---:|---:|
| CLI cold start (`--version`, 10-run avg) | `109.94 ms` | `3.52 ms` | **`31.3x`** |
| Resolve (10 `.dfy` files) | `4.173 s` | `0.040 s` | **`103.1x`** |
| Verify cold (`--no-cache`, 10 files <= 500 lines) | `10.563 s` | `0.572 s` | **`18.5x`** |
| Verify warm (SHA-256 VC cache, same 10 files) | `10.563 s` | `0.191 s` | **`55.5x`** |

Reproduce against the upstream Dafny test suite or your own directory of `.dfy` files:

```bash
just setup-dafny-tests
cargo build --release --workspace
./target/release/compat-harness --bench --corpus path/to/dfy-dir
./target/release/compat-harness --bench-verify --corpus path/to/dfy-dir
```

## How it works

`bayleaf` mirrors Dafny's pipeline across zero-dependency crates, replacing .NET startup and per-VC solver spawning with a warm Z3 pipe pool, longest-VC-first scheduling, and a sound SHA-256 `unsat` cache.

```mermaid
flowchart LR
    DFY[".dfy / dfyconfig.toml"] --> CORE["bayleaf-core<br/>CLI, UTF-16 spans, diagnostics"]
    CORE --> SYN["bayleaf-syntax<br/>Lexer, parser & dfyconfig.toml"]
    SYN --> RES["bayleaf-resolve<br/>Modules, types, characteristics"]
    RES --> REW["bayleaf-rewrite<br/>Induction, triggers, match"]
    REW --> BOG["bayleaf-boogie<br/>Boogie 3.5.5 lowering"]
    BOG --> VC["bayleaf-vc<br/>DSA, WP VCGen, pruning, erasure"]
    VC --> SMT["bayleaf-smt<br/>Warm Z3 pool & SHA-256 cache"]
    RES --> CG["bayleaf-codegen<br/>rs/js/py/go/cs/java"]
    CORE --> LSP["bayleaf-lsp<br/>stdio LSP server"]
```

## Upstream Dafny sync

`bayleaf` pins its target Dafny release in [.dafny-version](.dafny-version) (`v4.11.0`) and includes scripts to check, diff, and pull upstream test suites, `DafnyPrelude.bpl`, and `.doo` archives. See [docs/upstream-sync.md](docs/upstream-sync.md).

## License

MIT. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
