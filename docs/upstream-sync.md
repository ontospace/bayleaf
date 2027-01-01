# Keeping Parity with Upstream Dafny

`bayleaf` tracks and pins the latest upstream `dafny-lang/dafny` **nightly** build identifier in [.dafny-version](../.dafny-version) (format `nightly-YYYY-MM-DD-<shortsha>`, currently `nightly-2026-12-28-60a6cc8` / `4.11.1+60a6cc8` with Boogie `3.5.8`) rather than pinning to `4.11.0`. Scripts automate installing the matching oracle binary, checking out upstream `LitTest` suites, and pulling `DafnyPrelude.bpl` and precompiled standard library `.doo` archives so syncing new nightlies stays repeatable.

## Quick Workflow

```bash
# 1. Check whether dafny-lang/dafny has published a newer nightly
just upstream-check

# 2. Generate a crate-mapped report of upstream changes, DafnyPrelude.bpl diff, and new LitTests
just upstream-diff

# 3. Pull upstream assets (.dafny-tests, DafnyPrelude.bpl, stdlib .doo archives)
just sync-dafny latest

# 4. Install the pinned upstream Dafny nightly binary into .dafny-bin/dafny/dafny and run parity suites
just setup-dafny
PATH="$PWD/.dafny-bin/dafny:$PATH" just parity
```

To inspect or pull a specific nightly build identifier, tag, or commit instead of the latest nightly:

```bash
just upstream-diff nightly-2026-12-28-60a6cc8 --out /tmp/dafny-diff.md
just sync-dafny nightly-2026-12-28-60a6cc8
just setup-dafny
PATH="$PWD/.dafny-bin/dafny:$PATH" just parity
```

`--apply` downloads and checks every file before it changes the first one. If a download or a check fails, the checkout stays as it was and `.dafny-version` keeps its value.

When `--apply` syncs a nightly identifier, it fetches `DafnyPrelude.bpl` directly at the nightly's commit SHA, extracts `DafnyStandardLibraries*.doo` from the `nightly` GitHub release zip, reads `dafny_version` from `manifest.toml` inside `DafnyStandardLibraries.doo` (or `<VersionPrefix>` from `Source/Directory.Build.props` when `--skip-doo` is passed), and sets:

- `DAFNY_COMPAT_VERSION` in `crates/bayleaf-driver/src/lib.rs` to `<prefix>+<shortsha>` (e.g. `4.11.1+60a6cc8`)
- `BUNDLED_DAFNY_VERSION` in `crates/bayleaf-syntax/src/doo.rs` to `<prefix>.0` (e.g. `4.11.1.0`)
- `README.md`, `AGENTS.md`, and `docs/upstream-sync.md` nightly IDs and `<prefix>+<shortsha>` references (verified via `scripts/sync_upstream_dafny.sh --check-docs`)
- `.dafny-version` to `nightly-YYYY-MM-DD-<shortsha>`

## Upstream-to-bayleaf Crate Map

| Upstream `dafny-lang/dafny` Path | Target `bayleaf` Crate / Asset | What Gets Reviewed / Updated |
|---|---|---|
| `Source/DafnyCore/Dafny.atg`, `Scanner`, `Parser`, `Options` | `bayleaf-syntax`, `bayleaf-core` | Grammar productions, CLI flags, warning/deprecation codes |
| `Source/DafnyCore/Resolver`, `AST` | `bayleaf-resolve` | Name/type resolution rules, subtype & subset checks |
| `Source/DafnyCore/Rewriters` | `bayleaf-rewrite` | Triggers, induction, `ForallStmt`, match compilation |
| `Source/DafnyCore/Verifier` | `bayleaf-boogie`, `bayleaf-vc`, `bayleaf-smt` | Boogie lowering rules & WP VC encoding |
| `Source/DafnyCore/DafnyPrelude.bpl` | `crates/bayleaf-boogie/assets/DafnyPrelude.bpl` | Pulled automatically by `sync_upstream_dafny.sh --apply` |
| `Source/DafnyCore/Compilers`, `Source/DafnyRuntime` | `bayleaf-codegen` | DAST lowering & `rs`/`js`/`py`/`go`/`cs`/`java` emission |
| `Source/DafnyLanguageServer` | `bayleaf-lsp` | LSP methods & gutter diagnostics |
| `Source/DafnyDriver` | `bayleaf-driver`, `bayleaf-cli` | CLI dispatch, `DAFNY_COMPAT_VERSION`, exit behavior |
| `Source/DafnyStandardLibraries` | `crates/bayleaf-syntax/assets/*.doo` | Pulled automatically from the nightly release zip by `--apply` |
| `Source/IntegrationTests/TestFiles/LitTests/LitTest` | `.dafny-tests/` (`compat-harness`) | Sparse-checked out at `.dafny-version` by `setup_dafny_tests.sh` |

## CI Automation

- [`.github/workflows/compat.yml`](../.github/workflows/compat.yml) reads `.dafny-version` dynamically, downloads the matching prebuilt nightly oracle into `.dafny-bin/` via `scripts/setup_dafny_oracle.sh --github-path` (cached by `.dafny-version`), and sparse-checks out `.dafny-tests/` via `scripts/setup_dafny_tests.sh`.
- [`.github/workflows/upstream-watch.yml`](../.github/workflows/upstream-watch.yml) runs weekly on Mondays at 09:00 UTC (and via `workflow_dispatch`), checking the latest upstream Dafny nightly against `.dafny-version` and opening or updating the `Upstream Dafny nightly parity sync` issue with the crate-mapped diff report whenever a newer nightly lands.
