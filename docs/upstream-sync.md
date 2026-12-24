# Keeping Parity with Upstream Dafny

`bayleaf` tracks a single pinned upstream tag in [.dafny-version](../.dafny-version) (`v4.11.0`) and automates pulling upstream test suites, Boogie prelude changes, and precompiled standard library `.doo` archives so syncing new Dafny releases stays repeatable.

## Quick 3-Step Workflow

```bash
# 1. Check whether dafny-lang/dafny has published a newer release
just upstream-check

# 2. Generate a crate-mapped report of upstream changes, DafnyPrelude.bpl diff, and new LitTests
just upstream-diff

# 3. Pull upstream assets (.dafny-tests, DafnyPrelude.bpl, stdlib .doo archives) and run parity suites
just sync-dafny latest --run-parity
```

To inspect or pull a specific tag, branch, or commit instead of the latest release:

```bash
just upstream-diff v4.12.0 --out /tmp/dafny-diff.md
just sync-dafny v4.12.0
just parity
```

`--apply` downloads and checks every file before it changes the first one. If a download or a check fails, the checkout stays as it was and `.dafny-version` keeps its value.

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
| `Source/DafnyStandardLibraries` | `crates/bayleaf-syntax/assets/*.doo` | Pulled automatically from release zip by `--apply` |
| `Source/IntegrationTests/TestFiles/LitTests/LitTest` | `.dafny-tests/` (`compat-harness`) | Sparse-checked out at `.dafny-version` by `setup_dafny_tests.sh` |

## CI Automation

- [`.github/workflows/compat.yml`](../.github/workflows/compat.yml) reads `.dafny-version` dynamically so bumping `.dafny-version` automatically points CI's `setup-dafny-action` oracle and `.dafny-tests/` cache at the new upstream version.
- [`.github/workflows/upstream-watch.yml`](../.github/workflows/upstream-watch.yml) runs weekly on Mondays at 09:00 UTC (and via `workflow_dispatch`), opening or updating an issue titled `Upstream Dafny <version> parity sync` with the crate-mapped diff report whenever a new upstream release lands.
