default:
    @just --list

setup-hooks:
    #!/usr/bin/env bash
    set -euo pipefail
    if ! command -v prek >/dev/null 2>&1; then
        echo "warning: prek not found; skipping git hook installation."
        exit 0
    fi
    if git config --get --local core.hooksPath >/dev/null 2>&1; then
        git config --unset-all --local core.hooksPath
    fi
    prek install
    echo "prek hooks installed."

setup-dafny:
    ./scripts/setup_dafny_oracle.sh

setup-dafny-tests:
    ./scripts/setup_dafny_tests.sh

setup-dafny-corpus:
    ./scripts/setup_dafny_corpus.sh

upstream-check:
    ./scripts/sync_upstream_dafny.sh --check

upstream-diff *args:
    ./scripts/sync_upstream_dafny.sh --diff {{args}}

sync-dafny version *args:
    ./scripts/sync_upstream_dafny.sh --apply {{version}} {{args}}

check-docs:
    ./scripts/sync_upstream_dafny.sh --check-docs

diff-fixtures *args:
    cargo build --release --bin bayleaf --bin compat-harness
    ./target/release/compat-harness --diff-fixtures {{args}}

diff-mutate *args:
    cargo build --release --bin bayleaf --bin compat-harness
    ./target/release/compat-harness --diff-mutate {{args}}

diff-corpus *args:
    cargo build --release --bin bayleaf --bin compat-harness
    ./target/release/compat-harness --diff-corpus {{args}}

parity:
    cargo build --release --bin bayleaf --bin compat-harness
    ./scripts/sync_upstream_dafny.sh --check-docs
    ./target/release/compat-harness --smoke-only
    ./target/release/compat-harness --mutation
    ./target/release/compat-harness --diff-fixtures
    ./target/release/compat-harness --upstream-parse
    ./target/release/compat-harness --comp-lit
    ./target/release/compat-harness --verify-lit

fmt:
    cargo fmt --all

fmt-check:
    cargo fmt --all -- --check

check:
    cargo check --workspace --all-targets

lint:
    cargo clippy --workspace --all-targets

test:
    cargo test --workspace

build:
    cargo build --release --bin bayleaf

build-pgo:
    ./scripts/build_pgo.sh

# Same as CI: all four checks, including advisories (needs network).
# The pre-commit hook runs the offline subset (licenses bans sources) on purpose;
# advisories are enforced in CI and here, not in the hook.
deny:
    cargo deny check

compat *args:
    cargo build --release --bin bayleaf --bin compat-harness
    ./target/release/compat-harness {{args}}

test-dafny *args:
    cargo build --release --bin bayleaf --bin compat-harness
    ./target/release/compat-harness --upstream-parse {{args}}

test-all: test compat test-dafny

bench:
    cargo build --release --bin bayleaf --bin compat-harness
    ./target/release/compat-harness --bench

fuzz-smoke:
    cargo test --workspace fuzz_smoke

coverage:
    cargo llvm-cov --workspace --summary-only

graph:
    python3 scripts/package_graph.py --write

graph-check:
    python3 scripts/package_graph.py --check

playground-wasm:
    ./scripts/build_playground_wasm.sh

playground-dev:
    cd playground && npm run dev

playground-build:
    cd playground && npm run build

playground-test:
    cd playground && npm run test:e2e

ci: fmt-check lint test deny graph-check
