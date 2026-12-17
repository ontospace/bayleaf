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

setup-dafny-tests:
    ./scripts/setup_dafny_tests.sh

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

deny:
    cargo deny --offline check licenses bans sources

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

ci: fmt-check lint test deny
