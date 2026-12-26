#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT_DIR}"

CORE_OUT="playground/public/wasm/core"
CODEGEN_OUT="playground/public/wasm/codegen"

mkdir -p "${CORE_OUT}" "${CODEGEN_OUT}"

echo "Building bayleaf-wasm (wasm32-unknown-unknown --release)..."
cargo build --release --target wasm32-unknown-unknown -p bayleaf-wasm

echo "Building bayleaf-codegen-wasm (wasm32-unknown-unknown --release)..."
cargo build --release --target wasm32-unknown-unknown -p bayleaf-codegen-wasm

# `playground/src/engine/wasm-module.ts` uses the reset function to start again after a trap.
echo "Running wasm-bindgen (--target web)..."
rm -rf "${CORE_OUT:?}/"* "${CODEGEN_OUT:?}/"*
wasm-bindgen --target web --experimental-reset-state-function --out-dir "${CORE_OUT}" \
  target/wasm32-unknown-unknown/release/bayleaf_wasm.wasm
wasm-bindgen --target web --experimental-reset-state-function --out-dir "${CODEGEN_OUT}" \
  target/wasm32-unknown-unknown/release/bayleaf_codegen_wasm.wasm

if command -v wasm-opt >/dev/null 2>&1; then
  echo "Optimizing WASM modules with wasm-opt -Oz..."
  wasm-opt -Oz "${CORE_OUT}/bayleaf_wasm_bg.wasm" \
    -o "${CORE_OUT}/bayleaf_wasm_bg.wasm"
  wasm-opt -Oz "${CODEGEN_OUT}/bayleaf_codegen_wasm_bg.wasm" \
    -o "${CODEGEN_OUT}/bayleaf_codegen_wasm_bg.wasm"
else
  echo "warning: wasm-opt not found; skipping size optimization." >&2
fi

print_size() {
  local label="$1"
  local file="$2"
  local raw gz
  raw="$(wc -c < "${file}" | tr -d ' ')"
  gz="$(gzip -c "${file}" | wc -c | tr -d ' ')"
  printf "%s: %s bytes raw, %s bytes gzipped\n" "${label}" "${raw}" "${gz}"
}

print_size "bayleaf_wasm_bg.wasm" "${CORE_OUT}/bayleaf_wasm_bg.wasm"
print_size "bayleaf_codegen_wasm_bg.wasm" "${CODEGEN_OUT}/bayleaf_codegen_wasm_bg.wasm"
