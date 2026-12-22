# `@ontoapp/bayleaf`

Pure-Rust, drop-in replacement for Dafny `4.11.0` compiled to WebAssembly (`bayleaf-wasm`).

Runs on **Cloudflare Workers (`workerd`), browsers, Bun, Node, and any JS/WASM environment** with zero filesystem, OS thread, or subprocess access. Use `@ontoapp/bayleaf` everywhere by default, and pair it with the native `bayleaf` binary when native execution is supported.

## Install

```bash
npm install @ontoapp/bayleaf
# or
bun add @ontoapp/bayleaf
```

## Usage

```ts
import { resolveDafny, compileToVcs, compileToVcsBatched, verifyDafnyWasm, finalizeReport } from "@ontoapp/bayleaf"

const source = `
method Inc(x: int) returns (y: int)
  requires x >= 0
  ensures y > x
{
  y := x + 1;
}
`

// Parse and resolve in-memory
const resolved = resolveDafny(source, "model.dfy")

// Compile to SMT-LIB2 verification conditions (or disjunctive batches with per-VC fallbacks)
const compiled = compileToVcs(source, "model.dfy", 30)
const batched = compileToVcsBatched(source, "model.dfy", 30)

// Verify end-to-end with any SMT solver adapter (e.g. Z3 WASM or native Z3)
const result = await verifyDafnyWasm(source, "model.dfy", solver, {
  timeoutSecs: 30,
  extractCounterexample: true,
})
```

## Native binaries

For CLI usage, CI, or local development where native binaries are supported, download a prebuilt archive from [GitHub Releases](https://github.com/ontospace/bayleaf/releases) (with statically bundled Z3 and the Dafny `4.11.0` standard library) or install via `cargo install bayleaf-cli`.

## License

MIT
