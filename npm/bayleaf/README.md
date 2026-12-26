# `@ontoapp/bayleaf`

Pure-Rust, drop-in replacement for upstream Dafny (tracking the pinned nightly in `.dafny-version`) compiled to WebAssembly (`bayleaf-wasm`).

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

A result that is longer than one JavaScript string can be (512 MB in V8) is `ok: false` with an error diagnostic. For large programs, get the session in parts:

```ts
import { compileToVcsSessionParts } from "@ontoapp/bayleaf"

const status = compileToVcsSessionParts(source, "model.dfy", 30, ["Check_"], (part) => {
  if ("shared_preamble" in part) start(part.shared_preamble, part.vc_count)
  else for (const vc of part.vcs) solve(vc)
})
if (!status.complete) throw new Error(status.diagnostics[0]?.message)
```

A program can also be too large for the 4 GB of WebAssembly memory. Then the function throws an `Error` that says so, with the WebAssembly trap in `cause`. In Node, Bun and Workers the next call uses a new instance. In a browser bundle, load the module again (for example in a new Web Worker).

## Native binaries

For CLI usage, CI, or local development where native binaries are supported, download a prebuilt archive from [GitHub Releases](https://github.com/ontospace/bayleaf/releases) (with statically bundled Z3 and the pinned Dafny nightly standard library) or install via `cargo install bayleaf-cli`.

## License

MIT
