# `@ontoapp/bayleaf`

Pure-Rust, drop-in replacement for upstream Dafny (tracking the pinned nightly in `.dafny-version`) compiled to WebAssembly (`bayleaf-wasm`).

Runs on **Cloudflare Workers (`workerd`), browsers, Bun, Node, and any JS/WASM environment** with zero filesystem, OS thread, or subprocess access. Use `@ontoapp/bayleaf` everywhere by default, and pair it with the native `bayleaf` binary when native execution is supported.

## Install

```bash
npm install -D @ontoapp/bayleaf
# or
bun add -D @ontoapp/bayleaf
```

## CLI (`bayleaf` and `dafny`)

Installing `@ontoapp/bayleaf` adds both `bayleaf` and `dafny` to `node_modules/.bin/`. The wrapper automatically uses the native binary when available and falls back to the bundled WebAssembly module otherwise:

1. `BAYLEAF_PATH` override (fails loudly if set to a missing file)
2. Version-pinned cached binary (`$BAYLEAF_CACHE_DIR` or `~/.cache/bayleaf/v<version>/<target>/bayleaf`)
3. Another native `bayleaf` executable on `PATH`
4. First-run download from GitHub Releases (SHA-256 verified before extraction)
5. Bundled WebAssembly fallback (`BAYLEAF_MODE=wasm` forces WASM; uses the fast-path prover plus `z3` on `PATH` or `z3-solver` when a VC needs SMT)

Set `BAYLEAF_NO_DOWNLOAD=1` in air-gapped environments to skip the automatic download.

## Library Usage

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

## Program facts

Both the native and WebAssembly packages export `sourceRanges(source)`. The Dafny lexer returns comments, strings, verbatim strings and character literals in source order. Each entry has a `kind` and half-open UTF-16 offsets `start` and `end`. Use `source.slice(start, end)` to read the original text. Ranges also work on incomplete fragments. Use `programFacts` to check whether a source parses.

`programFacts` parses a source and describes it, for tools that look for assumptions and empty proofs. It is in `@ontoapp/bayleaf` and in `@ontoapp/bayleaf/node`. All facts come from the syntax tree, so comments and strings have no effect.

```ts
import { programFacts } from "@ontoapp/bayleaf"

const facts = programFacts("lemma {:axiom} L(x: int) requires false ensures x > 0", "model.dfy")
if (!facts.ok) throw new Error(facts.diagnostics[0]?.message)
facts.members[0].has_body // false
facts.members[0].attributes[0].name // "axiom"
facts.members[0].requires[0].literal // false
facts.members[0].ensures[0].tree // { kind: "binary", op: ">", left: { kind: "term", text: "x" }, right: { kind: "int", value: "0" } }
facts.statements.filter((s) => s.kind === "assume") // []
```

`facts.loops` has the invariants, `facts.blocks` has the `ensures` clauses of `forall` statements and `opaque` blocks, and `facts.attributes` has each attribute in the source. A source with syntax errors gives only `ok: false` and `diagnostics`. The function does not resolve names and does not read included files. For UTF-16 characters, pass `{ unicode_char: false }`, or `{ unicodeChar: false }` in `@ontoapp/bayleaf/node`. The function in `@ontoapp/bayleaf/node` is synchronous and throws if the native addon is not on disk yet.

## Native verification in Node and Bun

Use `verifyDafny` with the native addon to check a complete Dafny program. By default, each character represents one Unicode scalar value. For JavaScript string lengths and indexing, pass `unicodeChar: false` to use UTF-16 code units. This option also applies when extracting a counterexample.

```ts
import { verifyDafny } from "@ontoapp/bayleaf/node"

const program = 'lemma Utf16() ensures |"😀"| == 2 {}'
const result = await verifyDafny(program, { unicodeChar: false })
console.log(result.status) // Correct
```

To select verification obligations within a composed program, pass `filterSymbol`. The verifier still parses and resolves the entire source. For example, `{ filterSymbol: "Primary" }` selects names containing `Primary`. A trailing dot selects a suffix, so `"Primary.Preserve."` selects names ending in `Primary.Preserve`. Inspect `result.members` to check coverage. As with the CLI, a filter that matches no symbols can return zero verified members.

Set `arithmeticSolver: 6` to pass the same Z3 arithmetic option as `--solver-option=O:smt.arith.solver=6`. This applies to the proof and counterexample passes. For a WebAssembly project, set `arithmetic_solver: 6` in the project options. It is useful for integer models with very large constants. Check the outcome of each member because solver resource use can change.

### Cancelling a native query

Pass an `AbortSignal` to `solveSmt2` or `verifyDafny` from `@ontoapp/bayleaf/node` to stop a queued or running query in Node or Bun.

```ts
import { solveSmt2 } from "@ontoapp/bayleaf/node"

const controller = new AbortController()
const pending = solveSmt2(query, { signal: controller.signal, timeoutMs: 30_000 })
controller.abort()
const result = await pending
```

Cancellation sets `reason` to `"cancelled"`. A cancelled `solveSmt2` call returns `status: "unknown"` and `model: null`. A cancelled `verifyDafny` call returns `ok: false` and `status: "Inconclusive"` with no member results or counterexample.

Z3 interruption is cooperative. The promise settles when the native task returns. If you need a hard deadline, run the task in a separate process. A native addon that predates cancellation rejects requests with a live signal before starting the query.

## Native binaries

For CLI usage, CI, or local development where native binaries are supported, download a prebuilt archive from [GitHub Releases](https://github.com/ontospace/bayleaf/releases) (with statically bundled Z3 and the pinned Dafny nightly standard library) or install via `cargo install bayleaf-cli`.

## License

MIT
