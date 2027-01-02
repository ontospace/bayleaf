// Static ES module import of the compiled WASM module keeps this compatible
// with Cloudflare Workers (`workerd`), which forbids dynamic Wasm compilation.
import * as imported from "./pkg/bayleaf_wasm_bg.wasm"
import * as glue from "./pkg/bayleaf_wasm_bg.js"

const WASM_FILE = "./pkg/bayleaf_wasm_bg.wasm"
const GIB = 2 ** 30
const PAGES_64_MIB = 1024

/** The exports of the running instance. */
let instance = null
/** The error that stopped the instance. The instance is not usable after a trap. */
let failure = null
/** Active calls. A part callback can call this module again. */
let depth = 0

/**
 * The compiled module, or `null` if this runtime gives only a ready instance (bundlers for the
 * browser) and there is no file system to read the module from.
 */
function readModule() {
  // The default export is a module in Workers and a file path in Bun.
  const source = Reflect.get(imported, "default")
  if (source instanceof WebAssembly.Module) return source
  const fs = globalThis.process?.getBuiltinModule?.("node:fs")
  if (!fs) return null
  const path = typeof source === "string" ? source : WASM_FILE
  try {
    return new WebAssembly.Module(fs.readFileSync(path.startsWith(".") ? new URL(path, import.meta.url) : path))
  } catch {
    return null
  }
}

/** Start an instance, or return `null` if there is no module to start it from. */
function start() {
  let exports = imported
  if (instance || !imported.memory) {
    const module = readModule()
    if (!module) {
      if (instance) return null
      throw new Error("cannot load the bayleaf WebAssembly module in this JavaScript runtime")
    }
    exports = new WebAssembly.Instance(module, { "./bayleaf_wasm_bg.js": glue }).exports
  }
  // Detach the buffer of the old memory, so that the glue does not use its cached view again.
  instance?.memory.grow(0)
  glue.__wbg_set_wasm(exports)
  exports.__wbindgen_start()
  return exports
}

instance = start()

/** Whether the memory of the stopped instance is full: near 4 GiB, or at a lower host limit. */
function isMemoryFull() {
  if (instance.memory.buffer.byteLength >= 3 * GIB) return true
  try {
    instance.memory.grow(PAGES_64_MIB)
    return false
  } catch {
    return true
  }
}

/** The error to report if `error` stopped the instance, and `null` for all other errors. */
function describeFailure(error) {
  const isStackOverflow =
    error?.name === "InternalError" || (error instanceof RangeError && /call stack/i.test(error.message))
  if (isStackOverflow) {
    return new Error("the program is nested too deeply for the WebAssembly stack", { cause: error })
  }
  if (!(error instanceof WebAssembly.RuntimeError)) return null
  if (isMemoryFull()) {
    const mib = Math.round(instance.memory.buffer.byteLength / 2 ** 20)
    return new Error(
      `the program is too large for the WebAssembly memory (${mib} MiB in use); split it into smaller files, or use the native bayleaf program`,
      { cause: error }
    )
  }
  return new Error(`internal error in bayleaf: ${error.message}`, { cause: error })
}

/**
 * Call an exported function. A trap becomes an error with a clear text, and the next call uses a
 * new instance.
 */
function call(fn, args, onPart) {
  if (failure) {
    const next = depth === 0 ? start() : null
    if (!next) {
      throw new Error("bayleaf stopped after an earlier error; load the module again to continue", { cause: failure })
    }
    instance = next
    failure = null
  }
  let sinkError = null
  const sink = (part) => {
    try {
      onPart(JSON.parse(part))
      // A nested call stopped the instance, and `onPart` ignored its error.
      if (failure) throw failure
    } catch (error) {
      sinkError = { error }
      throw error
    }
  }
  depth += 1
  try {
    return onPart ? fn(...args, sink) : fn(...args)
  } catch (error) {
    // An error of the callback does not stop the instance, also if it is a trap of another module.
    if (sinkError && sinkError.error === error) throw error
    const described = describeFailure(error)
    if (!described) throw error
    failure = described
    throw described
  } finally {
    depth -= 1
  }
}

/** Return the Bayleaf WASM crate version. */
export function version() {
  return call(glue.version, [])
}

/** Parse and resolve an in-memory Dafny file. */
export function resolveDafny(source, filename = "model.dfy") {
  return JSON.parse(call(glue.resolve_dafny, [source, filename]))
}

/** Compile an in-memory Dafny file into SMT-LIB2 verification conditions. */
export function compileToVcs(source, filename = "model.dfy", timeoutSecs = 10) {
  return JSON.parse(call(glue.compile_to_vcs, [source, filename, timeoutSecs]))
}

/**
 * Compile an in-memory Dafny file into disjunctive SMT-LIB2 batches plus
 * materialized per-VC fallback queries.
 */
export function compileToVcsBatched(source, filename = "model.dfy", timeoutSecs = 10) {
  return JSON.parse(call(glue.compile_to_vcs_batched, [source, filename, timeoutSecs]))
}

/**
 * Compile an in-memory Dafny file into a shared SMT-LIB2 preamble plus compact
 * per-VC and per-batch deltas for persistent solver sessions.
 *
 * When `memberPrefixes` is non-empty, only procedures whose member name starts
 * with one of the prefixes are lowered, pruned, and serialized.
 */
export function compileToVcsSession(source, filename = "model.dfy", timeoutSecs = 10, memberPrefixes = []) {
  const args = [source, filename, timeoutSecs, memberPrefixes.join(",")]
  return JSON.parse(call(glue.compile_to_vcs_session_filtered, args))
}

/**
 * Compile the same session as `compileToVcsSession`, and give it to `onPart` in parts. Use this
 * for large programs: a complete session that is longer than the longest JavaScript string is an
 * error in `compileToVcsSession`.
 *
 * The first part has `shared_preamble`, `vc_count` and `batch_count`. Each later part has the next
 * `vcs` and `batches`. The session is usable only if the result has `complete: true`.
 */
export function compileToVcsSessionParts(source, filename, timeoutSecs, memberPrefixes, onPart) {
  const args = [source, filename, timeoutSecs, memberPrefixes.join(",")]
  return JSON.parse(call(glue.compile_to_vcs_session_parts, args, onPart))
}

/** Format an in-memory Dafny file after verifying it parses cleanly. */
export function formatDafny(source) {
  return JSON.parse(call(glue.format_dafny, [source]))
}

/** Parse and resolve a multi-file in-memory Dafny project and return rich diagnostics and symbols. */
export function analyzeProject(files, entryFile = "main.dfy", opts = {}) {
  return JSON.parse(call(glue.analyze_project, [JSON.stringify(files), entryFile, JSON.stringify(opts)]))
}

/** List comment and literal ranges with half-open JavaScript offsets. */
export function sourceRanges(source) {
  return JSON.parse(call(glue.source_ranges, [source]))
}

/**
 * Parse an in-memory Dafny file and describe its members, specifications, proof statements and
 * attributes.
 */
export function programFacts(source, filename = "model.dfy", opts = {}) {
  return JSON.parse(call(glue.program_facts, [source, filename, JSON.stringify(opts)]))
}

/** Compile a multi-file in-memory Dafny project to formatted Boogie 3.5.8 IR. */
export function compileProjectToBoogie(files, entryFile = "main.dfy", opts = {}) {
  return JSON.parse(call(glue.compile_project_to_boogie, [JSON.stringify(files), entryFile, JSON.stringify(opts)]))
}

/**
 * Compile a multi-file in-memory Dafny project into a shared SMT-LIB2 preamble,
 * per-VC/per-batch deltas, range spans, and pure-Rust fast-path proof summaries.
 */
export function compileProjectToVcsSession(files, entryFile = "main.dfy", opts = {}) {
  return JSON.parse(call(glue.compile_project_to_vcs_session, [JSON.stringify(files), entryFile, JSON.stringify(opts)]))
}

/** Compile the same session as `compileProjectToVcsSession`, and give it to `onPart` in parts. */
export function compileProjectToVcsSessionParts(files, entryFile, opts, onPart) {
  const args = [JSON.stringify(files), entryFile, JSON.stringify(opts)]
  return JSON.parse(call(glue.compile_project_to_vcs_session_parts, args, onPart))
}

/** Format a raw Z3 `(get-model)` string into readable counterexample text and bindings. */
export function formatCounterexample(modelSmt2) {
  return JSON.parse(call(glue.format_counterexample, [modelSmt2]))
}

/** Convert solver verdicts into the canonical `--log-format json` report. */
export function finalizeReport(filename, verdicts) {
  const tsv = verdicts
    .map((v) => {
      const ce = (v.counterexampleRaw ?? "").replaceAll("\t", " ").replaceAll("\n", "\\n")
      const msg = (v.message ?? "").replaceAll("\t", " ").replaceAll("\n", " ")
      return [
        v.member ?? "unknown",
        v.kind ?? "correctness",
        v.outcome ?? "Inconclusive",
        String(v.durationMicros ?? 0),
        String(v.resourceCount ?? 0),
        msg,
        ce,
        String(v.line ?? 1),
        String(v.column ?? 1),
      ].join("\t")
    })
    .join("\n")
  return JSON.parse(call(glue.finalize_report, [filename, tsv]))
}

const OUTCOMES = new Map([
  ["Unsat", "Correct"],
  ["Sat", "Errors"],
  ["TimedOut", "TimedOut"],
  ["OutOfResource", "OutOfResource"],
])

/**
 * Verify an in-memory Dafny file using a caller-supplied SMT solver callback.
 *
 * `solver.solveVc(smt2, flagNames, opts)` must return:
 * `{ status: "Unsat"|"Sat"|"TimedOut"|"OutOfResource"|"Unknown", failingFlags?: number[], counterexampleRaw?: string, durationMicros?: number, resourceCount?: number }`.
 */
export async function verifyDafnyWasm(source, filename, solver, opts = {}) {
  const timeoutSecs = opts.timeoutSecs ?? 10
  const compiled = compileToVcs(source, filename, timeoutSecs)
  if (!compiled.ok) {
    return {
      ok: false,
      diagnostics: compiled.diagnostics,
      report: { version: 1, members: [] },
    }
  }
  const verdicts = []
  for (const vc of compiled.vcs) {
    const res = await solver.solveVc(vc.smt2, vc.flag_names, {
      extractCounterexample: opts.extractCounterexample ?? true,
      rlimit: opts.rlimit,
      timeoutSecs,
    })
    const firstFailed = res.failingFlags?.[0] ?? 0
    const meta = vc.assertions[firstFailed] ?? vc.assertions[0]
    const outcome = OUTCOMES.get(res.status) ?? "Inconclusive"
    verdicts.push({
      member: vc.member,
      kind: vc.kind,
      outcome,
      durationMicros: res.durationMicros ?? 0,
      resourceCount: res.resourceCount ?? 0,
      message: outcome === "Errors" ? (meta?.message ?? "assertion could not be proved") : "",
      counterexampleRaw: res.counterexampleRaw ?? "",
      line: meta?.span?.line ?? vc.span?.line ?? 1,
      column: meta?.span?.column ?? vc.span?.column ?? 1,
    })
  }
  return {
    ok: verdicts.every((v) => v.outcome === "Correct"),
    diagnostics: [],
    report: finalizeReport(filename, verdicts),
  }
}
