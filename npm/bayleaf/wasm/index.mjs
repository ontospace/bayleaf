// Static ES module import of the compiled WASM module keeps this compatible
// with Cloudflare Workers (`workerd`), which forbids dynamic Wasm compilation.
import * as wasm from "./pkg/bayleaf_wasm.js"

/** Return the Bayleaf WASM crate version. */
export function version() {
  return wasm.version()
}

/** Parse and resolve an in-memory Dafny file. */
export function resolveDafny(source, filename = "model.dfy") {
  return JSON.parse(wasm.resolve_dafny(source, filename))
}

/** Compile an in-memory Dafny file into SMT-LIB2 verification conditions. */
export function compileToVcs(source, filename = "model.dfy", timeoutSecs = 10) {
  return JSON.parse(wasm.compile_to_vcs(source, filename, timeoutSecs))
}

/**
 * Compile an in-memory Dafny file into disjunctive SMT-LIB2 batches plus
 * materialized per-VC fallback queries.
 */
export function compileToVcsBatched(source, filename = "model.dfy", timeoutSecs = 10) {
  return JSON.parse(wasm.compile_to_vcs_batched(source, filename, timeoutSecs))
}

/**
 * Compile an in-memory Dafny file into a shared SMT-LIB2 preamble plus compact
 * per-VC and per-batch deltas for persistent solver sessions.
 *
 * When `memberPrefixes` is non-empty, only procedures whose member name starts
 * with one of the prefixes are lowered, pruned, and serialized.
 */
export function compileToVcsSession(source, filename = "model.dfy", timeoutSecs = 10, memberPrefixes = []) {
  const raw =
    memberPrefixes.length > 0
      ? wasm.compile_to_vcs_session_filtered(source, filename, timeoutSecs, memberPrefixes.join(","))
      : wasm.compile_to_vcs_session(source, filename, timeoutSecs)
  return JSON.parse(raw)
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
  return JSON.parse(
    wasm.compile_to_vcs_session_parts(source, filename, timeoutSecs, memberPrefixes.join(","), (part) => {
      onPart(JSON.parse(part))
    })
  )
}

/** Format an in-memory Dafny file after verifying it parses cleanly. */
export function formatDafny(source) {
  return JSON.parse(wasm.format_dafny(source))
}

/** Parse and resolve a multi-file in-memory Dafny project and return rich diagnostics and symbols. */
export function analyzeProject(files, entryFile = "main.dfy", opts = {}) {
  return JSON.parse(wasm.analyze_project(JSON.stringify(files), entryFile, JSON.stringify(opts)))
}

/** Compile a multi-file in-memory Dafny project to formatted Boogie 3.5.5 IR. */
export function compileProjectToBoogie(files, entryFile = "main.dfy", opts = {}) {
  return JSON.parse(wasm.compile_project_to_boogie(JSON.stringify(files), entryFile, JSON.stringify(opts)))
}

/**
 * Compile a multi-file in-memory Dafny project into a shared SMT-LIB2 preamble,
 * per-VC/per-batch deltas, range spans, and pure-Rust fast-path proof summaries.
 */
export function compileProjectToVcsSession(files, entryFile = "main.dfy", opts = {}) {
  return JSON.parse(wasm.compile_project_to_vcs_session(JSON.stringify(files), entryFile, JSON.stringify(opts)))
}

/** Compile the same session as `compileProjectToVcsSession`, and give it to `onPart` in parts. */
export function compileProjectToVcsSessionParts(files, entryFile, opts, onPart) {
  return JSON.parse(
    wasm.compile_project_to_vcs_session_parts(JSON.stringify(files), entryFile, JSON.stringify(opts), (part) => {
      onPart(JSON.parse(part))
    })
  )
}

/** Format a raw Z3 `(get-model)` string into readable counterexample text and bindings. */
export function formatCounterexample(modelSmt2) {
  return JSON.parse(wasm.format_counterexample(modelSmt2))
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
  return JSON.parse(wasm.finalize_report(filename, tsv))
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
