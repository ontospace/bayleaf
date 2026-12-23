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
    const outcome =
      res.status === "Unsat"
        ? "Correct"
        : res.status === "Sat"
          ? "Errors"
          : res.status === "TimedOut"
            ? "TimedOut"
            : res.status === "OutOfResource"
              ? "OutOfResource"
              : "Inconclusive"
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
