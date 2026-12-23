export type WasmSpan = { file: string; line: number; column: number }
export type WasmDiagnostic = { severity: "error" | "warning" | "info"; message: string; span: WasmSpan | null }
export type WasmAssertion = { id: number; span: WasmSpan | null; message: string; related: WasmSpan | null; related_message: string | null }
export type WasmVc = { index: number; name: string; member: string; kind: string; span: WasmSpan | null; smt2: string; flag_names: string[]; assertions: WasmAssertion[] }
export type WasmCompileResult = { ok: boolean; diagnostics: WasmDiagnostic[]; vcs: WasmVc[] }
export type WasmBatch = { vc_indices: number[]; smt2: string }
export type WasmBatchedCompileResult = { ok: boolean; diagnostics: WasmDiagnostic[]; vcs: WasmVc[]; batches: WasmBatch[] }
export type WasmSessionVc = WasmVc & { uses_shared: boolean; proved_by_fast_path?: boolean }
export type WasmSessionBatch = WasmBatch & { uses_shared: boolean }
export type WasmSessionCompileResult = {
  ok: boolean
  diagnostics: WasmDiagnostic[]
  shared_preamble: string
  vcs: WasmSessionVc[]
  batches: WasmSessionBatch[]
}
export type WasmVerdictInput = {
  member: string
  kind?: string
  outcome: "Correct" | "Errors" | "TimedOut" | "OutOfResource" | "Inconclusive"
  durationMicros?: number
  resourceCount?: number
  message?: string
  counterexampleRaw?: string
  line?: number
  column?: number
}
export type WasmJsonReport = {
  version: 1
  members: {
    name: string
    kind: string
    outcome: "Correct" | "Errors" | "TimedOut" | "OutOfResource" | "Inconclusive"
    span: WasmSpan | null
    duration_micros: number
    resource_count: number
    assertions: { file: string; line: number; column: number; message: string; failed: boolean; related: WasmSpan | null; related_message: string | null }[]
    counterexample: { raw: string; bindings: { name: string; value: string }[] } | null
  }[]
}
export type WasmSmtSolver = {
  solveVc(
    smt2: string,
    flagNames: string[],
    opts: { extractCounterexample: boolean; rlimit?: number; timeoutSecs: number }
  ):
    | Promise<{ status: "Unsat" | "Sat" | "TimedOut" | "OutOfResource" | "Unknown"; failingFlags?: number[]; counterexampleRaw?: string; durationMicros?: number; resourceCount?: number }>
    | { status: "Unsat" | "Sat" | "TimedOut" | "OutOfResource" | "Unknown"; failingFlags?: number[]; counterexampleRaw?: string; durationMicros?: number; resourceCount?: number }
}

export declare function version(): string
export declare function resolveDafny(source: string, filename?: string): { ok: boolean; diagnostics: WasmDiagnostic[] }
export declare function compileToVcs(source: string, filename?: string, timeoutSecs?: number): WasmCompileResult
export declare function compileToVcsBatched(source: string, filename?: string, timeoutSecs?: number): WasmBatchedCompileResult
export declare function compileToVcsSession(
  source: string,
  filename?: string,
  timeoutSecs?: number,
  memberPrefixes?: string[]
): WasmSessionCompileResult
export declare function finalizeReport(filename: string, verdicts: WasmVerdictInput[]): WasmJsonReport
export declare function verifyDafnyWasm(
  source: string,
  filename: string,
  solver: WasmSmtSolver,
  opts?: { extractCounterexample?: boolean; rlimit?: number; timeoutSecs?: number }
): Promise<{ ok: boolean; diagnostics: WasmDiagnostic[]; report: WasmJsonReport }>
