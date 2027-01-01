export interface VerifyDafnyOptions {
  /** Stop this verification and discard incomplete results. Returns Inconclusive with reason "cancelled". */
  signal?: AbortSignal
  /** Use Unicode scalar values (default). Pass false to count UTF-16 code units. */
  unicodeChar?: boolean
  /** Dafny --filter-symbol. Match a source name substring, or a suffix if the filter ends in a dot. */
  filterSymbol?: string
  /** Select Z3 arithmetic solver 6, as with --solver-option=O:smt.arith.solver=6. */
  arithmeticSolver?: 6
  timeoutSecs?: number
  rlimit?: number
  seed?: number
  extractCounterexample?: boolean
  allowWarnings?: boolean
  standardLibraries?: boolean
  disableNonlinearArithmetic?: boolean
}

export interface BayleafSpan {
  file: string
  line: number
  column: number
}

export interface BayleafAssertionDetail {
  file: string
  line: number
  column: number
  message: string
  failed: boolean
  related: BayleafSpan | null
  related_message: string | null
}

export interface BayleafCounterexampleBinding {
  name: string
  value: string
}

export interface BayleafCounterexample {
  raw: string
  bindings: BayleafCounterexampleBinding[]
}

export interface BayleafMemberResult {
  name: string
  kind: string
  outcome: "Correct" | "Errors" | "TimedOut" | "OutOfResource" | "Inconclusive"
  span: BayleafSpan | null
  duration_micros: number
  resource_count: number
  assertions: BayleafAssertionDetail[]
  counterexample: BayleafCounterexample | null
}

export interface VerifyDafnyResult {
  ok: boolean
  status: "Correct" | "Errors" | "TimedOut" | "OutOfResource" | "Inconclusive" | "Error"
  members: BayleafMemberResult[]
  counterexample: string | null
  reason: string | null
  assertionCount: number
  durationMs: number
  solverVersion: string
}

export interface SolveSmt2Options {
  /** Interrupt this query. Cancellation returns unknown with reason "cancelled" and no model. */
  signal?: AbortSignal
  timeoutMs?: number
  rlimit?: number
  seed?: number
}

export interface SolveSmt2Result {
  status: "sat" | "unsat" | "unknown" | "error"
  model: string | null
  reason: string | null
  durationMs: number
  solverVersion: string
}

export function isNativeAddonAvailable(): boolean
export function verifyDafny(source: string, opts?: VerifyDafnyOptions): Promise<VerifyDafnyResult>
export function solveSmt2(smt2: string, opts?: SolveSmt2Options): Promise<SolveSmt2Result>
export function z3Version(): string
export function bayleafVersion(): string
