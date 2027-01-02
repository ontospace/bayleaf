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

export type BayleafRangeSpan = BayleafSpan & { end_line: number; end_column: number }
export type BayleafDiagnostic = {
  severity: "error" | "warning" | "info"
  message: string
  span: BayleafRangeSpan | null
  related: { span: BayleafRangeSpan | null; message: string }[]
}
export type BayleafFactsTree =
  | { kind: "bool"; value: boolean }
  /** `value` is the literal as written, such as `0x1F`, `1_000` or `1.5`. */
  | { kind: "int" | "real"; value: string }
  | { kind: "not" | "neg"; operand: BayleafFactsTree }
  | { kind: "binary"; op: string; left: BayleafFactsTree; right: BayleafFactsTree }
  /** A chain such as `0 <= x < y`. */
  | { kind: "chain"; first: BayleafFactsTree; rest: { op: string; operand: BayleafFactsTree }[] }
  /** Each other expression, such as a name, a call or a quantifier. */
  | { kind: "term"; text: string }
export type BayleafFactsExpression = {
  /** The tokens of the expression, without comments and with uniform spaces. */
  text: string
  span: BayleafRangeSpan
  /** The value of `true` or `false`, also with parentheses or `!`. `null` for all others. */
  literal: boolean | null
  /** The logical, relational and arithmetic operators, without parentheses. */
  tree: BayleafFactsTree
}
export type BayleafFactsAttribute = {
  name: string
  /** Whether the attribute has the form `@Name`. */
  at: boolean
  args: BayleafFactsExpression[]
  /** The full name of the innermost enclosing declaration. */
  member: string | null
  span: BayleafRangeSpan
}
export type BayleafFactsMember = {
  name: string
  kind:
    | "method" | "lemma" | "constructor" | "least lemma" | "greatest lemma" | "twostate lemma"
    | "function" | "predicate" | "least predicate" | "greatest predicate" | "twostate function" | "twostate predicate"
    | "iterator"
  span: BayleafRangeSpan
  has_body: boolean
  attributes: BayleafFactsAttribute[]
  requires: BayleafFactsExpression[]
  ensures: BayleafFactsExpression[]
  decreases: BayleafFactsExpression[]
}
export type BayleafProgramFacts = {
  ok: true
  diagnostics: BayleafDiagnostic[]
  members: BayleafFactsMember[]
  /** Each `assert`, `assume` and `expect`, also in expressions, after `:-`, and for `:| assume`. */
  statements: { kind: "assert" | "assume" | "expect"; member: string | null; span: BayleafRangeSpan; expression: BayleafFactsExpression }[]
  loops: { member: string | null; span: BayleafRangeSpan; has_body: boolean; invariants: BayleafFactsExpression[]; decreases: BayleafFactsExpression[] }[]
  blocks: { kind: "forall" | "opaque"; member: string | null; span: BayleafRangeSpan; has_body: boolean; ensures: BayleafFactsExpression[] }[]
  /** All attributes in the source, also those of the members. */
  attributes: BayleafFactsAttribute[]
}
/** Exclusive end, in JavaScript UTF-16 code units. */
export type SourceRange = {
  kind: "line-comment" | "block-comment" | "string" | "verbatim-string" | "char"
  start: number
  end: number
}
/** Lex comments and literal ranges, including in incomplete source fragments. */
export function sourceRanges(source: string): SourceRange[]

/** A source with errors has diagnostics and no facts. */
export type BayleafProgramFactsResult = BayleafProgramFacts | { ok: false; diagnostics: BayleafDiagnostic[] }

export function isNativeAddonAvailable(): boolean
/**
 * Parse a source and describe it. Does not resolve names or read included files. Like `z3Version`,
 * this throws if the native addon is not on disk yet.
 */
export function programFacts(
  source: string,
  filename?: string,
  opts?: Pick<VerifyDafnyOptions, "unicodeChar">
): BayleafProgramFactsResult
export function verifyDafny(source: string, opts?: VerifyDafnyOptions): Promise<VerifyDafnyResult>
export function solveSmt2(smt2: string, opts?: SolveSmt2Options): Promise<SolveSmt2Result>
export function z3Version(): string
export function bayleafVersion(): string
