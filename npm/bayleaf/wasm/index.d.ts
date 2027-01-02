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
export type WasmSessionHeader<Diagnostic> = {
  ok: boolean
  diagnostics: Diagnostic[]
  shared_preamble: string
  vc_count: number
  batch_count: number
}
export type WasmSessionItems<Vc> = { vcs: Vc[]; batches: WasmSessionBatch[] }
export type WasmSessionStatus<Diagnostic> = { ok: boolean; diagnostics: Diagnostic[]; complete: boolean }
export declare function compileToVcsSessionParts(
  source: string,
  filename: string,
  timeoutSecs: number,
  memberPrefixes: string[],
  onPart: (part: WasmSessionHeader<WasmDiagnostic> | WasmSessionItems<WasmSessionVc>) => void
): WasmSessionStatus<WasmDiagnostic>
export declare function finalizeReport(filename: string, verdicts: WasmVerdictInput[]): WasmJsonReport
export type WasmRangeSpan = { file: string; line: number; column: number; end_line: number; end_column: number }
export type WasmRichDiagnostic = {
  severity: "error" | "warning" | "info"
  message: string
  span: WasmRangeSpan | null
  related: { span: WasmRangeSpan | null; message: string }[]
}
export type WasmSymbol = {
  name: string
  full_name: string
  kind: "module" | "datatype" | "class" | "trait" | "newtype" | "const" | "function" | "predicate" | "method" | "lemma"
  detail: string
  span: WasmRangeSpan | null
  verifiable: boolean
}
export type WasmVirtualFile = { path: string; content: string }
export type WasmProjectOptions = {
  allow_warnings?: boolean
  unicode_char?: boolean
  standard_libraries?: boolean
  timeout_secs?: number
  rlimit?: number
  arithmetic_solver?: 6
  random_seed?: number
  disable_nonlinear_arithmetic?: boolean
  verify_included_files?: boolean
  member_prefixes?: string[]
}
export type WasmRichSessionVc = {
  index: number
  name: string
  member: string
  kind: string
  span: WasmRangeSpan | null
  uses_shared: boolean
  proved_by_fast_path: boolean
  fast_path_steps: number
  smt2: string
  flag_names: string[]
  assertions: {
    id: number
    span: WasmRangeSpan | null
    message: string
    related: WasmRangeSpan | null
    related_message: string | null
  }[]
}
export type WasmRichSessionCompileResult = {
  ok: boolean
  diagnostics: WasmRichDiagnostic[]
  shared_preamble: string
  vcs: WasmRichSessionVc[]
  batches: WasmSessionBatch[]
}
export declare function compileProjectToVcsSessionParts(
  files: WasmVirtualFile[],
  entryFile: string,
  opts: WasmProjectOptions,
  onPart: (part: WasmSessionHeader<WasmRichDiagnostic> | WasmSessionItems<WasmRichSessionVc>) => void
): WasmSessionStatus<WasmRichDiagnostic>
export type WasmCounterexample = { raw: string; bindings: { name: string; value: string }[] }

export declare function formatDafny(source: string): {
  ok: boolean
  formatted: string
  diagnostics: WasmRichDiagnostic[]
}
export declare function analyzeProject(
  files: WasmVirtualFile[],
  entryFile?: string,
  opts?: WasmProjectOptions
): { ok: boolean; diagnostics: WasmRichDiagnostic[]; symbols: WasmSymbol[] }
export type WasmFactsTree =
  | { kind: "bool"; value: boolean }
  /** `value` is the literal as written, such as `0x1F`, `1_000` or `1.5`. */
  | { kind: "int" | "real"; value: string }
  | { kind: "not" | "neg"; operand: WasmFactsTree }
  | { kind: "binary"; op: string; left: WasmFactsTree; right: WasmFactsTree }
  /** A chain such as `0 <= x < y`. */
  | { kind: "chain"; first: WasmFactsTree; rest: { op: string; operand: WasmFactsTree }[] }
  /** Each other expression, such as a name, a call or a quantifier. */
  | { kind: "term"; text: string }
export type WasmFactsExpression = {
  /** The tokens of the expression, without comments and with uniform spaces. */
  text: string
  span: WasmRangeSpan
  /** The value of `true` or `false`, also with parentheses or `!`. `null` for all others. */
  literal: boolean | null
  /** The logical, relational and arithmetic operators, without parentheses. */
  tree: WasmFactsTree
}
export type WasmFactsAttribute = {
  name: string
  /** Whether the attribute has the form `@Name`. */
  at: boolean
  args: WasmFactsExpression[]
  /** The full name of the innermost enclosing declaration. */
  member: string | null
  span: WasmRangeSpan
}
export type WasmFactsMember = {
  name: string
  kind:
    | "method" | "lemma" | "constructor" | "least lemma" | "greatest lemma" | "twostate lemma"
    | "function" | "predicate" | "least predicate" | "greatest predicate" | "twostate function" | "twostate predicate"
    | "iterator"
  span: WasmRangeSpan
  has_body: boolean
  attributes: WasmFactsAttribute[]
  requires: WasmFactsExpression[]
  ensures: WasmFactsExpression[]
  decreases: WasmFactsExpression[]
}
export type WasmProgramFacts = {
  ok: true
  diagnostics: WasmRichDiagnostic[]
  members: WasmFactsMember[]
  /** Each `assert`, `assume` and `expect`, also in expressions, after `:-`, and for `:| assume`. */
  statements: { kind: "assert" | "assume" | "expect"; member: string | null; span: WasmRangeSpan; expression: WasmFactsExpression }[]
  loops: { member: string | null; span: WasmRangeSpan; has_body: boolean; invariants: WasmFactsExpression[]; decreases: WasmFactsExpression[] }[]
  blocks: { kind: "forall" | "opaque"; member: string | null; span: WasmRangeSpan; has_body: boolean; ensures: WasmFactsExpression[] }[]
  /** All attributes in the source, also those of the members. */
  attributes: WasmFactsAttribute[]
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
export type WasmProgramFactsResult = WasmProgramFacts | { ok: false; diagnostics: WasmRichDiagnostic[] }

/** Parse a source and describe it. Does not resolve names or read included files. */
export declare function programFacts(
  source: string,
  filename?: string,
  opts?: Pick<WasmProjectOptions, "unicode_char">
): WasmProgramFactsResult
export declare function compileProjectToBoogie(
  files: WasmVirtualFile[],
  entryFile?: string,
  opts?: WasmProjectOptions
): { ok: boolean; diagnostics: WasmRichDiagnostic[]; boogie: string }
export declare function compileProjectToVcsSession(
  files: WasmVirtualFile[],
  entryFile?: string,
  opts?: WasmProjectOptions
): WasmRichSessionCompileResult
export declare function formatCounterexample(modelSmt2: string): WasmCounterexample
export declare function verifyDafnyWasm(
  source: string,
  filename: string,
  solver: WasmSmtSolver,
  opts?: { extractCounterexample?: boolean; rlimit?: number; timeoutSecs?: number }
): Promise<{ ok: boolean; diagnostics: WasmDiagnostic[]; report: WasmJsonReport }>
