export type VirtualFile = {
  path: string
  content: string
}

export type RangeSpan = {
  file: string
  line: number
  column: number
  end_line: number
  end_column: number
}

export type RichDiagnostic = {
  severity: "error" | "warning" | "info"
  message: string
  span: RangeSpan | null
  related: { span: RangeSpan | null; message: string }[]
}

export type SymbolKind =
  | "module"
  | "datatype"
  | "class"
  | "trait"
  | "newtype"
  | "const"
  | "function"
  | "predicate"
  | "method"
  | "lemma"

export type DafnySymbol = {
  name: string
  full_name: string
  kind: SymbolKind
  detail: string
  span: RangeSpan | null
  verifiable: boolean
}

export type PlaygroundOptions = {
  allowWarnings: boolean
  unicodeChar: boolean
  standardLibraries: boolean
  timeoutSecs: number
  rlimit: number
  randomSeed: number | null
  disableNonlinearArithmetic: boolean
  verifyIncludedFiles: boolean
}

export const DEFAULT_OPTIONS: PlaygroundOptions = {
  allowWarnings: false,
  unicodeChar: true,
  standardLibraries: false,
  timeoutSecs: 10,
  rlimit: 0,
  randomSeed: null,
  disableNonlinearArithmetic: false,
  verifyIncludedFiles: false,
}

export type SessionAssertion = {
  id: number
  span: RangeSpan | null
  message: string
  related: RangeSpan | null
  related_message: string | null
}

export type SessionVc = {
  index: number
  name: string
  member: string
  kind: string
  span: RangeSpan | null
  uses_shared: boolean
  proved_by_fast_path: boolean
  fast_path_steps: number
  smt2: string
  flag_names: string[]
  assertions: SessionAssertion[]
}

export type SessionBatch = {
  vc_indices: number[]
  uses_shared: boolean
  smt2: string
}

export type SessionCompileResult = {
  ok: boolean
  diagnostics: RichDiagnostic[]
  shared_preamble: string
  vcs: SessionVc[]
  batches: SessionBatch[]
}

export type CounterexampleBinding = {
  name: string
  value: string
}

export type Counterexample = {
  raw: string
  bindings: CounterexampleBinding[]
}

export type MemberOutcome = "Correct" | "Errors" | "TimedOut" | "OutOfResource" | "Inconclusive"

export type SolverPath = "fast-path" | "z3" | "z3-batch" | "unavailable"

export type VcVerificationState = {
  vcIndex: number
  member: string
  kind: string
  name: string
  span: RangeSpan | null
  status: "queued" | "solving" | MemberOutcome
  solverPath: SolverPath
  fastPathSteps: number
  durationMs: number
  resourceCount: number
  failingAssertions: SessionAssertion[]
  counterexample: Counterexample | null
  errorDetail: string | null
}

export type JsonLogReport = {
  version: 1
  members: {
    name: string
    kind: string
    outcome: MemberOutcome
    span: { file: string; line: number; column: number } | null
    duration_micros: number
    resource_count: number
    assertions: {
      file: string
      line: number
      column: number
      message: string
      failed: boolean
      related: { file: string; line: number; column: number } | null
      related_message: string | null
    }[]
    counterexample: Counterexample | null
  }[]
}

export type CodegenTarget = "rs" | "js" | "py" | "go" | "cs" | "java"

export type TranslateResult = {
  ok: boolean
  diagnostics: RichDiagnostic[]
  error: string | null
  entry_file: string
  files: { path: string; content: string }[]
}

export type RightTab = "verify" | "problems" | "run" | "translate" | "boogie" | "smt2" | "json"

export type PlaygroundExample = {
  id: string
  title: string
  description: string
  badge: string
  files: VirtualFile[]
  activeFile: string
  options?: Partial<PlaygroundOptions>
  defaultTab?: RightTab
}
