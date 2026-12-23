import type {
  Counterexample,
  JsonLogReport,
  MemberOutcome,
  PlaygroundOptions,
  RichDiagnostic,
  SessionCompileResult,
  DafnySymbol,
  VirtualFile,
} from "../types"

type BayleafWasmExports = {
  default: (init?: { module_or_path?: string | URL } | string | URL) => Promise<unknown>
  version: () => string
  format_dafny: (source: string) => string
  analyze_project: (filesJson: string, entryFile: string, optsJson: string) => string
  compile_project_to_boogie: (filesJson: string, entryFile: string, optsJson: string) => string
  compile_project_to_vcs_session: (filesJson: string, entryFile: string, optsJson: string) => string
  format_counterexample: (modelSmt2: string) => string
  finalize_report: (compiledFile: string, verdictsTsv: string) => string
}

let modulePromise: Promise<BayleafWasmExports> | null = null

export function loadBayleafCore(): Promise<BayleafWasmExports> {
  if (!modulePromise) {
    modulePromise = (async () => {
      const url = `${import.meta.env.BASE_URL}wasm/core/bayleaf_wasm.js`
      const mod = (await import(/* @vite-ignore */ url)) as BayleafWasmExports
      await mod.default({ module_or_path: `${import.meta.env.BASE_URL}wasm/core/bayleaf_wasm_bg.wasm` })
      return mod
    })().catch((err) => {
      modulePromise = null
      throw err
    })
  }
  return modulePromise
}

function toWasmOptsJson(opts: PlaygroundOptions, memberPrefixes?: string[]): string {
  const payload: Record<string, unknown> = {
    allow_warnings: opts.allowWarnings,
    unicode_char: opts.unicodeChar,
    standard_libraries: opts.standardLibraries,
    timeout_secs: opts.timeoutSecs,
    rlimit: opts.rlimit,
    disable_nonlinear_arithmetic: opts.disableNonlinearArithmetic,
    verify_included_files: opts.verifyIncludedFiles,
  }
  if (opts.randomSeed !== null && Number.isFinite(opts.randomSeed) && opts.randomSeed >= 0) {
    payload.random_seed = Math.floor(opts.randomSeed)
  }
  if (memberPrefixes && memberPrefixes.length > 0) {
    payload.member_prefixes = memberPrefixes
  }
  return JSON.stringify(payload)
}

export async function getBayleafVersion(): Promise<string> {
  const wasm = await loadBayleafCore()
  return wasm.version()
}

export async function formatDafnySource(source: string): Promise<{
  ok: boolean
  formatted: string
  diagnostics: RichDiagnostic[]
}> {
  const wasm = await loadBayleafCore()
  return JSON.parse(wasm.format_dafny(source))
}

export async function analyzeProject(
  files: VirtualFile[],
  entryFile: string,
  opts: PlaygroundOptions
): Promise<{
  ok: boolean
  diagnostics: RichDiagnostic[]
  symbols: DafnySymbol[]
}> {
  const wasm = await loadBayleafCore()
  return JSON.parse(wasm.analyze_project(JSON.stringify(files), entryFile, toWasmOptsJson(opts)))
}

export async function compileProjectToBoogie(
  files: VirtualFile[],
  entryFile: string,
  opts: PlaygroundOptions
): Promise<{
  ok: boolean
  diagnostics: RichDiagnostic[]
  boogie: string
}> {
  const wasm = await loadBayleafCore()
  return JSON.parse(
    wasm.compile_project_to_boogie(JSON.stringify(files), entryFile, toWasmOptsJson(opts))
  )
}

export async function compileProjectToVcsSession(
  files: VirtualFile[],
  entryFile: string,
  opts: PlaygroundOptions,
  memberPrefixes?: string[]
): Promise<SessionCompileResult> {
  const wasm = await loadBayleafCore()
  return JSON.parse(
    wasm.compile_project_to_vcs_session(
      JSON.stringify(files),
      entryFile,
      toWasmOptsJson(opts, memberPrefixes)
    )
  )
}

export async function formatCounterexample(modelSmt2: string): Promise<Counterexample> {
  const wasm = await loadBayleafCore()
  return JSON.parse(wasm.format_counterexample(modelSmt2))
}

export type VerdictInput = {
  member: string
  kind: string
  outcome: MemberOutcome
  durationMicros: number
  resourceCount: number
  message: string
  counterexampleRaw: string
  line: number
  column: number
}

export async function finalizeJsonReport(
  compiledFile: string,
  verdicts: VerdictInput[]
): Promise<JsonLogReport> {
  const wasm = await loadBayleafCore()
  const tsv = verdicts
    .map((v) => {
      const ce = v.counterexampleRaw.replaceAll("\t", " ").replaceAll("\n", "\\n")
      const msg = v.message.replaceAll("\t", " ").replaceAll("\n", " ")
      return [
        v.member,
        v.kind,
        v.outcome,
        String(Math.round(v.durationMicros)),
        String(Math.round(v.resourceCount)),
        msg,
        ce,
        String(v.line),
        String(v.column),
      ].join("\t")
    })
    .join("\n")
  return JSON.parse(wasm.finalize_report(compiledFile, tsv))
}
