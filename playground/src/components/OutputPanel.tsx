import {
  AlertCircle,
  AlertTriangle,
  Check,
  CheckCircle2,
  Clock,
  Copy,
  FileCode,
  FlaskConical,
  Loader2,
  Play,
  RotateCw,
  Sparkles,
  Trash2,
  XCircle,
  Zap,
} from "lucide-react"
import { useMemo, useState } from "react"
import {
  languageForBoogie,
  languageForJson,
  languageForSmt2,
  languageForTarget,
} from "../editor/target-lang"
import { PLAYGROUND_EXAMPLES } from "../examples"
import type {
  CodegenTarget,
  JsonLogReport,
  PlaygroundExample,
  RichDiagnostic,
  RightTab,
  SessionCompileResult,
  TranslateResult,
  VcVerificationState,
} from "../types"
import { CodeViewer } from "./CodeViewer"
import { ActionCopyDownload } from "./Toolbar"

const TARGETS: { id: CodegenTarget; label: string; ext: string }[] = [
  { id: "rs", label: "Rust", ext: "rs" },
  { id: "js", label: "JavaScript", ext: "js" },
  { id: "py", label: "Python", ext: "py" },
  { id: "go", label: "Go", ext: "go" },
  { id: "cs", label: "C#", ext: "cs" },
  { id: "java", label: "Java", ext: "java" },
]

const QUICK_START_IDS = ["binary-search", "fast-path", "counterexample", "runnable-tests"]

function formatRlimit(count: number): string {
  if (count >= 1_000_000) return `${(count / 1_000_000).toFixed(1)}M`
  if (count >= 1_000) return `${(count / 1_000).toFixed(1)}k`
  return String(count)
}

type OutputPanelProps = {
  activeTab: RightTab
  onSelectTab: (tab: RightTab) => void
  dark: boolean
  isVerifying: boolean
  verifyError: string | null
  z3Supported: boolean
  diagnostics: RichDiagnostic[]
  vcStates: VcVerificationState[]
  session: SessionCompileResult | null
  verifyElapsedMs: number | null
  boogie: string
  boogieError: string | null
  jsonReport: JsonLogReport | null
  translateTarget: CodegenTarget
  onSelectTarget: (target: CodegenTarget) => void
  translateResult: TranslateResult | null
  isTranslating: boolean
  runOutput: string
  runStderr: string
  runStatus: string | null
  isRunning: boolean
  activeFilterMember: string | null
  smtSelection: string
  onSelectSmt: (sel: string) => void
  onVerify: () => void
  onSelectExample: (example: PlaygroundExample) => void
  onClearFilterMember: () => void
  onVerifyMember: (member: string) => void
  onRunMain: () => void
  onRunTests: () => void
  onClearRun: () => void
  onJump: (file: string, line: number, column: number) => void
}

export function OutputPanel({
  activeTab,
  onSelectTab,
  dark,
  isVerifying,
  verifyError,
  z3Supported,
  diagnostics,
  vcStates,
  session,
  verifyElapsedMs,
  boogie,
  boogieError,
  jsonReport,
  translateTarget,
  onSelectTarget,
  translateResult,
  isTranslating,
  runOutput,
  runStderr,
  runStatus,
  isRunning,
  activeFilterMember,
  smtSelection,
  onSelectSmt,
  onVerify,
  onSelectExample,
  onClearFilterMember,
  onVerifyMember,
  onRunMain,
  onRunTests,
  onClearRun,
  onJump,
}: OutputPanelProps) {
  const [diagFilter, setDiagFilter] = useState<"all" | "error" | "warning">("all")
  const [expandedModels, setExpandedModels] = useState<Set<number>>(new Set())
  const [copiedRun, setCopiedRun] = useState(false)

  const summary = useMemo(() => {
    let correct = 0
    let fastPath = 0
    let errors = 0
    let inconclusive = 0
    let pending = 0
    for (const v of vcStates) {
      if (v.status === "Correct") {
        correct += 1
        if (v.solverPath === "fast-path") fastPath += 1
      } else if (v.status === "Errors") {
        errors += 1
      } else if (v.status === "queued" || v.status === "solving") {
        pending += 1
      } else {
        inconclusive += 1
      }
    }
    const total = vcStates.length
    const done = total - pending
    const progressPct = total > 0 ? Math.round((done / total) * 100) : 0
    return {
      correct,
      fastPath,
      z3Count: correct - fastPath,
      errors,
      inconclusive,
      pending,
      done,
      total,
      progressPct,
    }
  }, [vcStates])

  const filteredDiags = useMemo(
    () => diagnostics.filter((d) => (diagFilter === "all" ? true : d.severity === diagFilter)),
    [diagnostics, diagFilter]
  )

  const quickExamples = useMemo(
    () => PLAYGROUND_EXAMPLES.filter((ex) => QUICK_START_IDS.includes(ex.id)),
    []
  )

  const smtText = useMemo(() => {
    if (!session) return ""
    if (smtSelection === "preamble") return session.shared_preamble || "; (no shared preamble)"
    if (smtSelection.startsWith("batch:")) {
      const idx = Number(smtSelection.slice(6))
      return session.batches[idx]?.smt2 ?? ""
    }
    if (smtSelection.startsWith("vc:")) {
      const idx = Number(smtSelection.slice(3))
      return session.vcs[idx]?.smt2 ?? ""
    }
    return session.shared_preamble
  }, [session, smtSelection])

  const tabs: { id: RightTab; label: string; count?: number; tone?: "err" | "ok" }[] = [
    {
      id: "verify",
      label: "Verify",
      count: vcStates.length > 0 ? vcStates.length : undefined,
      tone:
        summary.errors > 0
          ? "err"
          : summary.correct > 0 && summary.pending === 0
            ? "ok"
            : undefined,
    },
    {
      id: "problems",
      label: "Problems",
      count: diagnostics.length > 0 ? diagnostics.length : undefined,
      tone: diagnostics.some((d) => d.severity === "error") ? "err" : undefined,
    },
    { id: "run", label: "Run" },
    { id: "translate", label: "Translate" },
    { id: "boogie", label: "Boogie IR" },
    { id: "smt2", label: "SMT-LIB2" },
    { id: "json", label: "JSON Log" },
  ]

  const toggleRawModel = (vcIndex: number) => {
    setExpandedModels((prev) => {
      const next = new Set(prev)
      if (next.has(vcIndex)) next.delete(vcIndex)
      else next.add(vcIndex)
      return next
    })
  }

  return (
    <div className="flex h-full min-h-0 flex-col bg-white dark:bg-stone-950">
      <div className="flex items-center gap-0.5 overflow-x-auto border-b border-stone-200 bg-stone-50 px-2 pt-1.5 dark:border-stone-800 dark:bg-stone-900/70">
        {tabs.map((tab) => {
          const active = tab.id === activeTab
          return (
            <button
              key={tab.id}
              type="button"
              onClick={() => onSelectTab(tab.id)}
              className={`inline-flex shrink-0 cursor-pointer items-center gap-1.5 rounded-t-md border-b-2 px-2.5 py-1.5 text-xs font-medium transition-colors ${
                active
                  ? "border-emerald-600 bg-white text-stone-900 dark:bg-stone-950 dark:text-stone-100"
                  : "border-transparent text-stone-600 hover:bg-stone-100/80 hover:text-stone-900 dark:text-stone-400 dark:hover:bg-stone-800/60 dark:hover:text-stone-200"
              }`}
            >
              <span>{tab.label}</span>
              {tab.count !== undefined && (
                <span
                  className={`rounded-full px-1.5 py-0.2 text-[10px] font-semibold ${
                    tab.tone === "err"
                      ? "bg-rose-100 text-rose-700 dark:bg-rose-950 dark:text-rose-300"
                      : tab.tone === "ok"
                        ? "bg-emerald-100 text-emerald-700 dark:bg-emerald-950 dark:text-emerald-300"
                        : "bg-stone-200 text-stone-700 dark:bg-stone-800 dark:text-stone-300"
                  }`}
                >
                  {tab.count}
                </span>
              )}
            </button>
          )
        })}
      </div>

      <div className="min-h-0 flex-1 overflow-auto">
        {activeTab === "verify" && (
          <div className="space-y-3 p-3">
            {!z3Supported && (
              <div className="rounded-lg border border-amber-300 bg-amber-50 p-2.5 text-xs text-amber-900 dark:border-amber-800 dark:bg-amber-950/50 dark:text-amber-200">
                Cross-origin isolation (`SharedArrayBuffer`) is not active yet, so Z3 WASM is
                unavailable. Pure-Rust fast-path proofs, resolve, format, Boogie/SMT-LIB2,
                Translate, and JS Run still work. Reload the page to activate `coi-serviceworker`.
              </div>
            )}

            {verifyError && (
              <div className="rounded-lg border border-rose-300 bg-rose-50 p-2.5 text-xs text-rose-800 dark:border-rose-800 dark:bg-rose-950/50 dark:text-rose-200">
                {verifyError}
              </div>
            )}

            {activeFilterMember && (
              <div className="flex items-center justify-between gap-2 rounded-lg border border-sky-200 bg-sky-50 px-3 py-1.5 text-xs text-sky-900 dark:border-sky-900 dark:bg-sky-950/40 dark:text-sky-200">
                <span>
                  Filtered to <code className="font-mono font-semibold">{activeFilterMember}</code>
                </span>
                <button
                  type="button"
                  onClick={onClearFilterMember}
                  className="cursor-pointer rounded border border-sky-300 bg-white px-2 py-0.5 text-[11px] font-medium text-sky-800 transition hover:bg-sky-100 dark:border-sky-800 dark:bg-sky-950 dark:text-sky-200 dark:hover:bg-sky-900"
                >
                  Verify all
                </button>
              </div>
            )}

            {vcStates.length > 0 && (
              <div className="overflow-hidden rounded-lg border border-stone-200 bg-stone-50 dark:border-stone-800 dark:bg-stone-900">
                <div className="flex flex-wrap items-center justify-between gap-2 px-3 py-2 text-xs">
                  <div className="flex flex-wrap items-center gap-2 font-medium">
                    <span className="text-emerald-700 dark:text-emerald-400">
                      {summary.correct} verified
                    </span>
                    {summary.fastPath > 0 && (
                      <span className="inline-flex items-center gap-1 rounded bg-emerald-100 px-1.5 py-0.5 text-[10px] text-emerald-800 dark:bg-emerald-950 dark:text-emerald-300">
                        <Zap className="h-3 w-3" />
                        {summary.fastPath} fast-path
                      </span>
                    )}
                    {summary.z3Count > 0 && (
                      <span className="rounded bg-sky-100 px-1.5 py-0.5 text-[10px] text-sky-800 dark:bg-sky-950 dark:text-sky-300">
                        {summary.z3Count} Z3
                      </span>
                    )}
                    {summary.errors > 0 && (
                      <span className="text-rose-600 dark:text-rose-400">
                        {summary.errors} failed
                      </span>
                    )}
                    {summary.inconclusive > 0 && (
                      <span className="text-amber-600 dark:text-amber-400">
                        {summary.inconclusive} inconclusive
                      </span>
                    )}
                    {summary.pending > 0 && (
                      <span className="inline-flex items-center gap-1 text-stone-500">
                        <Loader2 className="h-3 w-3 animate-spin" />
                        {summary.done}/{summary.total}
                      </span>
                    )}
                  </div>
                  {verifyElapsedMs !== null && !isVerifying && (
                    <span className="font-mono text-[11px] text-stone-500">
                      {verifyElapsedMs.toFixed(0)} ms
                    </span>
                  )}
                </div>
                {isVerifying && summary.total > 0 && (
                  <div className="h-1 w-full bg-stone-200 dark:bg-stone-800">
                    <div
                      className="h-full bg-emerald-500 transition-all duration-200"
                      style={{ width: `${Math.max(8, summary.progressPct)}%` }}
                    />
                  </div>
                )}
              </div>
            )}

            {vcStates.length === 0 && !verifyError && (
              <div className="mx-auto flex max-w-md flex-col items-center gap-4 py-10 text-center">
                <div className="space-y-1.5">
                  <div className="mx-auto flex h-10 w-10 items-center justify-center rounded-xl bg-emerald-100 text-emerald-700 dark:bg-emerald-950 dark:text-emerald-300">
                    <Sparkles className="h-5 w-5" />
                  </div>
                  <h2 className="text-sm font-semibold text-stone-900 dark:text-stone-100">
                    Ready to verify
                  </h2>
                  <p className="text-xs text-stone-500 dark:text-stone-400">
                    Simple proofs discharge in pure Rust via <code>bayleaf-prover</code>; remaining
                    VCs run in Z3 WASM.
                  </p>
                </div>

                <button
                  type="button"
                  onClick={onVerify}
                  className="inline-flex cursor-pointer items-center gap-2 rounded-md bg-emerald-600 px-4 py-2 text-xs font-semibold text-white shadow-sm transition hover:bg-emerald-500 active:scale-[0.98]"
                >
                  <Sparkles className="h-3.5 w-3.5" />
                  Verify Program
                  <kbd className="rounded bg-emerald-700/80 px-1.5 py-0.5 font-mono text-[10px] font-normal text-emerald-50">
                    ⌘/Ctrl+Enter
                  </kbd>
                </button>

                <div className="w-full space-y-2 border-t border-stone-200 pt-4 text-left dark:border-stone-800">
                  <div className="text-[10px] font-semibold uppercase tracking-wider text-stone-400">
                    Quick-load an example
                  </div>
                  <div className="grid grid-cols-2 gap-1.5">
                    {quickExamples.map((ex) => (
                      <button
                        key={ex.id}
                        type="button"
                        onClick={() => onSelectExample(ex)}
                        className="cursor-pointer rounded-md border border-stone-200 bg-stone-50 px-2.5 py-2 text-left transition hover:border-emerald-400 hover:bg-white dark:border-stone-800 dark:bg-stone-900/60 dark:hover:border-emerald-700 dark:hover:bg-stone-900"
                      >
                        <div className="truncate text-xs font-medium text-stone-900 dark:text-stone-100">
                          {ex.title}
                        </div>
                        <div className="text-[10px] text-stone-500 dark:text-stone-400">
                          {ex.badge}
                        </div>
                      </button>
                    ))}
                  </div>
                </div>
              </div>
            )}

            <div className="space-y-2">
              {vcStates.map((vc) => {
                const isExpanded = expandedModels.has(vc.vcIndex)
                return (
                  <div
                    key={vc.vcIndex}
                    className={`rounded-lg border p-2.5 text-xs transition-colors ${
                      vc.status === "Errors"
                        ? "border-rose-300 bg-rose-50/40 hover:border-rose-400 dark:border-rose-900 dark:bg-rose-950/20 dark:hover:border-rose-800"
                        : vc.status === "Correct"
                          ? "border-stone-200 bg-white hover:border-stone-300 dark:border-stone-800 dark:bg-stone-900/40 dark:hover:border-stone-700"
                          : vc.status === "TimedOut" || vc.status === "OutOfResource"
                            ? "border-amber-300 bg-amber-50/40 hover:border-amber-400 dark:border-amber-900 dark:bg-amber-950/20 dark:hover:border-amber-800"
                            : "border-stone-200 bg-stone-50/40 hover:border-stone-300 dark:border-stone-800 dark:bg-stone-900/20 dark:hover:border-stone-700"
                    }`}
                  >
                    <div className="flex flex-wrap items-center justify-between gap-2">
                      <button
                        type="button"
                        onClick={() =>
                          vc.span && onJump(vc.span.file, vc.span.line, vc.span.column)
                        }
                        title="Jump to declaration"
                        className="flex min-w-0 cursor-pointer items-center gap-1.5 text-left font-mono text-xs font-semibold hover:underline"
                      >
                        {vc.status === "Correct" && vc.solverPath === "fast-path" && (
                          <Zap className="h-3.5 w-3.5 shrink-0 text-emerald-500" />
                        )}
                        {vc.status === "Correct" && vc.solverPath !== "fast-path" && (
                          <CheckCircle2 className="h-3.5 w-3.5 shrink-0 text-emerald-600" />
                        )}
                        {vc.status === "Errors" && (
                          <XCircle className="h-3.5 w-3.5 shrink-0 text-rose-600" />
                        )}
                        {(vc.status === "TimedOut" ||
                          vc.status === "OutOfResource" ||
                          vc.status === "Inconclusive") && (
                          <Clock className="h-3.5 w-3.5 shrink-0 text-amber-500" />
                        )}
                        {(vc.status === "queued" || vc.status === "solving") && (
                          <Loader2
                            className={`h-3.5 w-3.5 shrink-0 text-sky-500 ${
                              vc.status === "solving" ? "animate-spin" : "opacity-50"
                            }`}
                          />
                        )}
                        <span className="truncate">{vc.member}</span>
                        <span className="font-sans text-[10px] font-normal text-stone-500">
                          ({vc.kind})
                        </span>
                      </button>

                      <div className="flex flex-wrap items-center gap-1.5">
                        {vc.solverPath === "fast-path" && (
                          <span className="rounded bg-emerald-100 px-1.5 py-0.5 text-[10px] font-medium text-emerald-800 dark:bg-emerald-950 dark:text-emerald-300">
                            Rust Fast-Path ({vc.fastPathSteps} steps)
                          </span>
                        )}
                        {vc.solverPath === "z3-batch" && (
                          <span className="rounded bg-sky-100 px-1.5 py-0.5 text-[10px] font-medium text-sky-800 dark:bg-sky-950 dark:text-sky-300">
                            Z3 Batch
                          </span>
                        )}
                        {vc.solverPath === "z3" &&
                          vc.status !== "queued" &&
                          vc.status !== "solving" && (
                            <span className="rounded bg-stone-100 px-1.5 py-0.5 text-[10px] font-medium text-stone-700 dark:bg-stone-800 dark:text-stone-300">
                              Z3 WASM
                            </span>
                          )}
                        {vc.resourceCount > 0 && (
                          <span className="rounded bg-stone-100 px-1.5 py-0.5 font-mono text-[10px] text-stone-500 dark:bg-stone-800 dark:text-stone-400">
                            {formatRlimit(vc.resourceCount)} rlimit
                          </span>
                        )}
                        {vc.durationMs > 0 && (
                          <span className="font-mono text-[10px] text-stone-500">
                            {vc.durationMs.toFixed(0)}ms
                          </span>
                        )}
                        <button
                          type="button"
                          onClick={() => {
                            onSelectSmt(`vc:${vc.vcIndex}`)
                            onSelectTab("smt2")
                          }}
                          title="Inspect SMT-LIB2 query for this VC"
                          className="inline-flex cursor-pointer items-center gap-1 rounded border border-stone-200 px-1.5 py-0.5 text-[10px] font-medium text-stone-600 transition hover:border-stone-300 hover:bg-stone-100 hover:text-stone-900 dark:border-stone-700 dark:text-stone-400 dark:hover:bg-stone-800 dark:hover:text-stone-100"
                        >
                          <FileCode className="h-2.5 w-2.5" />
                          Inspect SMT
                        </button>
                        <button
                          type="button"
                          onClick={() => onVerifyMember(vc.member)}
                          title={`Re-verify ${vc.member}`}
                          className="inline-flex cursor-pointer items-center gap-1 rounded border border-stone-200 px-1.5 py-0.5 text-[10px] font-medium text-stone-600 transition hover:border-emerald-400 hover:bg-emerald-50 hover:text-emerald-700 dark:border-stone-700 dark:text-stone-400 dark:hover:border-emerald-800 dark:hover:bg-emerald-950/50 dark:hover:text-emerald-300"
                        >
                          <RotateCw className="h-2.5 w-2.5" />
                          Re-verify
                        </button>
                      </div>
                    </div>

                    {vc.errorDetail && (
                      <div className="mt-1.5 rounded bg-stone-100 p-2 font-mono text-[11px] text-rose-700 dark:bg-stone-900 dark:text-rose-300">
                        {vc.errorDetail}
                      </div>
                    )}

                    {vc.failingAssertions.length > 0 && (
                      <ul className="mt-2 space-y-1.5 border-t border-rose-200/70 pt-2 dark:border-rose-900/60">
                        {vc.failingAssertions.map((a, idx) => (
                          <li key={`${a.id}-${idx}`} className="space-y-0.5">
                            <button
                              type="button"
                              onClick={() =>
                                a.span && onJump(a.span.file, a.span.line, a.span.column)
                              }
                              className="cursor-pointer text-left text-xs text-rose-700 hover:underline dark:text-rose-300"
                            >
                              {a.span && (
                                <span className="mr-1.5 font-mono text-[10px] text-stone-500">
                                  {a.span.file}:{a.span.line}:{a.span.column}
                                </span>
                              )}
                              {a.message}
                            </button>
                            {a.related && (
                              <div>
                                <button
                                  type="button"
                                  onClick={() =>
                                    a.related &&
                                    onJump(a.related.file, a.related.line, a.related.column)
                                  }
                                  className="cursor-pointer pl-3 text-left text-[11px] text-stone-500 hover:underline dark:text-stone-400"
                                >
                                  Related ({a.related.file}:{a.related.line}):{" "}
                                  {a.related_message ?? "contract location"}
                                </button>
                              </div>
                            )}
                          </li>
                        ))}
                      </ul>
                    )}

                    {vc.counterexample && vc.counterexample.bindings.length > 0 && (
                      <div className="mt-2 border-t border-rose-200/70 pt-2 dark:border-rose-900/60">
                        <div className="mb-1 flex items-center justify-between">
                          <span className="text-[10px] font-semibold uppercase tracking-wider text-stone-500">
                            Counterexample
                          </span>
                          <button
                            type="button"
                            onClick={() => toggleRawModel(vc.vcIndex)}
                            className="cursor-pointer text-[10px] text-stone-500 underline-offset-2 hover:text-stone-800 hover:underline dark:hover:text-stone-200"
                          >
                            {isExpanded ? "Hide raw" : "Show raw"}
                          </button>
                        </div>
                        <div className="overflow-hidden rounded border border-stone-200 dark:border-stone-800">
                          <table className="w-full text-left font-mono text-[11px]">
                            <tbody className="divide-y divide-stone-100 dark:divide-stone-800">
                              {vc.counterexample.bindings.map((b, bi) => (
                                <tr key={`${b.name}-${bi}`}>
                                  <td className="bg-stone-50 px-2 py-1 font-medium text-stone-700 dark:bg-stone-900 dark:text-stone-300">
                                    {b.name}
                                  </td>
                                  <td className="px-2 py-1 text-stone-900 dark:text-stone-100">
                                    {b.value}
                                  </td>
                                </tr>
                              ))}
                            </tbody>
                          </table>
                        </div>
                        {isExpanded && (
                          <pre className="mt-1.5 max-h-40 overflow-auto rounded bg-stone-900 p-2 font-mono text-[10px] text-stone-200">
                            {vc.counterexample.raw}
                          </pre>
                        )}
                      </div>
                    )}
                  </div>
                )
              })}
            </div>
          </div>
        )}

        {activeTab === "problems" && (
          <div className="space-y-2 p-3">
            <div className="flex items-center gap-1.5">
              {(["all", "error", "warning"] as const).map((f) => (
                <button
                  key={f}
                  type="button"
                  onClick={() => setDiagFilter(f)}
                  className={`cursor-pointer rounded-full px-2.5 py-0.5 text-[11px] font-medium capitalize transition ${
                    diagFilter === f
                      ? "bg-stone-900 text-white dark:bg-stone-100 dark:text-stone-900"
                      : "bg-stone-100 text-stone-600 hover:bg-stone-200 dark:bg-stone-800 dark:text-stone-300 dark:hover:bg-stone-700"
                  }`}
                >
                  {f}
                </button>
              ))}
            </div>
            {filteredDiags.length === 0 ? (
              <div className="py-10 text-center text-xs text-stone-500">No problems reported.</div>
            ) : (
              <ul className="space-y-1.5">
                {filteredDiags.map((d, idx) => (
                  <li
                    key={idx}
                    className="rounded-md border border-stone-200 text-xs transition-colors hover:border-stone-300 hover:bg-stone-50 dark:border-stone-800 dark:hover:border-stone-700 dark:hover:bg-stone-900"
                  >
                    <button
                      type="button"
                      onClick={() => d.span && onJump(d.span.file, d.span.line, d.span.column)}
                      className="flex w-full cursor-pointer items-start gap-2 p-2 text-left"
                    >
                      {d.severity === "error" ? (
                        <AlertCircle className="mt-0.5 h-3.5 w-3.5 shrink-0 text-rose-600" />
                      ) : (
                        <AlertTriangle className="mt-0.5 h-3.5 w-3.5 shrink-0 text-amber-500" />
                      )}
                      <div className="min-w-0 flex-1">
                        <div className="text-stone-900 dark:text-stone-100">{d.message}</div>
                        {d.span && (
                          <div className="mt-0.5 font-mono text-[10px] text-stone-500">
                            {d.span.file}:{d.span.line}:{d.span.column}
                          </div>
                        )}
                      </div>
                    </button>
                    {d.related.length > 0 && (
                      <div className="space-y-0.5 border-t border-stone-100 px-2 pb-2 pt-1.5 pl-7 dark:border-stone-800">
                        {d.related.map((rel, ri) => (
                          <button
                            key={ri}
                            type="button"
                            onClick={() =>
                              rel.span && onJump(rel.span.file, rel.span.line, rel.span.column)
                            }
                            className="block cursor-pointer text-left text-[11px] text-stone-500 hover:underline dark:text-stone-400"
                          >
                            {rel.span ? `${rel.span.file}:${rel.span.line}:${rel.span.column}: ` : ""}
                            {rel.message}
                          </button>
                        ))}
                      </div>
                    )}
                  </li>
                ))}
              </ul>
            )}
          </div>
        )}

        {activeTab === "run" && (
          <div className="flex h-full flex-col">
            <div className="flex items-center justify-between gap-2 border-b border-stone-200 px-3 py-2 dark:border-stone-800">
              <div className="flex items-center gap-1.5">
                <button
                  type="button"
                  disabled={isRunning}
                  onClick={onRunMain}
                  className="inline-flex cursor-pointer items-center gap-1 rounded bg-emerald-600 px-2.5 py-1 text-xs font-medium text-white transition hover:bg-emerald-500 disabled:cursor-not-allowed disabled:opacity-50"
                >
                  <Play className="h-3 w-3" />
                  Run Main()
                </button>
                <button
                  type="button"
                  disabled={isRunning}
                  onClick={onRunTests}
                  className="inline-flex cursor-pointer items-center gap-1 rounded border border-stone-300 px-2.5 py-1 text-xs font-medium text-stone-700 transition hover:bg-stone-50 disabled:cursor-not-allowed disabled:opacity-50 dark:border-stone-700 dark:text-stone-200 dark:hover:bg-stone-800"
                >
                  <FlaskConical className="h-3 w-3" />
                  Run {"{:test}"}
                </button>
              </div>
              <div className="flex items-center gap-1">
                <button
                  type="button"
                  disabled={!runOutput && !runStderr}
                  onClick={async () => {
                    await navigator.clipboard.writeText(
                      [runOutput, runStderr].filter(Boolean).join("\n")
                    )
                    setCopiedRun(true)
                    window.setTimeout(() => setCopiedRun(false), 1200)
                  }}
                  className="inline-flex cursor-pointer items-center gap-1 rounded border border-stone-300 px-2 py-1 text-[11px] text-stone-600 transition hover:bg-stone-100 disabled:cursor-not-allowed disabled:opacity-40 dark:border-stone-700 dark:text-stone-300 dark:hover:bg-stone-800"
                >
                  {copiedRun ? (
                    <Check className="h-3 w-3 text-emerald-600" />
                  ) : (
                    <Copy className="h-3 w-3" />
                  )}
                  {copiedRun ? "Copied" : "Copy"}
                </button>
                <button
                  type="button"
                  onClick={onClearRun}
                  className="inline-flex cursor-pointer items-center gap-1 rounded border border-stone-300 px-2 py-1 text-[11px] text-stone-600 transition hover:bg-stone-100 dark:border-stone-700 dark:text-stone-300 dark:hover:bg-stone-800"
                >
                  <Trash2 className="h-3 w-3" />
                  Clear
                </button>
              </div>
            </div>
            <div className="min-h-0 flex-1 overflow-auto bg-stone-950 p-3 font-mono text-xs text-stone-100">
              {!runOutput && !runStderr && !runStatus && (
                <div className="text-stone-500">
                  Compiles Dafny to JavaScript via lazy-loaded <code>bayleaf-codegen-wasm</code> and
                  runs inside a sandboxed Web Worker (5s timeout).
                </div>
              )}
              {runOutput && <pre className="whitespace-pre-wrap">{runOutput}</pre>}
              {runStderr && (
                <pre className="mt-2 whitespace-pre-wrap text-rose-400">{runStderr}</pre>
              )}
              {runStatus && (
                <div className="mt-3 border-t border-stone-800 pt-2 text-[11px] text-stone-400">
                  {runStatus}
                </div>
              )}
            </div>
          </div>
        )}

        {activeTab === "translate" && (
          <div className="flex h-full flex-col">
            <div className="flex flex-wrap items-center justify-between gap-2 border-b border-stone-200 px-3 py-2 dark:border-stone-800">
              <div className="flex flex-wrap items-center gap-1">
                {TARGETS.map((t) => (
                  <button
                    key={t.id}
                    type="button"
                    onClick={() => onSelectTarget(t.id)}
                    className={`cursor-pointer rounded px-2 py-1 text-xs font-medium transition ${
                      translateTarget === t.id
                        ? "bg-emerald-600 text-white"
                        : "bg-stone-100 text-stone-700 hover:bg-stone-200 dark:bg-stone-800 dark:text-stone-300 dark:hover:bg-stone-700"
                    }`}
                  >
                    {t.label}
                  </button>
                ))}
              </div>
              <ActionCopyDownload
                content={translateResult?.files[0]?.content ?? ""}
                filename={translateResult?.entry_file || `main.${translateTarget}`}
              />
            </div>
            <div className="min-h-0 flex-1 overflow-hidden">
              {isTranslating ? (
                <div className="flex h-full items-center justify-center gap-2 text-xs text-stone-500">
                  <Loader2 className="h-4 w-4 animate-spin" />
                  Loading codegen WASM &amp; translating…
                </div>
              ) : translateResult && !translateResult.ok ? (
                <div className="p-3 text-xs text-rose-700 dark:text-rose-300">
                  <div className="font-semibold">{translateResult.error ?? "Translation failed"}</div>
                  {translateResult.diagnostics.map((d, i) => (
                    <div key={i} className="mt-1 font-mono text-[11px]">
                      {d.span ? `${d.span.file}:${d.span.line}:${d.span.column}: ` : ""}
                      {d.message}
                    </div>
                  ))}
                </div>
              ) : (
                <CodeViewer
                  code={translateResult?.files[0]?.content ?? "// Select a target to translate"}
                  language={languageForTarget(translateTarget)}
                  dark={dark}
                />
              )}
            </div>
          </div>
        )}

        {activeTab === "boogie" && (
          <div className="flex h-full flex-col">
            <div className="flex items-center justify-between border-b border-stone-200 px-3 py-2 dark:border-stone-800">
              <span className="text-[11px] font-medium text-stone-500">Boogie 3.5.5 IR</span>
              <ActionCopyDownload content={boogie} filename="program.bpl" />
            </div>
            <div className="min-h-0 flex-1 overflow-hidden">
              {boogieError ? (
                <div className="p-3 text-xs text-rose-600 dark:text-rose-400">{boogieError}</div>
              ) : (
                <CodeViewer
                  code={boogie || "// Click Boogie IR to inspect lowered Boogie code"}
                  language={languageForBoogie()}
                  dark={dark}
                />
              )}
            </div>
          </div>
        )}

        {activeTab === "smt2" && (
          <div className="flex h-full flex-col">
            <div className="flex flex-wrap items-center justify-between gap-2 border-b border-stone-200 px-3 py-2 dark:border-stone-800">
              <select
                value={smtSelection}
                onChange={(e) => onSelectSmt(e.target.value)}
                className="max-w-xs cursor-pointer rounded border border-stone-300 bg-white px-2 py-1 text-xs dark:border-stone-700 dark:bg-stone-900"
              >
                <option value="preamble">Shared Preamble</option>
                {session?.batches.map((b, i) => (
                  <option key={`batch:${i}`} value={`batch:${i}`}>
                    Batch {i + 1} (VCs: {b.vc_indices.join(", ")})
                  </option>
                ))}
                {session?.vcs.map((vc, i) => (
                  <option key={`vc:${i}`} value={`vc:${i}`}>
                    VC {i}: {vc.member} ({vc.kind})
                  </option>
                ))}
              </select>
              <ActionCopyDownload
                content={smtText}
                filename={`${smtSelection.replace(":", "_")}.smt2`}
              />
            </div>
            <div className="min-h-0 flex-1 overflow-hidden">
              <CodeViewer
                code={smtText || "; Run Verify or open SMT-LIB2 after editing to inspect queries"}
                language={languageForSmt2()}
                dark={dark}
              />
            </div>
          </div>
        )}

        {activeTab === "json" && (
          <div className="flex h-full flex-col">
            <div className="flex items-center justify-between border-b border-stone-200 px-3 py-2 dark:border-stone-800">
              <span className="text-[11px] font-medium text-stone-500">
                Canonical --log-format json
              </span>
              <ActionCopyDownload
                content={jsonReport ? JSON.stringify(jsonReport, null, 2) : ""}
                filename="bayleaf-report.json"
              />
            </div>
            <div className="min-h-0 flex-1 overflow-hidden">
              <CodeViewer
                code={
                  jsonReport
                    ? JSON.stringify(jsonReport, null, 2)
                    : "{\n  \"version\": 1,\n  \"members\": []\n}"
                }
                language={languageForJson()}
                dark={dark}
              />
            </div>
          </div>
        )}
      </div>
    </div>
  )
}
