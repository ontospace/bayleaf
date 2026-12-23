import {
  AlertCircle,
  AlertTriangle,
  CheckCircle2,
  Clock,
  FlaskConical,
  Loader2,
  Play,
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
import type {
  CodegenTarget,
  JsonLogReport,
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
  onRunMain,
  onRunTests,
  onClearRun,
  onJump,
}: OutputPanelProps) {
  const [diagFilter, setDiagFilter] = useState<"all" | "error" | "warning">("all")
  const [smtSelection, setSmtSelection] = useState<string>("preamble")
  const [expandedModels, setExpandedModels] = useState<Set<number>>(new Set())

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
    return { correct, fastPath, z3Count: correct - fastPath, errors, inconclusive, pending }
  }, [vcStates])

  const filteredDiags = useMemo(
    () =>
      diagnostics.filter((d) =>
        diagFilter === "all" ? true : d.severity === diagFilter
      ),
    [diagnostics, diagFilter]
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
      tone: summary.errors > 0 ? "err" : summary.correct > 0 && summary.pending === 0 ? "ok" : undefined,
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
              className={`inline-flex shrink-0 items-center gap-1.5 rounded-t-md border-b-2 px-2.5 py-1.5 text-xs font-medium transition-colors ${
                active
                  ? "border-emerald-600 bg-white text-stone-900 dark:bg-stone-950 dark:text-stone-100"
                  : "border-transparent text-stone-600 hover:text-stone-900 dark:text-stone-400 dark:hover:text-stone-200"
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

            {vcStates.length > 0 && (
              <div className="flex flex-wrap items-center justify-between gap-2 rounded-lg border border-stone-200 bg-stone-50 px-3 py-2 text-xs dark:border-stone-800 dark:bg-stone-900">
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
                      {summary.pending} pending
                    </span>
                  )}
                </div>
                {verifyElapsedMs !== null && !isVerifying && (
                  <span className="font-mono text-[11px] text-stone-500">
                    {verifyElapsedMs.toFixed(0)} ms
                  </span>
                )}
              </div>
            )}

            {vcStates.length === 0 && !verifyError && (
              <div className="flex flex-col items-center justify-center gap-2 py-14 text-center text-xs text-stone-500 dark:text-stone-400">
                <p>Click <strong>Verify</strong> (or press Ctrl/Cmd+Enter) to prove verification conditions.</p>
                <p className="text-[11px]">
                  Simple proofs discharge in pure Rust via <code>bayleaf-prover</code>; remaining VCs run in Z3 WASM.
                </p>
              </div>
            )}

            <div className="space-y-2">
              {vcStates.map((vc) => {
                const isExpanded = expandedModels.has(vc.vcIndex)
                return (
                  <div
                    key={vc.vcIndex}
                    className={`rounded-lg border p-2.5 text-xs ${
                      vc.status === "Errors"
                        ? "border-rose-300 bg-rose-50/40 dark:border-rose-900 dark:bg-rose-950/20"
                        : vc.status === "Correct"
                          ? "border-stone-200 bg-white dark:border-stone-800 dark:bg-stone-900/40"
                          : vc.status === "TimedOut" || vc.status === "OutOfResource"
                            ? "border-amber-300 bg-amber-50/40 dark:border-amber-900 dark:bg-amber-950/20"
                            : "border-stone-200 bg-stone-50/40 dark:border-stone-800 dark:bg-stone-900/20"
                    }`}
                  >
                    <div className="flex flex-wrap items-center justify-between gap-2">
                      <button
                        type="button"
                        onClick={() =>
                          vc.span && onJump(vc.span.file, vc.span.line, vc.span.column)
                        }
                        className="flex min-w-0 items-center gap-1.5 text-left font-mono text-xs font-semibold hover:underline"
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

                      <div className="flex items-center gap-1.5">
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
                        {vc.solverPath === "z3" && vc.status !== "queued" && vc.status !== "solving" && (
                          <span className="rounded bg-stone-100 px-1.5 py-0.5 text-[10px] font-medium text-stone-700 dark:bg-stone-800 dark:text-stone-300">
                            Z3 WASM
                          </span>
                        )}
                        {vc.durationMs > 0 && (
                          <span className="font-mono text-[10px] text-stone-500">
                            {vc.durationMs.toFixed(0)}ms
                          </span>
                        )}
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
                              className="text-left text-xs text-rose-700 hover:underline dark:text-rose-300"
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
                                  className="pl-3 text-left text-[11px] text-stone-500 hover:underline dark:text-stone-400"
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
                            className="text-[10px] text-stone-500 hover:text-stone-800 dark:hover:text-stone-200"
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
                  className={`rounded-full px-2.5 py-0.5 text-[11px] font-medium ${
                    diagFilter === f
                      ? "bg-stone-900 text-white dark:bg-stone-100 dark:text-stone-900"
                      : "bg-stone-100 text-stone-600 hover:bg-stone-200 dark:bg-stone-800 dark:text-stone-300"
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
                    className="rounded-md border border-stone-200 p-2 text-xs dark:border-stone-800"
                  >
                    <button
                      type="button"
                      onClick={() =>
                        d.span && onJump(d.span.file, d.span.line, d.span.column)
                      }
                      className="flex w-full items-start gap-2 text-left"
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
                  className="inline-flex items-center gap-1 rounded bg-emerald-600 px-2.5 py-1 text-xs font-medium text-white hover:bg-emerald-500 disabled:opacity-50"
                >
                  <Play className="h-3 w-3" />
                  Run Main()
                </button>
                <button
                  type="button"
                  disabled={isRunning}
                  onClick={onRunTests}
                  className="inline-flex items-center gap-1 rounded border border-stone-300 px-2.5 py-1 text-xs font-medium text-stone-700 hover:bg-stone-50 disabled:opacity-50 dark:border-stone-700 dark:text-stone-200 dark:hover:bg-stone-800"
                >
                  <FlaskConical className="h-3 w-3" />
                  Run {"{:test}"}
                </button>
              </div>
              <button
                type="button"
                onClick={onClearRun}
                className="inline-flex items-center gap-1 rounded border border-stone-300 px-2 py-1 text-[11px] text-stone-600 hover:bg-stone-100 dark:border-stone-700 dark:text-stone-300 dark:hover:bg-stone-800"
              >
                <Trash2 className="h-3 w-3" />
                Clear
              </button>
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
                    className={`rounded px-2 py-1 text-xs font-medium ${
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
                onChange={(e) => setSmtSelection(e.target.value)}
                className="max-w-xs rounded border border-stone-300 bg-white px-2 py-1 text-xs dark:border-stone-700 dark:bg-stone-900"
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
