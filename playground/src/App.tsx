import {
  ChevronDown,
  ChevronRight,
  Download,
  FilePlus2,
  ListTree,
  Pencil,
  Trash2,
  Upload,
} from "lucide-react"
import { useCallback, useEffect, useRef, useState } from "react"
import { OutputPanel } from "./components/OutputPanel"
import { Toolbar } from "./components/Toolbar"
import { DafnyEditor, type JumpTarget } from "./editor/DafnyEditor"
import { translateProject } from "./engine/bayleaf-codegen"
import {
  analyzeProject,
  compileProjectToBoogie,
  compileProjectToVcsSession,
  finalizeJsonReport,
  formatDafnySource,
  getBayleafVersion,
} from "./engine/bayleaf-core"
import { JsRunClient } from "./engine/run-client"
import { Z3VerificationClient, isZ3Supported } from "./engine/z3-client"
import { PLAYGROUND_EXAMPLES } from "./examples"
import {
  decodeShareHash,
  encodeShareHash,
  loadSavedState,
  saveState,
} from "./state/share"
import {
  DEFAULT_OPTIONS,
  type CodegenTarget,
  type DafnySymbol,
  type JsonLogReport,
  type PlaygroundExample,
  type PlaygroundOptions,
  type RichDiagnostic,
  type RightTab,
  type SessionCompileResult,
  type TranslateResult,
  type VcVerificationState,
  type VirtualFile,
} from "./types"

function getInitialState() {
  const fromHash = decodeShareHash(window.location.hash)
  if (fromHash) return fromHash
  const saved = loadSavedState()
  if (saved) return saved
  const def = PLAYGROUND_EXAMPLES[0]
  return {
    files: def.files.map((f) => ({ ...f })),
    activeFile: def.activeFile,
    options: { ...DEFAULT_OPTIONS, ...(def.options ?? {}) },
  }
}

export default function App() {
  const initialRef = useRef(getInitialState())
  const [files, setFiles] = useState<VirtualFile[]>(initialRef.current.files)
  const [activeFile, setActiveFile] = useState<string>(initialRef.current.activeFile)
  const [options, setOptions] = useState<PlaygroundOptions>(initialRef.current.options)
  const [dark, setDark] = useState<boolean>(() => {
    const saved = window.localStorage.getItem("bayleaf-playground:theme")
    if (saved === "dark" || saved === "light") return saved === "dark"
    return window.matchMedia?.("(prefers-color-scheme: dark)").matches ?? true
  })

  const [version, setVersion] = useState("0.5.0")
  const [activeTab, setActiveTab] = useState<RightTab>("verify")
  const [outlineOpen, setOutlineOpen] = useState(false)
  const [copiedShare, setCopiedShare] = useState(false)
  const [splitPct, setSplitPct] = useState(54)

  const [diagnostics, setDiagnostics] = useState<RichDiagnostic[]>([])
  const [symbols, setSymbols] = useState<DafnySymbol[]>([])
  const [vcStates, setVcStates] = useState<VcVerificationState[]>([])
  const [session, setSession] = useState<SessionCompileResult | null>(null)
  const [verifyElapsedMs, setVerifyElapsedMs] = useState<number | null>(null)
  const [verifyError, setVerifyError] = useState<string | null>(null)
  const [isVerifying, setIsVerifying] = useState(false)
  const [isLoadingZ3, setIsLoadingZ3] = useState(false)

  const [boogie, setBoogie] = useState("")
  const [boogieError, setBoogieError] = useState<string | null>(null)
  const [jsonReport, setJsonReport] = useState<JsonLogReport | null>(null)

  const [translateTarget, setTranslateTarget] = useState<CodegenTarget>("rs")
  const [translateResult, setTranslateResult] = useState<TranslateResult | null>(null)
  const [isTranslating, setIsTranslating] = useState(false)

  const [runOutput, setRunOutput] = useState("")
  const [runStderr, setRunStderr] = useState("")
  const [runStatus, setRunStatus] = useState<string | null>(null)
  const [isRunning, setIsRunning] = useState(false)

  const [jumpTarget, setJumpTarget] = useState<JumpTarget | null>(null)
  const [renamingFile, setRenamingFile] = useState<string | null>(null)
  const [renameDraft, setRenameDraft] = useState("")
  const fileInputRef = useRef<HTMLInputElement | null>(null)
  const splitContainerRef = useRef<HTMLDivElement | null>(null)
  const z3ClientRef = useRef(new Z3VerificationClient())
  const runClientRef = useRef(new JsRunClient())
  const z3Supported = isZ3Supported()

  const activeContent = files.find((f) => f.path === activeFile)?.content ?? ""
  const entryFile = files.some((f) => f.path === "main.dfy") ? "main.dfy" : files[0]?.path ?? "main.dfy"

  // Theme sync
  useEffect(() => {
    document.documentElement.classList.toggle("dark", dark)
    window.localStorage.setItem("bayleaf-playground:theme", dark ? "dark" : "light")
  }, [dark])

  // Load bayleaf-wasm version on boot
  useEffect(() => {
    getBayleafVersion()
      .then(setVersion)
      .catch((err) => setVerifyError(err instanceof Error ? err.message : String(err)))
  }, [])

  // Autosave to localStorage
  useEffect(() => {
    const id = window.setTimeout(() => saveState({ files, activeFile, options }), 250)
    return () => window.clearTimeout(id)
  }, [files, activeFile, options])

  // Debounced live parse/resolve analysis
  useEffect(() => {
    let cancelled = false
    const timer = window.setTimeout(async () => {
      try {
        const res = await analyzeProject(files, entryFile, options)
        if (cancelled) return
        setDiagnostics(res.diagnostics)
        setSymbols(res.symbols)
      } catch (err) {
        if (!cancelled) {
          setVerifyError(err instanceof Error ? err.message : String(err))
        }
      }
    }, 220)
    return () => {
      cancelled = true
      window.clearTimeout(timer)
    }
  }, [files, entryFile, options])

  const handleUpdateContent = useCallback(
    (next: string) => {
      setFiles((prev) =>
        prev.map((f) => (f.path === activeFile ? { ...f, content: next } : f))
      )
    },
    [activeFile]
  )

  const handleJump = useCallback(
    (file: string, line: number, column: number) => {
      const normalized = file.replace(/\\/g, "/").replace(/^\.\//, "")
      const match = files.find(
        (f) => f.path.replace(/\\/g, "/").replace(/^\.\//, "") === normalized
      )
      if (match && match.path !== activeFile) {
        setActiveFile(match.path)
      }
      setJumpTarget({ file: match?.path ?? file, line, column, nonce: Date.now() })
    },
    [files, activeFile]
  )

  const refreshBoogie = useCallback(async () => {
    try {
      const res = await compileProjectToBoogie(files, entryFile, options)
      if (res.ok || res.boogie) {
        setBoogie(res.boogie)
        setBoogieError(null)
      } else {
        setBoogie("")
        setBoogieError(res.diagnostics[0]?.message ?? "Could not compile to Boogie IR.")
      }
    } catch (err) {
      setBoogieError(err instanceof Error ? err.message : String(err))
    }
  }, [files, entryFile, options])

  const refreshTranslate = useCallback(
    async (target: CodegenTarget) => {
      setIsTranslating(true)
      try {
        const res = await translateProject(files, entryFile, target, options, false)
        setTranslateResult(res)
      } catch (err) {
        setTranslateResult({
          ok: false,
          diagnostics: [],
          error: err instanceof Error ? err.message : String(err),
          entry_file: "",
          files: [],
        })
      } finally {
        setIsTranslating(false)
      }
    },
    [files, entryFile, options]
  )

  const runVerification = useCallback(
    async (memberPrefixes?: string[]) => {
      setActiveTab("verify")
      setVerifyError(null)
      setIsVerifying(true)
      setIsLoadingZ3(false)
      const started = performance.now()
      try {
        const compiled = await compileProjectToVcsSession(
          files,
          entryFile,
          options,
          memberPrefixes
        )
        setSession(compiled)
        setDiagnostics(compiled.diagnostics)
        if (!compiled.ok && compiled.vcs.length === 0) {
          setVcStates([])
          setVerifyError(compiled.diagnostics[0]?.message ?? "Compilation failed.")
          return
        }
        const finalStates = await z3ClientRef.current.verifySession(compiled, options, {
          onInitZ3: () => setIsLoadingZ3(true),
          onUpdate: (next) => {
            setIsLoadingZ3(false)
            setVcStates(next)
          },
        })
        setVerifyElapsedMs(performance.now() - started)

        // Update canonical JSON log report
        const verdicts = finalStates.map((st) => ({
          member: st.member,
          kind: st.kind,
          outcome:
            st.status === "queued" || st.status === "solving" ? "Inconclusive" : st.status,
          durationMicros: st.durationMs * 1000,
          resourceCount: st.resourceCount,
          message: st.failingAssertions[0]?.message ?? st.errorDetail ?? "",
          counterexampleRaw: st.counterexample?.raw ?? "",
          line: st.failingAssertions[0]?.span?.line ?? st.span?.line ?? 1,
          column: st.failingAssertions[0]?.span?.column ?? st.span?.column ?? 1,
        }))
        const report = await finalizeJsonReport(entryFile, verdicts)
        setJsonReport(report)
      } catch (err) {
        setVerifyError(err instanceof Error ? err.message : String(err))
      } finally {
        setIsLoadingZ3(false)
        setIsVerifying(false)
      }
    },
    [files, entryFile, options]
  )

  const handleCancelVerify = useCallback(() => {
    z3ClientRef.current.cancel()
    setIsVerifying(false)
    setIsLoadingZ3(false)
  }, [])

  const handleFormat = useCallback(async () => {
    try {
      const res = await formatDafnySource(activeContent)
      if (res.ok) {
        handleUpdateContent(res.formatted)
      } else {
        setDiagnostics(res.diagnostics)
        setActiveTab("problems")
      }
    } catch (err) {
      setVerifyError(err instanceof Error ? err.message : String(err))
    }
  }, [activeContent, handleUpdateContent])

  const handleRunJs = useCallback(
    async (testMode: boolean) => {
      setActiveTab("run")
      setRunOutput("")
      setRunStderr("")
      setRunStatus(testMode ? "Compiling {:test} suite…" : "Compiling Main()…")
      setIsRunning(true)
      try {
        const res = await translateProject(files, entryFile, "js", options, testMode)
        if (!res.ok) {
          setRunStderr(
            res.error ||
              res.diagnostics.map((d) => d.message).join("\n") ||
              "JS translation failed"
          )
          setRunStatus("Compilation failed")
          setIsRunning(false)
          return
        }
        const jsCode = res.files[0]?.content ?? ""
        setRunStatus(null)
        await runClientRef.current.run(jsCode, (ev) => {
          if (ev.type === "stdout") setRunOutput((p) => p + ev.text)
          else if (ev.type === "stderr") setRunStderr((p) => p + ev.text)
          else if (ev.type === "done")
            setRunStatus(`Exited with code ${ev.exitCode} in ${ev.durationMs.toFixed(0)} ms`)
          else if (ev.type === "error") {
            setRunStderr((p) => `${p}${ev.message}\n`)
            setRunStatus(`Runtime error after ${ev.durationMs.toFixed(0)} ms`)
          } else if (ev.type === "timeout") {
            setRunStatus(`Terminated after ${ev.timeoutMs} ms timeout`)
          }
        })
      } catch (err) {
        setRunStderr(err instanceof Error ? err.message : String(err))
        setRunStatus("Failed")
      } finally {
        setIsRunning(false)
      }
    },
    [files, entryFile, options]
  )

  const handleStopRun = useCallback(() => {
    runClientRef.current.stop()
    setIsRunning(false)
    setRunStatus("Stopped by user")
  }, [])

  // Lazily populate Boogie, SMT-LIB2, or Translate tabs when opened
  useEffect(() => {
    if (activeTab === "boogie") void refreshBoogie()
    else if (activeTab === "translate") void refreshTranslate(translateTarget)
    else if (activeTab === "smt2" && !session) {
      compileProjectToVcsSession(files, entryFile, options)
        .then(setSession)
        .catch(() => undefined)
    }
  }, [activeTab, translateTarget, refreshBoogie, refreshTranslate, session, files, entryFile, options])

  const handleSelectExample = useCallback((ex: PlaygroundExample) => {
    z3ClientRef.current.cancel()
    setIsVerifying(false)
    setFiles(ex.files.map((f) => ({ ...f })))
    setActiveFile(ex.activeFile)
    setOptions({ ...DEFAULT_OPTIONS, ...(ex.options ?? {}) })
    setVcStates([])
    setSession(null)
    setVerifyElapsedMs(null)
    setVerifyError(null)
    setBoogie("")
    setTranslateResult(null)
    setJsonReport(null)
    setRunOutput("")
    setRunStderr("")
    setRunStatus(null)
    if (ex.defaultTab) setActiveTab(ex.defaultTab)
  }, [])

  const handleShare = useCallback(async () => {
    const hash = encodeShareHash({ files, activeFile, options })
    const url = `${window.location.origin}${window.location.pathname}${window.location.search}${hash}`
    window.history.replaceState(null, "", hash)
    try {
      await navigator.clipboard.writeText(url)
    } catch {
      // Fallback: hash is still updated in location bar.
    }
    setCopiedShare(true)
    window.setTimeout(() => setCopiedShare(false), 1800)
  }, [files, activeFile, options])

  const handleAddFile = () => {
    let idx = files.length + 1
    let name = `module${idx}.dfy`
    while (files.some((f) => f.path === name)) {
      idx += 1
      name = `module${idx}.dfy`
    }
    setFiles((prev) => [...prev, { path: name, content: `// ${name}\n` }])
    setActiveFile(name)
  }

  const handleDeleteFile = (path: string) => {
    if (files.length <= 1) return
    const next = files.filter((f) => f.path !== path)
    setFiles(next)
    if (activeFile === path) setActiveFile(next[0].path)
  }

  const commitRename = () => {
    if (!renamingFile) return
    const trimmed = renameDraft.trim()
    if (trimmed && trimmed !== renamingFile && !files.some((f) => f.path === trimmed)) {
      const finalName = trimmed.endsWith(".dfy") ? trimmed : `${trimmed}.dfy`
      setFiles((prev) =>
        prev.map((f) => (f.path === renamingFile ? { ...f, path: finalName } : f))
      )
      if (activeFile === renamingFile) setActiveFile(finalName)
    }
    setRenamingFile(null)
  }

  const startSplitDrag = (e: React.PointerEvent) => {
    e.preventDefault()
    const onMove = (moveEvent: PointerEvent) => {
      if (!splitContainerRef.current) return
      const rect = splitContainerRef.current.getBoundingClientRect()
      const pct = ((moveEvent.clientX - rect.left) / rect.width) * 100
      setSplitPct(Math.max(25, Math.min(75, pct)))
    }
    const onUp = () => {
      window.removeEventListener("pointermove", onMove)
      window.removeEventListener("pointerup", onUp)
    }
    window.addEventListener("pointermove", onMove)
    window.addEventListener("pointerup", onUp)
  }

  return (
    <div className="flex h-screen flex-col bg-stone-50 text-stone-900 dark:bg-stone-950 dark:text-stone-100">
      <Toolbar
        version={version}
        dark={dark}
        isVerifying={isVerifying}
        isLoadingZ3={isLoadingZ3}
        isRunning={isRunning}
        copiedShare={copiedShare}
        options={options}
        onToggleTheme={() => setDark((d) => !d)}
        onVerify={() => void runVerification()}
        onCancelVerify={handleCancelVerify}
        onRun={() => void handleRunJs(false)}
        onStopRun={handleStopRun}
        onFormat={() => void handleFormat()}
        onSelectExample={handleSelectExample}
        onChangeOptions={(patch) => setOptions((prev) => ({ ...prev, ...patch }))}
        onShare={() => void handleShare()}
      />

      <div
        ref={splitContainerRef}
        className="flex min-h-0 flex-1 flex-col lg:flex-row"
      >
        {/* Left pane: File tabs + Editor + Outline */}
        <section
          style={{ flexBasis: `${splitPct}%` }}
          className="flex min-h-[260px] min-w-0 flex-1 flex-col border-b border-stone-200 lg:min-h-0 lg:flex-none lg:border-b-0 lg:border-r dark:border-stone-800"
        >
          {/* File tab bar */}
          <div className="flex items-center justify-between border-b border-stone-200 bg-stone-100/80 px-1.5 py-1 dark:border-stone-800 dark:bg-stone-900/80">
            <div className="flex min-w-0 items-center gap-1 overflow-x-auto">
              {files.map((f) => {
                const active = f.path === activeFile
                const isRenaming = renamingFile === f.path
                return (
                  <div
                    key={f.path}
                    className={`group flex shrink-0 items-center gap-1 rounded-md px-2 py-1 text-xs ${
                      active
                        ? "bg-white font-medium text-stone-900 shadow-xs dark:bg-stone-950 dark:text-stone-100"
                        : "text-stone-600 hover:bg-stone-200/70 dark:text-stone-400 dark:hover:bg-stone-800"
                    }`}
                  >
                    {isRenaming ? (
                      <input
                        autoFocus
                        value={renameDraft}
                        onChange={(e) => setRenameDraft(e.target.value)}
                        onBlur={commitRename}
                        onKeyDown={(e) => {
                          if (e.key === "Enter") commitRename()
                          if (e.key === "Escape") setRenamingFile(null)
                        }}
                        className="w-28 rounded bg-stone-100 px-1 font-mono text-xs dark:bg-stone-800"
                      />
                    ) : (
                      <button
                        type="button"
                        onClick={() => setActiveFile(f.path)}
                        className="font-mono"
                      >
                        {f.path}
                      </button>
                    )}
                    {active && !isRenaming && (
                      <button
                        type="button"
                        aria-label={`Rename ${f.path}`}
                        onClick={() => {
                          setRenamingFile(f.path)
                          setRenameDraft(f.path)
                        }}
                        className="opacity-50 hover:opacity-100"
                      >
                        <Pencil className="h-2.5 w-2.5" />
                      </button>
                    )}
                    {files.length > 1 && (
                      <button
                        type="button"
                        aria-label={`Delete ${f.path}`}
                        onClick={() => handleDeleteFile(f.path)}
                        className="opacity-40 hover:text-rose-600 hover:opacity-100"
                      >
                        <Trash2 className="h-2.5 w-2.5" />
                      </button>
                    )}
                  </div>
                )
              })}
              <button
                type="button"
                onClick={handleAddFile}
                title="New .dfy file"
                className="rounded p-1 text-stone-500 hover:bg-stone-200/70 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
              >
                <FilePlus2 className="h-3.5 w-3.5" />
              </button>
            </div>
            <div className="flex shrink-0 items-center gap-0.5 pl-1">
              <input
                ref={fileInputRef}
                type="file"
                accept=".dfy,text/plain"
                className="hidden"
                onChange={async (e) => {
                  const file = e.target.files?.[0]
                  if (!file) return
                  const content = await file.text()
                  setFiles((prev) => {
                    const existing = prev.findIndex((f) => f.path === file.name)
                    if (existing >= 0) {
                      const copy = [...prev]
                      copy[existing] = { path: file.name, content }
                      return copy
                    }
                    return [...prev, { path: file.name, content }]
                  })
                  setActiveFile(file.name)
                  e.target.value = ""
                }}
              />
              <button
                type="button"
                title="Import .dfy file"
                onClick={() => fileInputRef.current?.click()}
                className="rounded p-1 text-stone-500 hover:bg-stone-200/70 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
              >
                <Upload className="h-3.5 w-3.5" />
              </button>
              <button
                type="button"
                title="Download active .dfy file"
                onClick={() => {
                  const blob = new Blob([activeContent], { type: "text/plain;charset=utf-8" })
                  const url = URL.createObjectURL(blob)
                  const a = document.createElement("a")
                  a.href = url
                  a.download = activeFile
                  a.click()
                  URL.revokeObjectURL(url)
                }}
                className="rounded p-1 text-stone-500 hover:bg-stone-200/70 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
              >
                <Download className="h-3.5 w-3.5" />
              </button>
            </div>
          </div>

          <div className="min-h-0 flex-1 overflow-hidden">
            <DafnyEditor
              file={activeFile}
              value={activeContent}
              dark={dark}
              diagnostics={diagnostics}
              symbols={symbols}
              vcStates={vcStates}
              jumpTarget={jumpTarget}
              onChange={handleUpdateContent}
              onVerify={() => void runVerification()}
              onVerifyMember={(member) => void runVerification([member, `_module.__default.${member}`])}
              onFormat={() => void handleFormat()}
              onRun={() => void handleRunJs(false)}
              onJumpSymbol={handleJump}
            />
          </div>

          {/* Collapsible document symbol outline */}
          <div className="border-t border-stone-200 bg-stone-50 dark:border-stone-800 dark:bg-stone-900/60">
            <button
              type="button"
              onClick={() => setOutlineOpen((o) => !o)}
              className="flex w-full items-center justify-between px-3 py-1.5 text-[11px] font-medium text-stone-600 hover:text-stone-900 dark:text-stone-400 dark:hover:text-stone-200"
            >
              <span className="inline-flex items-center gap-1.5">
                {outlineOpen ? (
                  <ChevronDown className="h-3.5 w-3.5" />
                ) : (
                  <ChevronRight className="h-3.5 w-3.5" />
                )}
                <ListTree className="h-3.5 w-3.5" />
                Outline ({symbols.length})
              </span>
              <span className="hidden font-mono text-[10px] text-stone-400 sm:inline">
                Ctrl/Cmd+Click or F12: Go to definition
              </span>
            </button>
            {outlineOpen && (
              <div className="max-h-36 overflow-y-auto border-t border-stone-200 px-2 py-1 dark:border-stone-800">
                {symbols.length === 0 ? (
                  <div className="px-2 py-1 text-[11px] text-stone-500">No symbols resolved yet.</div>
                ) : (
                  <div className="flex flex-wrap gap-1">
                    {symbols.map((s, i) => (
                      <button
                        key={`${s.full_name}-${i}`}
                        type="button"
                        onClick={() =>
                          s.span && handleJump(s.span.file, s.span.line, s.span.column)
                        }
                        className="inline-flex items-center gap-1 rounded border border-stone-200 bg-white px-2 py-0.5 font-mono text-[11px] hover:border-emerald-500 dark:border-stone-700 dark:bg-stone-900"
                        title={s.detail}
                      >
                        <span className="text-[9px] uppercase text-stone-400">{s.kind}</span>
                        <span>{s.name}</span>
                      </button>
                    ))}
                  </div>
                )}
              </div>
            )}
          </div>
        </section>

        {/* Resizable split divider */}
        <div
          onPointerDown={startSplitDrag}
          role="separator"
          aria-orientation="vertical"
          className="hidden w-1.5 shrink-0 cursor-col-resize bg-stone-200/70 transition-colors hover:bg-emerald-500/70 lg:block dark:bg-stone-800"
        />

        {/* Right pane: Output & inspectors */}
        <section className="flex min-h-[260px] min-w-0 flex-1 flex-col lg:min-h-0">
          <OutputPanel
            activeTab={activeTab}
            onSelectTab={setActiveTab}
            dark={dark}
            isVerifying={isVerifying}
            verifyError={verifyError}
            z3Supported={z3Supported}
            diagnostics={diagnostics}
            vcStates={vcStates}
            session={session}
            verifyElapsedMs={verifyElapsedMs}
            boogie={boogie}
            boogieError={boogieError}
            jsonReport={jsonReport}
            translateTarget={translateTarget}
            onSelectTarget={(t) => {
              setTranslateTarget(t)
              void refreshTranslate(t)
            }}
            translateResult={translateResult}
            isTranslating={isTranslating}
            runOutput={runOutput}
            runStderr={runStderr}
            runStatus={runStatus}
            isRunning={isRunning}
            onRunMain={() => void handleRunJs(false)}
            onRunTests={() => void handleRunJs(true)}
            onClearRun={() => {
              setRunOutput("")
              setRunStderr("")
              setRunStatus(null)
            }}
            onJump={handleJump}
          />
        </section>
      </div>
    </div>
  )
}
