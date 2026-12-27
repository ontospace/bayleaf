import {
  AlertCircle,
  AlertTriangle,
  CheckCircle2,
  ChevronDown,
  ChevronRight,
  Download,
  FilePlus2,
  GripVertical,
  Info,
  Keyboard,
  ListTree,
  Pencil,
  Trash2,
  Upload,
  X,
} from "lucide-react"
import { useCallback, useEffect, useMemo, useRef, useState } from "react"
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

type ToastState = {
  text: string
  tone: "info" | "ok" | "err"
}

const SHORTCUTS: { keys: string; label: string }[] = [
  { keys: "⌘ / Ctrl + Enter", label: "Verify all members" },
  { keys: "⌘ / Ctrl + Shift + Enter", label: "Run Main() in JS sandbox" },
  { keys: "Shift + Alt + F", label: "Format active file" },
  { keys: "⌘ / Ctrl + F", label: "Find / replace in editor" },
  { keys: "⌘ / Ctrl + Click or F12", label: "Go to symbol definition" },
  { keys: "Double-click tab", label: "Rename file" },
  { keys: "Double-click divider", label: "Reset pane split to 50/50" },
]

const FAQ_ITEMS: { q: string; a: string }[] = [
  {
    q: "What is the bayleaf Dafny Playground?",
    a: "A free, browser-based Dafny nightly IDE, web prover, verifier, and multi-target compiler built on the pure-Rust bayleaf engine compiled to WebAssembly.",
  },
  {
    q: "Does my Dafny code leave my browser?",
    a: "No. Parsing, resolution, formatting, Boogie IR lowering, fast-path proofs, Z3 SMT solving, code generation, and JavaScript execution all run 100% locally in WebAssembly inside your browser.",
  },
  {
    q: "Which Dafny version, standard library, and target languages are supported?",
    a: "The playground tracks upstream Dafny nightly, bundles the Dafny standard library (Std.*), supports multi-file include projects, and translates Dafny to Rust, JavaScript, Python, Go, C#, and Java.",
  },
  {
    q: "Can I inspect counterexamples, Boogie IR, and SMT-LIB2 queries?",
    a: "Yes. Failed verification conditions show localized assertion errors, related contract locations, and counterexample variable bindings. Dedicated tabs let you inspect Boogie 3.5.8 IR, SMT-LIB2 deltas, and JSON logs.",
  },
  {
    q: "How do I share a Dafny program from the playground?",
    a: "Click Share to copy a compressed #v1= URL-hash permalink containing all virtual files, the active tab, and your compiler and verification options.",
  },
]

function normalizePath(p: string): string {
  return p.replace(/\\/g, "/").replace(/^\.\//, "")
}

function getInitialState() {
  const fromHash = decodeShareHash(window.location.hash)
  if (fromHash) return { ...fromHash, exampleId: null as string | null }
  const saved = loadSavedState()
  if (saved) return { ...saved, exampleId: null as string | null }
  const def = PLAYGROUND_EXAMPLES[0]
  return {
    files: def.files.map((f) => ({ ...f })),
    activeFile: def.activeFile,
    options: { ...DEFAULT_OPTIONS, ...(def.options ?? {}) },
    exampleId: def.id,
  }
}

export default function App() {
  const initialRef = useRef(getInitialState())
  const [files, setFiles] = useState<VirtualFile[]>(initialRef.current.files)
  const [activeFile, setActiveFile] = useState<string>(initialRef.current.activeFile)
  const [options, setOptions] = useState<PlaygroundOptions>(initialRef.current.options)
  const [activeExampleId, setActiveExampleId] = useState<string | null>(
    initialRef.current.exampleId
  )
  const [dark, setDark] = useState<boolean>(() => {
    const saved = window.localStorage.getItem("bayleaf-playground:theme")
    if (saved === "dark" || saved === "light") return saved === "dark"
    return window.matchMedia?.("(prefers-color-scheme: dark)").matches ?? true
  })

  const [version, setVersion] = useState("0.6.0")
  const [coreLoaded, setCoreLoaded] = useState(false)
  const [z3Loaded, setZ3Loaded] = useState(false)
  const [activeTab, setActiveTab] = useState<RightTab>("verify")
  const [outlineOpen, setOutlineOpen] = useState(false)
  const [copiedShare, setCopiedShare] = useState(false)
  const [shortcutsOpen, setShortcutsOpen] = useState(false)
  const [aboutOpen, setAboutOpen] = useState(false)
  const [splitPct, setSplitPct] = useState(54)
  const [cursorPos, setCursorPos] = useState({ line: 1, column: 1 })
  const [toast, setToast] = useState<ToastState | null>(null)
  const toastTimerRef = useRef<number | null>(null)

  const [diagnostics, setDiagnostics] = useState<RichDiagnostic[]>([])
  const [symbols, setSymbols] = useState<DafnySymbol[]>([])
  const [vcStates, setVcStates] = useState<VcVerificationState[]>([])
  const [activeFilterMember, setActiveFilterMember] = useState<string | null>(null)
  const [session, setSession] = useState<SessionCompileResult | null>(null)
  const [smtSelection, setSmtSelection] = useState<string>("preamble")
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
  const entryFile = files.some((f) => f.path === "main.dfy")
    ? "main.dfy"
    : files[0]?.path ?? "main.dfy"

  const showToast = useCallback((text: string, tone: ToastState["tone"] = "ok") => {
    if (toastTimerRef.current !== null) {
      window.clearTimeout(toastTimerRef.current)
    }
    setToast({ text, tone })
    toastTimerRef.current = window.setTimeout(() => {
      setToast(null)
      toastTimerRef.current = null
    }, 2400)
  }, [])

  useEffect(() => {
    return () => {
      if (toastTimerRef.current !== null) window.clearTimeout(toastTimerRef.current)
    }
  }, [])

  // Close modals on Escape
  useEffect(() => {
    if (!shortcutsOpen && !aboutOpen) return
    const onKeyDown = (e: KeyboardEvent) => {
      if (e.key === "Escape") {
        setShortcutsOpen(false)
        setAboutOpen(false)
      }
    }
    window.addEventListener("keydown", onKeyDown)
    return () => window.removeEventListener("keydown", onKeyDown)
  }, [shortcutsOpen, aboutOpen])

  const hasNonDefaultOptions = useMemo(
    () =>
      options.allowWarnings !== DEFAULT_OPTIONS.allowWarnings ||
      options.unicodeChar !== DEFAULT_OPTIONS.unicodeChar ||
      options.standardLibraries !== DEFAULT_OPTIONS.standardLibraries ||
      options.timeoutSecs !== DEFAULT_OPTIONS.timeoutSecs ||
      options.rlimit !== DEFAULT_OPTIONS.rlimit ||
      options.randomSeed !== DEFAULT_OPTIONS.randomSeed ||
      options.disableNonlinearArithmetic !== DEFAULT_OPTIONS.disableNonlinearArithmetic ||
      options.verifyIncludedFiles !== DEFAULT_OPTIONS.verifyIncludedFiles,
    [options]
  )

  const diagCounts = useMemo(() => {
    let errors = 0
    let warnings = 0
    const byFile = new Map<string, "error" | "warning">()
    for (const d of diagnostics) {
      if (d.severity === "error") errors += 1
      else if (d.severity === "warning") warnings += 1
      if (d.span) {
        const key = normalizePath(d.span.file)
        if (d.severity === "error") byFile.set(key, "error")
        else if (d.severity === "warning" && byFile.get(key) !== "error") {
          byFile.set(key, "warning")
        }
      }
    }
    return { errors, warnings, byFile }
  }, [diagnostics])

  // Theme sync
  useEffect(() => {
    document.documentElement.classList.toggle("dark", dark)
    window.localStorage.setItem("bayleaf-playground:theme", dark ? "dark" : "light")
  }, [dark])

  // Load bayleaf-wasm version on boot
  useEffect(() => {
    getBayleafVersion()
      .then((v) => {
        setVersion(v)
        setCoreLoaded(true)
      })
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
        setCoreLoaded(true)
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
      setActiveExampleId(null)
      setFiles((prev) =>
        prev.map((f) => (f.path === activeFile ? { ...f, content: next } : f))
      )
    },
    [activeFile]
  )

  const handleJump = useCallback(
    (file: string, line: number, column: number) => {
      const normalized = normalizePath(file)
      const match = files.find((f) => normalizePath(f.path) === normalized)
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
    async (memberPrefixes?: string[], displayFilter?: string) => {
      setActiveTab("verify")
      setVerifyError(null)
      setActiveFilterMember(displayFilter ?? null)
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
            if (next.some((s) => s.solverPath === "z3" && s.status !== "queued")) {
              setZ3Loaded(true)
            }
            setVcStates(next)
          },
        })
        setVerifyElapsedMs(performance.now() - started)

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

  const handleVerifyMember = useCallback(
    (member: string) => {
      const bare = member.includes(".") ? member.slice(member.lastIndexOf(".") + 1) : member
      const prefixes = Array.from(
        new Set([member, bare, `_module.__default.${bare}`].filter(Boolean))
      )
      void runVerification(prefixes, bare)
    },
    [runVerification]
  )

  const handleCancelVerify = useCallback(() => {
    z3ClientRef.current.cancel()
    setIsVerifying(false)
    setIsLoadingZ3(false)
    showToast("Verification cancelled", "info")
  }, [showToast])

  const handleFormat = useCallback(async () => {
    try {
      const res = await formatDafnySource(activeContent)
      if (res.ok) {
        if (res.formatted === activeContent) {
          showToast(`${activeFile} is already formatted`, "info")
        } else {
          handleUpdateContent(res.formatted)
          showToast(`Formatted ${activeFile}`, "ok")
        }
      } else {
        setDiagnostics(res.diagnostics)
        setActiveTab("problems")
        showToast("Fix parse errors before formatting", "err")
      }
    } catch (err) {
      setVerifyError(err instanceof Error ? err.message : String(err))
    }
  }, [activeContent, activeFile, handleUpdateContent, showToast])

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

  const handleSelectExample = useCallback(
    (ex: PlaygroundExample) => {
      z3ClientRef.current.cancel()
      setIsVerifying(false)
      setActiveExampleId(ex.id)
      setActiveFilterMember(null)
      setSmtSelection("preamble")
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
    },
    []
  )

  const handleShare = useCallback(async () => {
    const hash = encodeShareHash({ files, activeFile, options })
    const url = `${window.location.origin}${window.location.pathname}${window.location.search}${hash}`
    window.history.replaceState(null, "", hash)
    try {
      await navigator.clipboard.writeText(url)
      showToast("Permalink copied to clipboard", "ok")
    } catch {
      showToast("Permalink updated in address bar", "info")
    }
    setCopiedShare(true)
    window.setTimeout(() => setCopiedShare(false), 1800)
  }, [files, activeFile, options, showToast])

  const handleAddFile = () => {
    let idx = files.length + 1
    let name = `module${idx}.dfy`
    while (files.some((f) => f.path === name)) {
      idx += 1
      name = `module${idx}.dfy`
    }
    setActiveExampleId(null)
    setFiles((prev) => [...prev, { path: name, content: `// ${name}\n` }])
    setActiveFile(name)
  }

  const handleDeleteFile = (path: string) => {
    if (files.length <= 1) return
    setActiveExampleId(null)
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
    document.body.classList.add("is-resizing")
    const onMove = (moveEvent: PointerEvent) => {
      if (!splitContainerRef.current) return
      const rect = splitContainerRef.current.getBoundingClientRect()
      const pct = ((moveEvent.clientX - rect.left) / rect.width) * 100
      setSplitPct(Math.max(25, Math.min(75, pct)))
    }
    const onUp = () => {
      document.body.classList.remove("is-resizing")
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
        activeExampleId={activeExampleId}
        hasNonDefaultOptions={hasNonDefaultOptions}
        onToggleTheme={() => setDark((d) => !d)}
        onVerify={() => void runVerification()}
        onCancelVerify={handleCancelVerify}
        onRun={() => void handleRunJs(false)}
        onStopRun={handleStopRun}
        onFormat={() => void handleFormat()}
        onSelectExample={handleSelectExample}
        onChangeOptions={(patch) => setOptions((prev) => ({ ...prev, ...patch }))}
        onResetOptions={() => {
          setOptions({ ...DEFAULT_OPTIONS })
          showToast("Options reset to defaults", "info")
        }}
        onShare={() => void handleShare()}
        onOpenShortcuts={() => setShortcutsOpen(true)}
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
                const fileSeverity = diagCounts.byFile.get(normalizePath(f.path))
                return (
                  <div
                    key={f.path}
                    onClick={() => {
                      if (!active && !isRenaming) setActiveFile(f.path)
                    }}
                    onDoubleClick={() => {
                      if (active && !isRenaming) {
                        setRenamingFile(f.path)
                        setRenameDraft(f.path)
                      }
                    }}
                    title={active ? "Double-click to rename" : `Switch to ${f.path}`}
                    className={`group flex shrink-0 items-center gap-1 rounded-md px-2 py-1 text-xs transition-colors ${
                      active
                        ? "bg-white font-medium text-stone-900 shadow-xs dark:bg-stone-950 dark:text-stone-100"
                        : "cursor-pointer text-stone-600 hover:bg-stone-200/70 dark:text-stone-400 dark:hover:bg-stone-800"
                    }`}
                  >
                    {fileSeverity && (
                      <span
                        aria-hidden="true"
                        className={`h-1.5 w-1.5 shrink-0 rounded-full ${
                          fileSeverity === "error" ? "bg-rose-500" : "bg-amber-500"
                        }`}
                      />
                    )}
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
                        className="cursor-pointer font-mono"
                      >
                        {f.path}
                      </button>
                    )}
                    {active && !isRenaming && (
                      <button
                        type="button"
                        aria-label={`Rename ${f.path}`}
                        onClick={(e) => {
                          e.stopPropagation()
                          setRenamingFile(f.path)
                          setRenameDraft(f.path)
                        }}
                        className="cursor-pointer opacity-50 transition hover:opacity-100"
                      >
                        <Pencil className="h-2.5 w-2.5" />
                      </button>
                    )}
                    {files.length > 1 && (
                      <button
                        type="button"
                        aria-label={`Delete ${f.path}`}
                        onClick={(e) => {
                          e.stopPropagation()
                          handleDeleteFile(f.path)
                        }}
                        className="cursor-pointer opacity-40 transition hover:text-rose-600 hover:opacity-100"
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
                className="cursor-pointer rounded p-1 text-stone-500 transition hover:bg-stone-200/70 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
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
                  setActiveExampleId(null)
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
                  showToast(`Imported ${file.name}`, "ok")
                  e.target.value = ""
                }}
              />
              <button
                type="button"
                title="Import .dfy file"
                onClick={() => fileInputRef.current?.click()}
                className="cursor-pointer rounded p-1 text-stone-500 transition hover:bg-stone-200/70 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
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
                className="cursor-pointer rounded p-1 text-stone-500 transition hover:bg-stone-200/70 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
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
              onVerifyMember={handleVerifyMember}
              onFormat={() => void handleFormat()}
              onRun={() => void handleRunJs(false)}
              onJumpSymbol={handleJump}
              onCursorChange={(line, column) => setCursorPos({ line, column })}
            />
          </div>

          {/* Collapsible document symbol outline */}
          <div className="border-t border-stone-200 bg-stone-50 dark:border-stone-800 dark:bg-stone-900/60">
            <button
              type="button"
              onClick={() => setOutlineOpen((o) => !o)}
              className="flex w-full cursor-pointer items-center justify-between px-3 py-1.5 text-[11px] font-medium text-stone-600 transition-colors hover:bg-stone-100 hover:text-stone-900 dark:text-stone-400 dark:hover:bg-stone-800/70 dark:hover:text-stone-200"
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
              <div className="max-h-36 overflow-y-auto border-t border-stone-200 px-2 py-1.5 dark:border-stone-800">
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
                        className="inline-flex cursor-pointer items-center gap-1 rounded border border-stone-200 bg-white px-2 py-0.5 font-mono text-[11px] transition hover:border-emerald-500 hover:bg-emerald-50/50 dark:border-stone-700 dark:bg-stone-900 dark:hover:border-emerald-600 dark:hover:bg-emerald-950/30"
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
          onDoubleClick={() => setSplitPct(50)}
          role="separator"
          aria-orientation="vertical"
          title="Drag to resize · Double-click to reset split"
          className="group hidden w-2 shrink-0 cursor-col-resize items-center justify-center bg-stone-200/70 transition-colors hover:bg-emerald-500/70 lg:flex dark:bg-stone-800 dark:hover:bg-emerald-600/80"
        >
          <GripVertical className="h-4 w-3 text-stone-400 transition-colors group-hover:text-white dark:text-stone-600" />
        </div>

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
            activeFilterMember={activeFilterMember}
            smtSelection={smtSelection}
            onSelectSmt={setSmtSelection}
            onVerify={() => void runVerification()}
            onSelectExample={handleSelectExample}
            onClearFilterMember={() => void runVerification()}
            onVerifyMember={handleVerifyMember}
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

      {/* Bottom IDE Status Bar */}
      <footer className="flex h-7 shrink-0 items-center justify-between gap-2 overflow-x-auto border-t border-stone-200 bg-white px-3 text-[11px] text-stone-600 dark:border-stone-800 dark:bg-stone-900 dark:text-stone-400">
        <div className="flex shrink-0 items-center gap-3">
          <button
            type="button"
            onClick={() => setActiveTab("problems")}
            className={`inline-flex cursor-pointer items-center gap-1 rounded px-1 py-0.5 transition hover:bg-stone-100 dark:hover:bg-stone-800 ${
              diagCounts.errors > 0
                ? "text-rose-600 dark:text-rose-400"
                : diagCounts.warnings > 0
                  ? "text-amber-600 dark:text-amber-400"
                  : "text-emerald-700 dark:text-emerald-400"
            }`}
          >
            {diagCounts.errors > 0 ? (
              <>
                <AlertCircle className="h-3 w-3" />
                {diagCounts.errors} {diagCounts.errors === 1 ? "error" : "errors"}
              </>
            ) : diagCounts.warnings > 0 ? (
              <>
                <AlertTriangle className="h-3 w-3" />
                {diagCounts.warnings} {diagCounts.warnings === 1 ? "warning" : "warnings"}
              </>
            ) : (
              <>
                <CheckCircle2 className="h-3 w-3" />
                Resolved
              </>
            )}
          </button>

          <span className="font-mono text-[10px] text-stone-500 dark:text-stone-400">
            Ln {cursorPos.line}, Col {cursorPos.column}
          </span>

          {options.standardLibraries && (
            <span className="rounded bg-amber-100 px-1.5 py-0.2 text-[10px] font-medium text-amber-800 dark:bg-amber-950 dark:text-amber-300">
              Std.*
            </span>
          )}
          {options.timeoutSecs !== DEFAULT_OPTIONS.timeoutSecs && (
            <span className="rounded bg-stone-100 px-1.5 py-0.2 font-mono text-[10px] text-stone-700 dark:bg-stone-800 dark:text-stone-300">
              Timeout {options.timeoutSecs}s
            </span>
          )}
          {options.disableNonlinearArithmetic && (
            <span className="rounded bg-stone-100 px-1.5 py-0.2 text-[10px] font-medium text-stone-700 dark:bg-stone-800 dark:text-stone-300">
              No NL
            </span>
          )}
        </div>

        <div className="flex shrink-0 items-center gap-3">
          <span className="hidden items-center gap-1 sm:inline-flex">
            <span
              aria-hidden="true"
              className={`h-1.5 w-1.5 rounded-full ${coreLoaded ? "bg-emerald-500" : "bg-amber-500"}`}
            />
            Core WASM
          </span>
          <span className="hidden items-center gap-1 sm:inline-flex">
            <span
              aria-hidden="true"
              className={`h-1.5 w-1.5 rounded-full ${
                !z3Supported ? "bg-amber-500" : z3Loaded ? "bg-emerald-500" : "bg-sky-500"
              }`}
            />
            {!z3Supported ? "Z3 unavailable" : z3Loaded ? "Z3 ready" : "Z3 lazy"}
          </span>
          <button
            type="button"
            onClick={() => setAboutOpen(true)}
            className="inline-flex cursor-pointer items-center gap-1 rounded px-1 py-0.5 transition hover:bg-stone-100 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
          >
            <Info className="h-3 w-3" />
            About &amp; FAQ
          </button>
          <button
            type="button"
            onClick={() => setShortcutsOpen(true)}
            className="inline-flex cursor-pointer items-center gap-1 rounded px-1 py-0.5 transition hover:bg-stone-100 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
          >
            <Keyboard className="h-3 w-3" />
            Shortcuts
          </button>
        </div>
      </footer>

      {/* Toast notification */}
      {toast && (
        <div
          role="status"
          aria-live="polite"
          className={`fixed bottom-10 right-4 z-50 flex items-center gap-2 rounded-lg border px-3 py-2 text-xs font-medium shadow-lg transition ${
            toast.tone === "err"
              ? "border-rose-300 bg-rose-50 text-rose-800 dark:border-rose-800 dark:bg-rose-950 dark:text-rose-200"
              : toast.tone === "ok"
                ? "border-emerald-300 bg-white text-emerald-800 dark:border-emerald-800 dark:bg-stone-900 dark:text-emerald-300"
                : "border-stone-300 bg-white text-stone-800 dark:border-stone-700 dark:bg-stone-900 dark:text-stone-200"
          }`}
        >
          <span>{toast.text}</span>
          <button
            type="button"
            onClick={() => setToast(null)}
            aria-label="Dismiss notification"
            className="cursor-pointer opacity-60 hover:opacity-100"
          >
            <X className="h-3 w-3" />
          </button>
        </div>
      )}

      {/* About & FAQ modal */}
      {aboutOpen && (
        <div
          role="dialog"
          aria-modal="true"
          aria-label="About and FAQ"
          className="fixed inset-0 z-50 flex items-center justify-center bg-black/40 p-4 backdrop-blur-[1px]"
          onClick={() => setAboutOpen(false)}
        >
          <div
            className="flex max-h-[85vh] w-full max-w-xl flex-col overflow-hidden rounded-xl border border-stone-200 bg-white shadow-2xl dark:border-stone-700 dark:bg-stone-900"
            onClick={(e) => e.stopPropagation()}
          >
            <div className="flex items-center justify-between border-b border-stone-200 px-4 py-3 dark:border-stone-800">
              <h2 className="text-sm font-semibold text-stone-900 dark:text-stone-100">
                About bayleaf Dafny Playground
              </h2>
              <button
                type="button"
                onClick={() => setAboutOpen(false)}
                aria-label="Close About and FAQ"
                className="cursor-pointer rounded p-1 text-stone-500 transition hover:bg-stone-100 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
              >
                <X className="h-4 w-4" />
              </button>
            </div>
            <div className="space-y-4 overflow-y-auto px-4 py-3 text-xs leading-relaxed text-stone-600 dark:text-stone-300">
              <p>
                Verify, inspect, format, translate, and run Dafny nightly directly in your browser
                using <strong>bayleaf</strong> WebAssembly and Z3 — 100% client-side with no server
                uploads.
              </p>
              <div className="space-y-2.5 border-t border-stone-100 pt-3 dark:border-stone-800">
                <h3 className="text-[11px] font-semibold uppercase tracking-wider text-stone-400">
                  Frequently Asked Questions
                </h3>
                {FAQ_ITEMS.map((item) => (
                  <div key={item.q} className="space-y-0.5">
                    <div className="font-semibold text-stone-900 dark:text-stone-100">{item.q}</div>
                    <p>{item.a}</p>
                  </div>
                ))}
              </div>
              <div className="flex flex-wrap items-center gap-3 border-t border-stone-100 pt-3 dark:border-stone-800">
                <a
                  href="https://github.com/ontospace/bayleaf"
                  target="_blank"
                  rel="noreferrer"
                  className="font-medium text-emerald-700 hover:underline dark:text-emerald-400"
                >
                  GitHub: ontospace/bayleaf
                </a>
                <a
                  href="https://www.npmjs.com/package/@ontoapp/bayleaf"
                  target="_blank"
                  rel="noreferrer"
                  className="font-medium text-emerald-700 hover:underline dark:text-emerald-400"
                >
                  npm: @ontoapp/bayleaf
                </a>
              </div>
            </div>
          </div>
        </div>
      )}

      {/* Keyboard shortcuts modal */}
      {shortcutsOpen && (
        <div
          role="dialog"
          aria-modal="true"
          aria-label="Keyboard shortcuts"
          className="fixed inset-0 z-50 flex items-center justify-center bg-black/40 p-4 backdrop-blur-[1px]"
          onClick={() => setShortcutsOpen(false)}
        >
          <div
            className="w-full max-w-md overflow-hidden rounded-xl border border-stone-200 bg-white shadow-2xl dark:border-stone-700 dark:bg-stone-900"
            onClick={(e) => e.stopPropagation()}
          >
            <div className="flex items-center justify-between border-b border-stone-200 px-4 py-3 dark:border-stone-800">
              <h2 className="text-sm font-semibold text-stone-900 dark:text-stone-100">
                Keyboard Shortcuts
              </h2>
              <button
                type="button"
                onClick={() => setShortcutsOpen(false)}
                aria-label="Close shortcuts"
                className="cursor-pointer rounded p-1 text-stone-500 transition hover:bg-stone-100 hover:text-stone-900 dark:hover:bg-stone-800 dark:hover:text-stone-100"
              >
                <X className="h-4 w-4" />
              </button>
            </div>
            <div className="divide-y divide-stone-100 px-4 py-1 text-xs dark:divide-stone-800">
              {SHORTCUTS.map((s) => (
                <div key={s.keys} className="flex items-center justify-between gap-4 py-2.5">
                  <span className="text-stone-600 dark:text-stone-300">{s.label}</span>
                  <kbd className="shrink-0 rounded border border-stone-200 bg-stone-50 px-2 py-0.5 font-mono text-[10px] font-medium text-stone-700 dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200">
                    {s.keys}
                  </kbd>
                </div>
              ))}
            </div>
          </div>
        </div>
      )}
    </div>
  )
}
