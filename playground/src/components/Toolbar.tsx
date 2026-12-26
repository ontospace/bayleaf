import {
  Check,
  ChevronDown,
  Code2,
  Copy,
  Download,
  ExternalLink,
  FileCode2,
  HelpCircle,
  Moon,
  Play,
  RotateCcw,
  Settings2,
  Share2,
  Sparkles,
  Square,
  Sun,
  Wand2,
} from "lucide-react"
import { useEffect, useState } from "react"
import { PLAYGROUND_EXAMPLES } from "../examples"
import type { PlaygroundExample, PlaygroundOptions } from "../types"

const BADGE_CLASSES: Record<string, string> = {
  Z3: "bg-sky-100 text-sky-800 dark:bg-sky-950 dark:text-sky-300",
  "Rust Prover": "bg-emerald-100 text-emerald-800 dark:bg-emerald-950 dark:text-emerald-300",
  Fails: "bg-rose-100 text-rose-800 dark:bg-rose-950 dark:text-rose-300",
  Lemma: "bg-violet-100 text-violet-800 dark:bg-violet-950 dark:text-violet-300",
  Stdlib: "bg-amber-100 text-amber-800 dark:bg-amber-950 dark:text-amber-300",
  "Run / Codegen": "bg-teal-100 text-teal-800 dark:bg-teal-950 dark:text-teal-300",
  include: "bg-stone-200 text-stone-700 dark:bg-stone-800 dark:text-stone-300",
}

type ToolbarProps = {
  version: string
  dark: boolean
  isVerifying: boolean
  isLoadingZ3: boolean
  isRunning: boolean
  copiedShare: boolean
  options: PlaygroundOptions
  activeExampleId: string | null
  hasNonDefaultOptions: boolean
  onToggleTheme: () => void
  onVerify: () => void
  onCancelVerify: () => void
  onRun: () => void
  onStopRun: () => void
  onFormat: () => void
  onSelectExample: (example: PlaygroundExample) => void
  onChangeOptions: (patch: Partial<PlaygroundOptions>) => void
  onResetOptions: () => void
  onShare: () => void
  onOpenShortcuts: () => void
}

export function Toolbar({
  version,
  dark,
  isVerifying,
  isLoadingZ3,
  isRunning,
  copiedShare,
  options,
  activeExampleId,
  hasNonDefaultOptions,
  onToggleTheme,
  onVerify,
  onCancelVerify,
  onRun,
  onStopRun,
  onFormat,
  onSelectExample,
  onChangeOptions,
  onResetOptions,
  onShare,
  onOpenShortcuts,
}: ToolbarProps) {
  const [examplesOpen, setExamplesOpen] = useState(false)
  const [settingsOpen, setSettingsOpen] = useState(false)

  useEffect(() => {
    if (!examplesOpen && !settingsOpen) return
    const onKeyDown = (e: KeyboardEvent) => {
      if (e.key === "Escape") {
        setExamplesOpen(false)
        setSettingsOpen(false)
      }
    }
    window.addEventListener("keydown", onKeyDown)
    return () => window.removeEventListener("keydown", onKeyDown)
  }, [examplesOpen, settingsOpen])

  return (
    <header className="relative z-30 flex flex-wrap items-center justify-between gap-2 border-b border-stone-200 bg-white px-3 py-2 dark:border-stone-800 dark:bg-stone-900">
      <div className="flex items-center gap-2.5">
        <div className="flex items-center gap-2">
          <div className="flex h-7 w-7 items-center justify-center rounded-lg bg-emerald-600 text-white shadow-sm">
            <FileCode2 className="h-4 w-4" />
          </div>
          <div className="leading-tight">
            <div className="flex items-center gap-1.5">
              <span className="text-sm font-bold tracking-tight">bayleaf</span>
              <span className="rounded bg-stone-100 px-1.5 py-0.5 font-mono text-[10px] font-medium text-stone-600 dark:bg-stone-800 dark:text-stone-300">
                v{version}
              </span>
            </div>
            <div className="hidden text-[10px] text-stone-500 sm:block dark:text-stone-400">
              Dafny nightly in WebAssembly
            </div>
          </div>
        </div>
      </div>

      <div className="flex flex-wrap items-center gap-1.5">
        {isVerifying ? (
          <button
            type="button"
            onClick={onCancelVerify}
            className="inline-flex cursor-pointer items-center gap-1.5 rounded-md bg-rose-600 px-3 py-1.5 text-xs font-semibold text-white shadow-sm transition hover:bg-rose-500 active:scale-[0.98]"
          >
            <Square className="h-3.5 w-3.5 fill-current" />
            {isLoadingZ3 ? "Loading Z3…" : "Cancel"}
          </button>
        ) : (
          <button
            type="button"
            onClick={onVerify}
            title="Verify (Ctrl/Cmd+Enter)"
            className="inline-flex cursor-pointer items-center gap-1.5 rounded-md bg-emerald-600 px-3 py-1.5 text-xs font-semibold text-white shadow-sm transition hover:bg-emerald-500 active:scale-[0.98]"
          >
            <Sparkles className="h-3.5 w-3.5" />
            Verify
          </button>
        )}

        {isRunning ? (
          <button
            type="button"
            onClick={onStopRun}
            className="inline-flex cursor-pointer items-center gap-1.5 rounded-md bg-amber-600 px-2.5 py-1.5 text-xs font-semibold text-white transition hover:bg-amber-500 active:scale-[0.98]"
          >
            <Square className="h-3.5 w-3.5 fill-current" />
            Stop
          </button>
        ) : (
          <button
            type="button"
            onClick={onRun}
            title="Run Main() in sandboxed JS worker (Ctrl/Cmd+Shift+Enter)"
            className="inline-flex cursor-pointer items-center gap-1.5 rounded-md border border-stone-300 bg-white px-2.5 py-1.5 text-xs font-medium text-stone-700 transition hover:bg-stone-50 active:scale-[0.98] dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
          >
            <Play className="h-3.5 w-3.5" />
            Run
          </button>
        )}

        <button
          type="button"
          onClick={onFormat}
          title="Format active file (Shift+Alt+F)"
          className="inline-flex cursor-pointer items-center gap-1.5 rounded-md border border-stone-300 bg-white px-2.5 py-1.5 text-xs font-medium text-stone-700 transition hover:bg-stone-50 active:scale-[0.98] dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
        >
          <Wand2 className="h-3.5 w-3.5" />
          <span className="hidden sm:inline">Format</span>
        </button>

        {/* Examples dropdown */}
        <div className="relative">
          <button
            type="button"
            aria-expanded={examplesOpen}
            onClick={() => {
              setExamplesOpen((o) => !o)
              setSettingsOpen(false)
            }}
            className="inline-flex cursor-pointer items-center gap-1.5 rounded-md border border-stone-300 bg-white px-2.5 py-1.5 text-xs font-medium text-stone-700 transition hover:bg-stone-50 active:scale-[0.98] dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
          >
            <Code2 className="h-3.5 w-3.5" />
            Examples
            <ChevronDown className={`h-3 w-3 opacity-60 transition-transform ${examplesOpen ? "rotate-180" : ""}`} />
          </button>
          {examplesOpen && (
            <>
              <div className="fixed inset-0 z-10" onClick={() => setExamplesOpen(false)} />
              <div className="absolute right-0 z-20 mt-1.5 w-80 overflow-hidden rounded-lg border border-stone-200 bg-white shadow-xl dark:border-stone-700 dark:bg-stone-900">
                <div className="border-b border-stone-100 px-3 py-2 text-[11px] font-semibold uppercase tracking-wider text-stone-500 dark:border-stone-800 dark:text-stone-400">
                  Curated Examples
                </div>
                <div className="max-h-96 divide-y divide-stone-100 overflow-y-auto dark:divide-stone-800">
                  {PLAYGROUND_EXAMPLES.map((ex) => {
                    const isActive = ex.id === activeExampleId
                    const badgeClass =
                      BADGE_CLASSES[ex.badge] ??
                      "bg-emerald-100 text-emerald-800 dark:bg-emerald-950 dark:text-emerald-300"
                    return (
                      <button
                        key={ex.id}
                        type="button"
                        onClick={() => {
                          onSelectExample(ex)
                          setExamplesOpen(false)
                        }}
                        className={`flex w-full cursor-pointer flex-col gap-0.5 px-3 py-2 text-left transition-colors ${
                          isActive
                            ? "bg-emerald-50/70 dark:bg-emerald-950/30"
                            : "hover:bg-stone-50 dark:hover:bg-stone-800"
                        }`}
                      >
                        <div className="flex items-center justify-between gap-2">
                          <span className="inline-flex items-center gap-1.5 text-xs font-semibold text-stone-900 dark:text-stone-100">
                            {isActive && <Check className="h-3 w-3 text-emerald-600" />}
                            {ex.title}
                          </span>
                          <span className={`rounded px-1.5 py-0.5 text-[10px] font-medium ${badgeClass}`}>
                            {ex.badge}
                          </span>
                        </div>
                        <span className="text-[11px] text-stone-500 dark:text-stone-400">
                          {ex.description}
                        </span>
                      </button>
                    )
                  })}
                </div>
              </div>
            </>
          )}
        </div>

        {/* Settings popover */}
        <div className="relative">
          <button
            type="button"
            aria-label="Settings"
            aria-expanded={settingsOpen}
            title={hasNonDefaultOptions ? "Settings (custom options active)" : "Settings"}
            onClick={() => {
              setSettingsOpen((o) => !o)
              setExamplesOpen(false)
            }}
            className="relative inline-flex cursor-pointer items-center gap-1 rounded-md border border-stone-300 bg-white px-2 py-1.5 text-xs font-medium text-stone-700 transition hover:bg-stone-50 active:scale-[0.98] dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
          >
            <Settings2 className="h-3.5 w-3.5" />
            {hasNonDefaultOptions && (
              <span
                aria-hidden="true"
                className="absolute -right-0.5 -top-0.5 h-2 w-2 rounded-full bg-emerald-500 ring-2 ring-white dark:ring-stone-900"
              />
            )}
          </button>
          {settingsOpen && (
            <>
              <div className="fixed inset-0 z-10" onClick={() => setSettingsOpen(false)} />
              <div className="absolute right-0 z-20 mt-1.5 w-80 rounded-lg border border-stone-200 bg-white p-3 text-xs shadow-xl dark:border-stone-700 dark:bg-stone-900">
                <div className="mb-2 flex items-center justify-between gap-2">
                  <span className="font-semibold text-stone-900 dark:text-stone-100">
                    Compiler &amp; Verification Options
                  </span>
                  <button
                    type="button"
                    disabled={!hasNonDefaultOptions}
                    onClick={onResetOptions}
                    className="inline-flex cursor-pointer items-center gap-1 rounded px-1.5 py-0.5 text-[10px] font-medium text-stone-500 transition hover:bg-stone-100 hover:text-stone-900 disabled:cursor-not-allowed disabled:opacity-40 dark:hover:bg-stone-800 dark:hover:text-stone-100"
                  >
                    <RotateCcw className="h-2.5 w-2.5" />
                    Reset defaults
                  </button>
                </div>
                <div className="space-y-0.5">
                  <label className="flex cursor-pointer items-center justify-between gap-2 rounded px-1.5 py-1.5 transition-colors hover:bg-stone-100 dark:hover:bg-stone-800">
                    <span className="text-stone-700 dark:text-stone-300">
                      --standard-libraries (bundled)
                    </span>
                    <input
                      type="checkbox"
                      checked={options.standardLibraries}
                      onChange={(e) => onChangeOptions({ standardLibraries: e.target.checked })}
                      className="cursor-pointer accent-emerald-600"
                    />
                  </label>
                  <label className="flex cursor-pointer items-center justify-between gap-2 rounded px-1.5 py-1.5 transition-colors hover:bg-stone-100 dark:hover:bg-stone-800">
                    <span className="text-stone-700 dark:text-stone-300">--allow-warnings</span>
                    <input
                      type="checkbox"
                      checked={options.allowWarnings}
                      onChange={(e) => onChangeOptions({ allowWarnings: e.target.checked })}
                      className="cursor-pointer accent-emerald-600"
                    />
                  </label>
                  <label className="flex cursor-pointer items-center justify-between gap-2 rounded px-1.5 py-1.5 transition-colors hover:bg-stone-100 dark:hover:bg-stone-800">
                    <span className="text-stone-700 dark:text-stone-300">--unicode-char</span>
                    <input
                      type="checkbox"
                      checked={options.unicodeChar}
                      onChange={(e) => onChangeOptions({ unicodeChar: e.target.checked })}
                      className="cursor-pointer accent-emerald-600"
                    />
                  </label>
                  <label className="flex cursor-pointer items-center justify-between gap-2 rounded px-1.5 py-1.5 transition-colors hover:bg-stone-100 dark:hover:bg-stone-800">
                    <span className="text-stone-700 dark:text-stone-300">
                      --disable-nonlinear-arithmetic
                    </span>
                    <input
                      type="checkbox"
                      checked={options.disableNonlinearArithmetic}
                      onChange={(e) =>
                        onChangeOptions({ disableNonlinearArithmetic: e.target.checked })
                      }
                      className="cursor-pointer accent-emerald-600"
                    />
                  </label>
                  <label className="flex cursor-pointer items-center justify-between gap-2 rounded px-1.5 py-1.5 transition-colors hover:bg-stone-100 dark:hover:bg-stone-800">
                    <span className="text-stone-700 dark:text-stone-300">
                      --verify-included-files
                    </span>
                    <input
                      type="checkbox"
                      checked={options.verifyIncludedFiles}
                      onChange={(e) => onChangeOptions({ verifyIncludedFiles: e.target.checked })}
                      className="cursor-pointer accent-emerald-600"
                    />
                  </label>
                  <div className="mt-2 grid grid-cols-3 gap-2 border-t border-stone-100 pt-2.5 dark:border-stone-800">
                    <label className="flex flex-col gap-1">
                      <span className="text-[10px] text-stone-500">Timeout (s)</span>
                      <input
                        type="number"
                        min={0}
                        max={120}
                        value={options.timeoutSecs}
                        onChange={(e) =>
                          onChangeOptions({ timeoutSecs: Number(e.target.value) || 0 })
                        }
                        className="rounded border border-stone-300 bg-transparent px-1.5 py-1 font-mono text-xs dark:border-stone-700"
                      />
                    </label>
                    <label className="flex flex-col gap-1">
                      <span className="text-[10px] text-stone-500">rlimit (0=off)</span>
                      <input
                        type="number"
                        min={0}
                        step={10000}
                        value={options.rlimit}
                        onChange={(e) => onChangeOptions({ rlimit: Number(e.target.value) || 0 })}
                        className="rounded border border-stone-300 bg-transparent px-1.5 py-1 font-mono text-xs dark:border-stone-700"
                      />
                    </label>
                    <label className="flex flex-col gap-1">
                      <span className="text-[10px] text-stone-500">Seed</span>
                      <input
                        type="number"
                        min={0}
                        placeholder="auto"
                        value={options.randomSeed ?? ""}
                        onChange={(e) =>
                          onChangeOptions({
                            randomSeed: e.target.value === "" ? null : Number(e.target.value),
                          })
                        }
                        className="rounded border border-stone-300 bg-transparent px-1.5 py-1 font-mono text-xs dark:border-stone-700"
                      />
                    </label>
                  </div>
                </div>
              </div>
            </>
          )}
        </div>

        <button
          type="button"
          onClick={onShare}
          title="Copy shareable permalink"
          className="inline-flex cursor-pointer items-center gap-1.5 rounded-md border border-stone-300 bg-white px-2.5 py-1.5 text-xs font-medium text-stone-700 transition hover:bg-stone-50 active:scale-[0.98] dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
        >
          {copiedShare ? (
            <>
              <Check className="h-3.5 w-3.5 text-emerald-600" />
              Copied
            </>
          ) : (
            <>
              <Share2 className="h-3.5 w-3.5" />
              <span className="hidden sm:inline">Share</span>
            </>
          )}
        </button>

        <button
          type="button"
          onClick={onOpenShortcuts}
          aria-label="Keyboard shortcuts"
          title="Keyboard shortcuts"
          className="inline-flex cursor-pointer items-center rounded-md border border-stone-300 bg-white p-1.5 text-stone-700 transition hover:bg-stone-50 active:scale-[0.98] dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
        >
          <HelpCircle className="h-3.5 w-3.5" />
        </button>

        <button
          type="button"
          onClick={onToggleTheme}
          aria-label="Toggle theme"
          title={dark ? "Switch to light theme" : "Switch to dark theme"}
          className="inline-flex cursor-pointer items-center rounded-md border border-stone-300 bg-white p-1.5 text-stone-700 transition hover:bg-stone-50 active:scale-[0.98] dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
        >
          {dark ? <Sun className="h-3.5 w-3.5" /> : <Moon className="h-3.5 w-3.5" />}
        </button>

        <a
          href="https://github.com/ontospace/bayleaf"
          target="_blank"
          rel="noreferrer"
          className="hidden cursor-pointer items-center gap-1 rounded-md px-2 py-1.5 text-xs text-stone-600 transition hover:text-stone-900 md:inline-flex dark:text-stone-400 dark:hover:text-stone-100"
        >
          GitHub
          <ExternalLink className="h-3 w-3" />
        </a>
      </div>
    </header>
  )
}

export function ActionCopyDownload({
  content,
  filename,
}: {
  content: string
  filename: string
}) {
  const [copied, setCopied] = useState(false)
  return (
    <div className="flex items-center gap-1">
      <button
        type="button"
        disabled={!content}
        onClick={async () => {
          await navigator.clipboard.writeText(content)
          setCopied(true)
          window.setTimeout(() => setCopied(false), 1200)
        }}
        className="inline-flex cursor-pointer items-center gap-1 rounded border border-stone-300 px-2 py-1 text-[11px] font-medium text-stone-700 transition hover:bg-stone-100 disabled:cursor-not-allowed disabled:opacity-40 dark:border-stone-700 dark:text-stone-200 dark:hover:bg-stone-800"
      >
        {copied ? <Check className="h-3 w-3 text-emerald-600" /> : <Copy className="h-3 w-3" />}
        {copied ? "Copied" : "Copy"}
      </button>
      <button
        type="button"
        disabled={!content}
        onClick={() => {
          const blob = new Blob([content], { type: "text/plain;charset=utf-8" })
          const url = URL.createObjectURL(blob)
          const a = document.createElement("a")
          a.href = url
          a.download = filename
          a.click()
          URL.revokeObjectURL(url)
        }}
        className="inline-flex cursor-pointer items-center gap-1 rounded border border-stone-300 px-2 py-1 text-[11px] font-medium text-stone-700 transition hover:bg-stone-100 disabled:cursor-not-allowed disabled:opacity-40 dark:border-stone-700 dark:text-stone-200 dark:hover:bg-stone-800"
      >
        <Download className="h-3 w-3" />
        Download
      </button>
    </div>
  )
}
