import {
  Check,
  Code2,
  Copy,
  Download,
  ExternalLink,
  FileCode2,
  Moon,
  Play,
  Settings2,
  Share2,
  Sparkles,
  Square,
  Sun,
  Wand2,
} from "lucide-react"
import { useState } from "react"
import { PLAYGROUND_EXAMPLES } from "../examples"
import type { PlaygroundExample, PlaygroundOptions } from "../types"

type ToolbarProps = {
  version: string
  dark: boolean
  isVerifying: boolean
  isLoadingZ3: boolean
  isRunning: boolean
  copiedShare: boolean
  options: PlaygroundOptions
  onToggleTheme: () => void
  onVerify: () => void
  onCancelVerify: () => void
  onRun: () => void
  onStopRun: () => void
  onFormat: () => void
  onSelectExample: (example: PlaygroundExample) => void
  onChangeOptions: (patch: Partial<PlaygroundOptions>) => void
  onShare: () => void
}

export function Toolbar({
  version,
  dark,
  isVerifying,
  isLoadingZ3,
  isRunning,
  copiedShare,
  options,
  onToggleTheme,
  onVerify,
  onCancelVerify,
  onRun,
  onStopRun,
  onFormat,
  onSelectExample,
  onChangeOptions,
  onShare,
}: ToolbarProps) {
  const [examplesOpen, setExamplesOpen] = useState(false)
  const [settingsOpen, setSettingsOpen] = useState(false)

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
              Dafny 4.11.0 in WebAssembly
            </div>
          </div>
        </div>
      </div>

      <div className="flex flex-wrap items-center gap-1.5">
        {isVerifying ? (
          <button
            type="button"
            onClick={onCancelVerify}
            className="inline-flex items-center gap-1.5 rounded-md bg-rose-600 px-3 py-1.5 text-xs font-semibold text-white shadow-sm hover:bg-rose-500"
          >
            <Square className="h-3.5 w-3.5 fill-current" />
            {isLoadingZ3 ? "Loading Z3…" : "Cancel"}
          </button>
        ) : (
          <button
            type="button"
            onClick={onVerify}
            title="Verify (Ctrl/Cmd+Enter)"
            className="inline-flex items-center gap-1.5 rounded-md bg-emerald-600 px-3 py-1.5 text-xs font-semibold text-white shadow-sm hover:bg-emerald-500"
          >
            <Sparkles className="h-3.5 w-3.5" />
            Verify
          </button>
        )}

        {isRunning ? (
          <button
            type="button"
            onClick={onStopRun}
            className="inline-flex items-center gap-1.5 rounded-md bg-amber-600 px-2.5 py-1.5 text-xs font-semibold text-white hover:bg-amber-500"
          >
            <Square className="h-3.5 w-3.5 fill-current" />
            Stop
          </button>
        ) : (
          <button
            type="button"
            onClick={onRun}
            title="Run Main() in sandboxed JS worker (Ctrl/Cmd+Shift+Enter)"
            className="inline-flex items-center gap-1.5 rounded-md border border-stone-300 bg-white px-2.5 py-1.5 text-xs font-medium text-stone-700 hover:bg-stone-50 dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
          >
            <Play className="h-3.5 w-3.5" />
            Run
          </button>
        )}

        <button
          type="button"
          onClick={onFormat}
          title="Format active file (Shift+Alt+F)"
          className="inline-flex items-center gap-1.5 rounded-md border border-stone-300 bg-white px-2.5 py-1.5 text-xs font-medium text-stone-700 hover:bg-stone-50 dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
        >
          <Wand2 className="h-3.5 w-3.5" />
          <span className="hidden sm:inline">Format</span>
        </button>

        {/* Examples dropdown */}
        <div className="relative">
          <button
            type="button"
            onClick={() => {
              setExamplesOpen((o) => !o)
              setSettingsOpen(false)
            }}
            className="inline-flex items-center gap-1.5 rounded-md border border-stone-300 bg-white px-2.5 py-1.5 text-xs font-medium text-stone-700 hover:bg-stone-50 dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
          >
            <Code2 className="h-3.5 w-3.5" />
            Examples
          </button>
          {examplesOpen && (
            <>
              <div className="fixed inset-0 z-10" onClick={() => setExamplesOpen(false)} />
              <div className="absolute right-0 z-20 mt-1.5 w-80 overflow-hidden rounded-lg border border-stone-200 bg-white shadow-xl dark:border-stone-700 dark:bg-stone-900">
                <div className="border-b border-stone-100 px-3 py-2 text-[11px] font-semibold uppercase tracking-wider text-stone-500 dark:border-stone-800 dark:text-stone-400">
                  Curated Examples
                </div>
                <div className="max-h-96 divide-y divide-stone-100 overflow-y-auto dark:divide-stone-800">
                  {PLAYGROUND_EXAMPLES.map((ex) => (
                    <button
                      key={ex.id}
                      type="button"
                      onClick={() => {
                        onSelectExample(ex)
                        setExamplesOpen(false)
                      }}
                      className="flex w-full flex-col gap-0.5 px-3 py-2 text-left hover:bg-stone-50 dark:hover:bg-stone-800"
                    >
                      <div className="flex items-center justify-between gap-2">
                        <span className="text-xs font-semibold text-stone-900 dark:text-stone-100">
                          {ex.title}
                        </span>
                        <span className="rounded bg-emerald-100 px-1.5 py-0.5 text-[10px] font-medium text-emerald-800 dark:bg-emerald-950 dark:text-emerald-300">
                          {ex.badge}
                        </span>
                      </div>
                      <span className="text-[11px] text-stone-500 dark:text-stone-400">
                        {ex.description}
                      </span>
                    </button>
                  ))}
                </div>
              </div>
            </>
          )}
        </div>

        {/* Settings popover */}
        <div className="relative">
          <button
            type="button"
            onClick={() => {
              setSettingsOpen((o) => !o)
              setExamplesOpen(false)
            }}
            aria-label="Settings"
            className="inline-flex items-center gap-1 rounded-md border border-stone-300 bg-white px-2 py-1.5 text-xs font-medium text-stone-700 hover:bg-stone-50 dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
          >
            <Settings2 className="h-3.5 w-3.5" />
          </button>
          {settingsOpen && (
            <>
              <div className="fixed inset-0 z-10" onClick={() => setSettingsOpen(false)} />
              <div className="absolute right-0 z-20 mt-1.5 w-80 rounded-lg border border-stone-200 bg-white p-3 text-xs shadow-xl dark:border-stone-700 dark:bg-stone-900">
                <div className="mb-2.5 font-semibold text-stone-900 dark:text-stone-100">
                  Compiler &amp; Verification Options
                </div>
                <div className="space-y-2.5">
                  <label className="flex items-center justify-between gap-2">
                    <span className="text-stone-700 dark:text-stone-300">
                      --standard-libraries (bundled)
                    </span>
                    <input
                      type="checkbox"
                      checked={options.standardLibraries}
                      onChange={(e) => onChangeOptions({ standardLibraries: e.target.checked })}
                      className="accent-emerald-600"
                    />
                  </label>
                  <label className="flex items-center justify-between gap-2">
                    <span className="text-stone-700 dark:text-stone-300">--allow-warnings</span>
                    <input
                      type="checkbox"
                      checked={options.allowWarnings}
                      onChange={(e) => onChangeOptions({ allowWarnings: e.target.checked })}
                      className="accent-emerald-600"
                    />
                  </label>
                  <label className="flex items-center justify-between gap-2">
                    <span className="text-stone-700 dark:text-stone-300">--unicode-char</span>
                    <input
                      type="checkbox"
                      checked={options.unicodeChar}
                      onChange={(e) => onChangeOptions({ unicodeChar: e.target.checked })}
                      className="accent-emerald-600"
                    />
                  </label>
                  <label className="flex items-center justify-between gap-2">
                    <span className="text-stone-700 dark:text-stone-300">
                      --disable-nonlinear-arithmetic
                    </span>
                    <input
                      type="checkbox"
                      checked={options.disableNonlinearArithmetic}
                      onChange={(e) =>
                        onChangeOptions({ disableNonlinearArithmetic: e.target.checked })
                      }
                      className="accent-emerald-600"
                    />
                  </label>
                  <label className="flex items-center justify-between gap-2">
                    <span className="text-stone-700 dark:text-stone-300">
                      --verify-included-files
                    </span>
                    <input
                      type="checkbox"
                      checked={options.verifyIncludedFiles}
                      onChange={(e) => onChangeOptions({ verifyIncludedFiles: e.target.checked })}
                      className="accent-emerald-600"
                    />
                  </label>
                  <div className="grid grid-cols-3 gap-2 border-t border-stone-100 pt-2.5 dark:border-stone-800">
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
          className="inline-flex items-center gap-1.5 rounded-md border border-stone-300 bg-white px-2.5 py-1.5 text-xs font-medium text-stone-700 hover:bg-stone-50 dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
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
          onClick={onToggleTheme}
          aria-label="Toggle theme"
          className="inline-flex items-center rounded-md border border-stone-300 bg-white p-1.5 text-stone-700 hover:bg-stone-50 dark:border-stone-700 dark:bg-stone-800 dark:text-stone-200 dark:hover:bg-stone-700"
        >
          {dark ? <Sun className="h-3.5 w-3.5" /> : <Moon className="h-3.5 w-3.5" />}
        </button>

        <a
          href="https://github.com/ontospace/bayleaf"
          target="_blank"
          rel="noreferrer"
          className="hidden items-center gap-1 rounded-md px-2 py-1.5 text-xs text-stone-600 hover:text-stone-900 md:inline-flex dark:text-stone-400 dark:hover:text-stone-100"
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
        className="inline-flex items-center gap-1 rounded border border-stone-300 px-2 py-1 text-[11px] font-medium text-stone-700 hover:bg-stone-100 disabled:opacity-40 dark:border-stone-700 dark:text-stone-200 dark:hover:bg-stone-800"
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
        className="inline-flex items-center gap-1 rounded border border-stone-300 px-2 py-1 text-[11px] font-medium text-stone-700 hover:bg-stone-100 disabled:opacity-40 dark:border-stone-700 dark:text-stone-200 dark:hover:bg-stone-800"
      >
        <Download className="h-3 w-3" />
        Download
      </button>
    </div>
  )
}
