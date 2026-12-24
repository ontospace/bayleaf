import { closeBrackets, closeBracketsKeymap } from "@codemirror/autocomplete"
import { defaultKeymap, history, historyKeymap, indentWithTab } from "@codemirror/commands"
import { bracketMatching, defaultHighlightStyle, syntaxHighlighting } from "@codemirror/language"
import { type Diagnostic as CmDiagnostic, lintGutter, setDiagnostics } from "@codemirror/lint"
import { highlightSelectionMatches, searchKeymap } from "@codemirror/search"
import { Compartment, EditorState, RangeSetBuilder, StateEffect, StateField } from "@codemirror/state"
import { oneDark } from "@codemirror/theme-one-dark"
import {
  EditorView,
  GutterMarker,
  gutter,
  highlightActiveLine,
  hoverTooltip,
  keymap,
  lineNumbers,
} from "@codemirror/view"
import { useEffect, useRef } from "react"
import type { DafnySymbol, RichDiagnostic, VcVerificationState } from "../types"
import { dafnyLanguage } from "./dafny-lang"

export type JumpTarget = {
  file: string
  line: number
  column: number
  nonce: number
}

type GutterStatus = {
  member: string
  kind: "unverified" | "solving" | "fast-path" | "verified" | "failed" | "timeout"
  tooltip: string
}

const setGutterData = StateEffect.define<Map<number, GutterStatus>>()

class VerifyMarker extends GutterMarker {
  constructor(
    readonly status: GutterStatus,
    readonly onClickMember: (member: string) => void
  ) {
    super()
  }

  override toDOM(): HTMLElement {
    const btn = document.createElement("button")
    btn.type = "button"
    btn.className = "cm-verify-marker"
    btn.dataset.kind = this.status.kind
    btn.title = `${this.status.tooltip} — click to verify ${this.status.member}`
    btn.setAttribute("aria-label", `Verify ${this.status.member}`)
    switch (this.status.kind) {
      case "fast-path":
        btn.textContent = "⚡"
        btn.style.color = "#10b981"
        break
      case "verified":
        btn.textContent = "✓"
        btn.style.color = "#22c55e"
        break
      case "failed":
        btn.textContent = "✕"
        btn.style.color = "#ef4444"
        break
      case "timeout":
        btn.textContent = "⏱"
        btn.style.color = "#f59e0b"
        break
      case "solving":
        btn.textContent = "◌"
        btn.style.color = "#3b82f6"
        break
      default:
        btn.textContent = "▷"
        btn.style.color = "#78716c"
        break
    }
    btn.addEventListener("mousedown", (e) => {
      e.preventDefault()
      e.stopPropagation()
      this.onClickMember(this.status.member)
    })
    return btn
  }
}

const gutterDataField = StateField.define<Map<number, GutterStatus>>({
  create: () => new Map(),
  update(value, tr) {
    for (const effect of tr.effects) {
      if (effect.is(setGutterData)) return effect.value
    }
    return value
  },
})

function posToOffset(doc: EditorState["doc"], line: number, colOneBased: number): number {
  const clampedLine = Math.max(1, Math.min(doc.lines, line))
  const info = doc.line(clampedLine)
  const colOffset = Math.max(0, Math.min(info.length, colOneBased - 1))
  return info.from + colOffset
}

function normalizePath(p: string): string {
  return p.replace(/\\/g, "/").replace(/^\.\//, "")
}

type DafnyEditorProps = {
  file: string
  value: string
  dark: boolean
  diagnostics: RichDiagnostic[]
  symbols: DafnySymbol[]
  vcStates: VcVerificationState[]
  jumpTarget: JumpTarget | null
  onChange: (next: string) => void
  onVerify: () => void
  onVerifyMember: (member: string) => void
  onFormat: () => void
  onRun: () => void
  onJumpSymbol: (file: string, line: number, column: number) => void
  onCursorChange?: (line: number, column: number) => void
}

export function DafnyEditor({
  file,
  value,
  dark,
  diagnostics,
  symbols,
  vcStates,
  jumpTarget,
  onChange,
  onVerify,
  onVerifyMember,
  onFormat,
  onRun,
  onJumpSymbol,
  onCursorChange,
}: DafnyEditorProps) {
  const hostRef = useRef<HTMLDivElement | null>(null)
  const viewRef = useRef<EditorView | null>(null)
  const themeRef = useRef(new Compartment())
  const callbacksRef = useRef({
    file,
    symbols,
    onChange,
    onVerify,
    onVerifyMember,
    onFormat,
    onRun,
    onJumpSymbol,
    onCursorChange,
  })
  callbacksRef.current = {
    file,
    symbols,
    onChange,
    onVerify,
    onVerifyMember,
    onFormat,
    onRun,
    onJumpSymbol,
    onCursorChange,
  }

  useEffect(() => {
    if (!hostRef.current) return

    const verifyGutter = gutter({
      class: "cm-verify-gutter",
      markers(view) {
        const data = view.state.field(gutterDataField)
        const builder = new RangeSetBuilder<GutterMarker>()
        const lines = Array.from(data.keys()).sort((a, b) => a - b)
        for (const lineNo of lines) {
          if (lineNo < 1 || lineNo > view.state.doc.lines) continue
          const status = data.get(lineNo)
          if (!status) continue
          const info = view.state.doc.line(lineNo)
          builder.add(
            info.from,
            info.from,
            new VerifyMarker(status, (m) => callbacksRef.current.onVerifyMember(m))
          )
        }
        return builder.finish()
      },
      initialSpacer: () =>
        new VerifyMarker(
          { member: "", kind: "unverified", tooltip: "" },
          () => undefined
        ),
    })

    const symbolHover = hoverTooltip((view, pos) => {
      const word = view.state.wordAt(pos)
      if (!word) return null
      const text = view.state.doc.sliceString(word.from, word.to)
      const hit = callbacksRef.current.symbols.find(
        (s) => s.name === text || s.full_name === text
      )
      if (!hit) return null
      return {
        pos: word.from,
        end: word.to,
        above: true,
        create() {
          const dom = document.createElement("div")
          dom.className =
            "rounded-md border border-stone-300 bg-white px-2.5 py-2 font-mono text-xs text-stone-900 shadow-lg dark:border-stone-700 dark:bg-stone-900 dark:text-stone-100"
          const header = document.createElement("div")
          header.className = "mb-1 flex items-center gap-1.5"
          const badge = document.createElement("span")
          badge.className =
            "rounded bg-emerald-100 px-1.5 py-0.5 font-sans text-[9px] font-semibold uppercase tracking-wide text-emerald-800 dark:bg-emerald-950 dark:text-emerald-300"
          badge.textContent = hit.kind
          header.appendChild(badge)
          if (hit.span) {
            const loc = document.createElement("span")
            loc.className = "text-[10px] text-stone-500 dark:text-stone-400"
            loc.textContent = `${hit.span.file}:${hit.span.line}:${hit.span.column}`
            header.appendChild(loc)
          }
          dom.appendChild(header)
          const detail = document.createElement("div")
          detail.textContent = hit.detail
          dom.appendChild(detail)
          if (hit.span) {
            const hint = document.createElement("div")
            hint.className = "mt-1.5 border-t border-stone-100 pt-1 font-sans text-[10px] text-stone-400 dark:border-stone-800 dark:text-stone-500"
            hint.textContent = "⌘/Ctrl+Click or F12 to jump to definition"
            dom.appendChild(hint)
          }
          return { dom }
        },
      }
    })

    const jumpToWordAtPos = (view: EditorView, pos: number) => {
      const word = view.state.wordAt(pos)
      if (!word) return false
      const text = view.state.doc.sliceString(word.from, word.to)
      const hit = callbacksRef.current.symbols.find(
        (s) => (s.name === text || s.full_name === text) && s.span
      )
      if (!hit?.span) return false
      callbacksRef.current.onJumpSymbol(hit.span.file, hit.span.line, hit.span.column)
      return true
    }

    const shortcuts = keymap.of([
      {
        key: "Mod-Enter",
        run: () => {
          callbacksRef.current.onVerify()
          return true
        },
      },
      {
        key: "Mod-Shift-Enter",
        run: () => {
          callbacksRef.current.onRun()
          return true
        },
      },
      {
        key: "Shift-Alt-f",
        run: () => {
          callbacksRef.current.onFormat()
          return true
        },
      },
      {
        key: "F12",
        run: (view) => jumpToWordAtPos(view, view.state.selection.main.head),
      },
    ])

    const state = EditorState.create({
      doc: value,
      extensions: [
        gutterDataField,
        verifyGutter,
        lineNumbers(),
        lintGutter(),
        highlightActiveLine(),
        bracketMatching(),
        closeBrackets(),
        highlightSelectionMatches(),
        history(),
        dafnyLanguage,
        symbolHover,
        shortcuts,
        keymap.of([
          ...defaultKeymap,
          ...historyKeymap,
          ...searchKeymap,
          ...closeBracketsKeymap,
          indentWithTab,
        ]),
        EditorView.domEventHandlers({
          mousedown(event, view) {
            if (!(event.metaKey || event.ctrlKey)) return false
            const pos = view.posAtCoords({ x: event.clientX, y: event.clientY })
            if (pos === null) return false
            return jumpToWordAtPos(view, pos)
          },
        }),
        EditorView.updateListener.of((update) => {
          if (update.docChanged) {
            callbacksRef.current.onChange(update.state.doc.toString())
          }
          if (update.selectionSet || update.docChanged) {
            const head = update.state.selection.main.head
            const line = update.state.doc.lineAt(head)
            callbacksRef.current.onCursorChange?.(line.number, head - line.from + 1)
          }
        }),
        themeRef.current.of(dark ? oneDark : syntaxHighlighting(defaultHighlightStyle)),
      ],
    })

    const view = new EditorView({ state, parent: hostRef.current })
    viewRef.current = view
    return () => {
      view.destroy()
      viewRef.current = null
    }
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [])

  // Sync external document changes (file tab switch, format, example load)
  useEffect(() => {
    const view = viewRef.current
    if (!view) return
    const current = view.state.doc.toString()
    if (current !== value) {
      view.dispatch({
        changes: { from: 0, to: current.length, insert: value },
      })
    }
  }, [value, file])

  // Sync light/dark theme
  useEffect(() => {
    const view = viewRef.current
    if (!view) return
    view.dispatch({
      effects: themeRef.current.reconfigure(
        dark ? oneDark : syntaxHighlighting(defaultHighlightStyle)
      ),
    })
  }, [dark])

  // Sync live diagnostics into CodeMirror lint layer
  useEffect(() => {
    const view = viewRef.current
    if (!view) return
    const normActive = normalizePath(file)
    const cmDiags: CmDiagnostic[] = []
    for (const d of diagnostics) {
      if (d.span && normalizePath(d.span.file) !== normActive) continue
      const from = d.span ? posToOffset(view.state.doc, d.span.line, d.span.column) : 0
      const rawTo = d.span
        ? posToOffset(view.state.doc, d.span.end_line, d.span.end_column)
        : Math.min(view.state.doc.length, from + 1)
      const to = rawTo > from ? rawTo : Math.min(view.state.doc.length, from + 1)
      cmDiags.push({
        from: Math.min(from, view.state.doc.length),
        to: Math.min(to, view.state.doc.length),
        severity: d.severity,
        message: d.message,
      })
    }
    view.dispatch(setDiagnostics(view.state, cmDiags))
  }, [diagnostics, file, value])

  // Sync verification gutter icons per verifiable symbol line
  useEffect(() => {
    const view = viewRef.current
    if (!view) return
    const normActive = normalizePath(file)
    const byLine = new Map<number, GutterStatus>()

    const vcsByMember = new Map<string, VcVerificationState[]>()
    for (const vc of vcStates) {
      const list = vcsByMember.get(vc.member) ?? []
      list.push(vc)
      vcsByMember.set(vc.member, list)
    }

    for (const sym of symbols) {
      if (!sym.verifiable || !sym.span || normalizePath(sym.span.file) !== normActive) continue
      const matching =
        vcsByMember.get(sym.full_name) ??
        vcsByMember.get(sym.name) ??
        vcsByMember.get(`_module.__default.${sym.name}`) ??
        []
      if (matching.length === 0) {
        // Also check suffix match for module-scoped members.
        for (const [mName, list] of vcsByMember.entries()) {
          if (mName.endsWith(`.${sym.name}`) || mName === sym.full_name) {
            matching.push(...list)
          }
        }
      }
      if (matching.length === 0) {
        byLine.set(sym.span.line, {
          member: sym.name,
          kind: "unverified",
          tooltip: "Not verified yet",
        })
      } else if (matching.some((v) => v.status === "Errors")) {
        byLine.set(sym.span.line, {
          member: sym.name,
          kind: "failed",
          tooltip: "Verification failed",
        })
      } else if (
        matching.some((v) => v.status === "TimedOut" || v.status === "OutOfResource")
      ) {
        byLine.set(sym.span.line, {
          member: sym.name,
          kind: "timeout",
          tooltip: "Timed out or inconclusive",
        })
      } else if (matching.some((v) => v.status === "solving" || v.status === "queued")) {
        byLine.set(sym.span.line, {
          member: sym.name,
          kind: "solving",
          tooltip: "Verifying…",
        })
      } else if (matching.every((v) => v.status === "Correct" && v.solverPath === "fast-path")) {
        const steps = matching.reduce((acc, v) => acc + v.fastPathSteps, 0)
        byLine.set(sym.span.line, {
          member: sym.name,
          kind: "fast-path",
          tooltip: `Proved by pure-Rust fast path (${steps} steps)`,
        })
      } else if (matching.every((v) => v.status === "Correct")) {
        byLine.set(sym.span.line, {
          member: sym.name,
          kind: "verified",
          tooltip: "Verified",
        })
      } else {
        byLine.set(sym.span.line, {
          member: sym.name,
          kind: "timeout",
          tooltip: "Inconclusive",
        })
      }
    }

    view.dispatch({ effects: setGutterData.of(byLine) })
  }, [symbols, vcStates, file])

  // Handle jump-to-location requests
  useEffect(() => {
    const view = viewRef.current
    if (!view || !jumpTarget) return
    if (normalizePath(jumpTarget.file) !== normalizePath(file)) return
    const pos = posToOffset(view.state.doc, jumpTarget.line, jumpTarget.column)
    view.dispatch({
      selection: { anchor: pos },
      effects: EditorView.scrollIntoView(pos, { y: "center" }),
    })
    view.focus()
  }, [jumpTarget, file])

  return <div ref={hostRef} className="h-full w-full overflow-hidden" />
}
