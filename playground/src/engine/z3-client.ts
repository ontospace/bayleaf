import type {
  Counterexample,
  MemberOutcome,
  PlaygroundOptions,
  SessionCompileResult,
  SessionVc,
  VcVerificationState,
} from "../types"
import { formatCounterexample } from "./bayleaf-core"

const GLOBAL_Z3_DEFAULTS: [string, string][] = [
  ["auto_config", "false"],
  ["type_check", "true"],
  ["smt.qi.eager_threshold", "44"],
  ["smt.delay_units", "true"],
  ["model_evaluator.completion", "true"],
  ["model.completion", "true"],
  ["model.compact", "false"],
  ["smt.case_split", "3"],
  ["smt.mbqi", "false"],
  ["model.v2", "false"],
  ["pp.bv_literals", "false"],
  ["smt.arith.solver", "2"],
]

type Z3LowLevel = {
  mk_config: () => number
  del_config: (cfg: number) => void
  set_param_value: (cfg: number, key: string, val: string) => void
  global_param_set: (key: string, val: string) => void
  mk_context_rc: (cfg: number) => number
  del_context: (ctx: number) => void
  interrupt: (ctx: number) => void
  eval_smtlib2_string: (ctx: number, smt2: string) => Promise<string>
}

type Z3EmModule = {
  _malloc: (size: number) => number
  _Z3_mk_config: () => number
  _Z3_del_config: (cfg: number) => void
  _Z3_mk_context_rc: (cfg: number) => number
  _Z3_del_context: (ctx: number) => void
  _Z3_interrupt: (ctx: number) => void
  _set_noop_error_handler: (ctx: number) => void
  ccall: (
    ident: string,
    returnType: string,
    argTypes: string[],
    args: unknown[]
  ) => unknown
  async_call: (fn: () => unknown) => Promise<string>
}

type InitZ3Fn = (opts?: {
  locateFile?: (path: string) => string
  mainScriptUrlOrBlob?: string
}) => Promise<Z3EmModule>

declare global {
  interface Window {
    initZ3?: InitZ3Fn
    global?: Record<string, unknown>
  }
}

let z3Promise: Promise<Z3LowLevel> | null = null

export function isZ3Supported(): boolean {
  return (
    typeof window !== "undefined" &&
    window.crossOriginIsolated === true &&
    typeof SharedArrayBuffer !== "undefined"
  )
}

function wrapZ3Module(mod: Z3EmModule): Z3LowLevel {
  return {
    mk_config: () => mod._Z3_mk_config(),
    del_config: (cfg) => mod._Z3_del_config(cfg),
    set_param_value: (cfg, key, val) => {
      mod.ccall("Z3_set_param_value", "void", ["number", "string", "string"], [cfg, key, val])
    },
    global_param_set: (key, val) => {
      mod.ccall("Z3_global_param_set", "void", ["string", "string"], [key, val])
    },
    mk_context_rc: (cfg) => {
      const ctx = mod._Z3_mk_context_rc(cfg)
      mod._set_noop_error_handler(ctx)
      return ctx
    },
    del_context: (ctx) => mod._Z3_del_context(ctx),
    interrupt: (ctx) => mod._Z3_interrupt(ctx),
    eval_smtlib2_string: async (ctx, smt2) =>
      await mod.async_call(() =>
        mod.ccall("async_Z3_eval_smtlib2_string", "void", ["number", "string"], [ctx, smt2])
      ),
  }
}

function loadZ3Script(scriptUrl: string): Promise<InitZ3Fn> {
  if (typeof window.initZ3 === "function") {
    return Promise.resolve(window.initZ3)
  }
  return new Promise((resolve, reject) => {
    const existing = document.querySelector<HTMLScriptElement>(`script[data-bayleaf-z3="1"]`)
    if (existing) {
      existing.addEventListener("load", () => {
        if (typeof window.initZ3 === "function") resolve(window.initZ3)
        else reject(new Error("z3-built.js loaded without defining initZ3"))
      })
      existing.addEventListener("error", () =>
        reject(new Error("Failed to load z3-built.js"))
      )
      return
    }
    const script = document.createElement("script")
    script.src = scriptUrl
    script.async = true
    script.crossOrigin = "anonymous"
    script.dataset.bayleafZ3 = "1"
    script.onload = () => {
      if (typeof window.initZ3 === "function") {
        window.global = window.global ?? {}
        window.global.initZ3 = window.initZ3
        resolve(window.initZ3)
      } else {
        reject(new Error("z3-built.js loaded without defining initZ3"))
      }
    }
    script.onerror = () => reject(new Error(`Failed to load Z3 runtime from ${scriptUrl}`))
    document.head.appendChild(script)
  })
}

async function getZ3(): Promise<Z3LowLevel> {
  if (!isZ3Supported()) {
    throw new Error(
      "Z3 WASM requires cross-origin isolation (SharedArrayBuffer). Reload the page so coi-serviceworker can activate."
    )
  }
  if (!z3Promise) {
    z3Promise = (async () => {
      const z3Base = new URL(`${import.meta.env.BASE_URL}z3/`, window.location.href).href
      const scriptUrl = `${z3Base}z3-built.js`
      const initZ3 = await loadZ3Script(scriptUrl)
      const mod = await initZ3({
        locateFile: (path: string) => `${z3Base}${path}`,
        mainScriptUrlOrBlob: scriptUrl,
      })
      const api = wrapZ3Module(mod)
      for (const [k, v] of GLOBAL_Z3_DEFAULTS) {
        api.global_param_set(k, v)
      }
      return api
    })().catch((err) => {
      z3Promise = null
      throw err
    })
  }
  return z3Promise
}

function smtSym(name: string): string {
  if (/^[A-Za-z~!@$%^&*_+=<>.?/\-][A-Za-z0-9~!@$%^&*_+=<>.?/\-]*$/.test(name)) {
    return name
  }
  return `|${name.replaceAll("|", "")}|`
}

function stripTopCheckSat(smt2: string): { body: string; options: string[] } {
  const options: string[] = []
  const lines = smt2.split("\n")
  const kept: string[] = []
  for (const line of lines) {
    const trimmed = line.trim()
    if (trimmed === "(check-sat)") continue
    if (trimmed.startsWith("(set-option :print-success")) continue
    if (trimmed.startsWith("(set-option :produce-models")) continue
    if (trimmed.startsWith("(set-option :")) {
      options.push(trimmed)
      continue
    }
    kept.push(line)
  }
  return { body: kept.join("\n"), options }
}

function parseSatStatus(output: string): {
  status: "unsat" | "sat" | "unknown"
  error: string | null
} {
  let status: "unsat" | "sat" | "unknown" = "unknown"
  let error: string | null = null
  for (const rawLine of output.split("\n")) {
    const line = rawLine.trim()
    if (line.startsWith("(error ")) {
      error = line
    } else if (line === "unsat") {
      status = "unsat"
    } else if (line === "sat") {
      status = "sat"
    } else if (line === "unknown") {
      status = "unknown"
    }
  }
  if (error) return { status: "unknown", error }
  return { status, error: null }
}

function parseFailingFlags(output: string, flagNames: string[]): number[] {
  const failing: number[] = []
  for (let i = 0; i < flagNames.length; i++) {
    const sym = smtSym(flagNames[i])
    if (output.includes(`(${sym} true)`)) {
      failing.push(i)
    }
  }
  return failing
}

function parseRlimitCount(stats: string): number {
  const m = stats.match(/:rlimit-count\s+(\d+)/)
  return m ? Number(m[1]) : 0
}

function buildOptionPrefix(opts: PlaygroundOptions, extraOptions: string[] = []): string {
  const lines: string[] = []
  if (opts.timeoutSecs > 0) {
    lines.push(`(set-option :timeout ${Math.round(opts.timeoutSecs * 1000)})`)
  }
  if (opts.rlimit > 0) {
    lines.push(`(set-option :rlimit ${Math.round(opts.rlimit)})`)
  }
  if (opts.randomSeed !== null && Number.isFinite(opts.randomSeed)) {
    lines.push(`(set-option :random_seed ${Math.round(opts.randomSeed)})`)
  }
  if (opts.disableNonlinearArithmetic) {
    lines.push("(set-option :smt.arith.nl false)")
  }
  for (const opt of extraOptions) {
    if (
      opt.includes(":timeout") && opts.timeoutSecs > 0
    ) {
      continue
    }
    if (opt.includes(":rlimit") && opts.rlimit > 0) {
      continue
    }
    lines.push(opt)
  }
  return lines.join("\n")
}

function makeFreshContext(api: Z3LowLevel): number {
  const cfg = api.mk_config()
  api.set_param_value(cfg, "model", "true")
  api.set_param_value(cfg, "auto_config", "false")
  const ctx = api.mk_context_rc(cfg)
  api.del_config(cfg)
  return ctx
}

export type VerifyCallbacks = {
  onInitZ3?: () => void
  onUpdate: (states: VcVerificationState[]) => void
}

export class Z3VerificationClient {
  private activeRunId = 0
  private activeApi: Z3LowLevel | null = null
  private activeCtx: number | null = null

  cancel() {
    this.activeRunId += 1
    if (this.activeApi && this.activeCtx !== null) {
      try {
        this.activeApi.interrupt(this.activeCtx)
      } catch {
        // Ignore interrupt errors if context is already tearing down.
      }
    }
  }

  async verifySession(
    session: SessionCompileResult,
    opts: PlaygroundOptions,
    callbacks: VerifyCallbacks
  ): Promise<VcVerificationState[]> {
    this.cancel()
    const runId = this.activeRunId
    const isCancelled = () => this.activeRunId !== runId

    const states: VcVerificationState[] = session.vcs.map((vc) => ({
      vcIndex: vc.index,
      member: vc.member,
      kind: vc.kind,
      name: vc.name,
      span: vc.span,
      status: vc.proved_by_fast_path ? "Correct" : "queued",
      solverPath: vc.proved_by_fast_path ? "fast-path" : "z3",
      fastPathSteps: vc.fast_path_steps,
      durationMs: 0,
      resourceCount: 0,
      failingAssertions: [],
      counterexample: null,
      errorDetail: null,
    }))
    callbacks.onUpdate([...states])

    const pendingIndices = session.vcs
      .filter((vc) => !vc.proved_by_fast_path)
      .map((vc) => vc.index)

    if (pendingIndices.length === 0) {
      return states
    }

    if (!isZ3Supported()) {
      for (const idx of pendingIndices) {
        states[idx] = {
          ...states[idx],
          status: "Inconclusive",
          solverPath: "unavailable",
          errorDetail:
            "Z3 WASM requires cross-origin isolation (SharedArrayBuffer). Reload the page to enable Z3.",
        }
      }
      callbacks.onUpdate([...states])
      return states
    }

    callbacks.onInitZ3?.()
    const api = await getZ3()
    if (isCancelled()) return states

    this.activeApi = api
    const solved = new Set<number>()
    const pendingSet = new Set(pendingIndices)

    const runWithPreamble = session.shared_preamble.trim().length > 0
    let sharedCtx: number | null = null

    const evalVcInContext = async (
      ctx: number,
      vc: SessionVc,
      usePushPop: boolean
    ): Promise<VcVerificationState> => {
      const started = performance.now()
      const { body, options } = stripTopCheckSat(vc.smt2)
      const optHeader = buildOptionPrefix(opts, options)
      // Run (check-sat) inside (push 1) so Z3 uses its incremental solver and
      // retains counterexample models even on `unknown (incomplete quantifiers)`.
      const script = usePushPop
        ? [optHeader, "(push 1)", body, "(check-sat)"].filter(Boolean).join("\n")
        : [optHeader, body, "(push 1)", "(check-sat)"].filter(Boolean).join("\n")
      const needsPop = true

      const raw = await api.eval_smtlib2_string(ctx, script)
      if (isCancelled()) {
        if (needsPop) {
          try {
            await api.eval_smtlib2_string(ctx, "(pop 1)")
          } catch {
            // ignore
          }
        }
        return states[vc.index]
      }

      const parsed = parseSatStatus(raw)
      let outcome: MemberOutcome = "Inconclusive"
      let failingAssertions = [] as SessionVc["assertions"]
      let counterexample: Counterexample | null = null
      let errorDetail: string | null = parsed.error
      let resourceCount = 0
      let shouldExtractModel = false

      if (parsed.status === "unsat") {
        outcome = "Correct"
      } else if (parsed.status === "sat") {
        outcome = "Errors"
        shouldExtractModel = true
      } else if (!parsed.error) {
        try {
          const reason = await api.eval_smtlib2_string(ctx, "(get-info :reason-unknown)")
          if (reason.includes("timeout") || reason.includes("canceled")) {
            outcome = "TimedOut"
          } else if (reason.includes("rlimit") || reason.includes("resource")) {
            outcome = "OutOfResource"
          } else if (reason.includes("incomplete") && vc.flag_names.length <= 1) {
            outcome = "Errors"
            shouldExtractModel = true
          } else {
            errorDetail = reason.trim()
          }
        } catch {
          // ignore
        }
      }

      if (shouldExtractModel) {
        if (parsed.status === "sat" && vc.flag_names.length > 0) {
          const valQuery = `(get-value (${vc.flag_names.map(smtSym).join(" ")}))`
          const valOut = await api.eval_smtlib2_string(ctx, valQuery)
          const indices = parseFailingFlags(valOut, vc.flag_names)
          if (indices.length > 0) {
            failingAssertions = indices
              .map((i) => vc.assertions[i])
              .filter((a): a is SessionVc["assertions"][number] => Boolean(a))
          } else if (vc.assertions[0]) {
            failingAssertions = [vc.assertions[0]]
          }
        } else if (vc.assertions[0]) {
          failingAssertions = [vc.assertions[0]]
        }
        try {
          const modelOut = await api.eval_smtlib2_string(ctx, "(get-model)")
          const ce = await formatCounterexample(modelOut)
          if (ce.raw) counterexample = ce
        } catch {
          // Model extraction is best-effort.
        }
      }

      try {
        const stats = await api.eval_smtlib2_string(ctx, "(get-info :all-statistics)")
        resourceCount = parseRlimitCount(stats)
      } catch {
        // ignore
      }

      if (needsPop) {
        try {
          await api.eval_smtlib2_string(ctx, "(pop 1)")
        } catch {
          // ignore
        }
      }

      return {
        vcIndex: vc.index,
        member: vc.member,
        kind: vc.kind,
        name: vc.name,
        span: vc.span,
        status: outcome,
        solverPath: "z3",
        fastPathSteps: 0,
        durationMs: performance.now() - started,
        resourceCount,
        failingAssertions,
        counterexample,
        errorDetail,
      }
    }

    try {
      if (runWithPreamble) {
        sharedCtx = makeFreshContext(api)
        this.activeCtx = sharedCtx
        const pre = stripTopCheckSat(session.shared_preamble)
        const preHeader = buildOptionPrefix(opts, pre.options)
        const preRes = await api.eval_smtlib2_string(
          sharedCtx,
          [preHeader, pre.body].filter(Boolean).join("\n")
        )
        if (preRes.includes("(error ")) {
          api.del_context(sharedCtx)
          sharedCtx = null
          this.activeCtx = null
        }
      }

      // 1. Try disjunctive batches for quick UNSAT discharge when multiple VCs remain.
      if (sharedCtx !== null && session.batches.length > 0) {
        for (const batch of session.batches) {
          if (isCancelled()) break
          const targets = batch.vc_indices.filter((i) => pendingSet.has(i) && !solved.has(i))
          if (targets.length < 2 || !batch.uses_shared) continue

          const started = performance.now()
          const { body, options } = stripTopCheckSat(batch.smt2)
          const optHeader = buildOptionPrefix(opts, options)
          const raw = await api.eval_smtlib2_string(
            sharedCtx,
            ["(push 1)", optHeader, body, "(check-sat)"].filter(Boolean).join("\n")
          )
          try {
            await api.eval_smtlib2_string(sharedCtx, "(pop 1)")
          } catch {
            // ignore
          }
          if (isCancelled()) break
          const parsed = parseSatStatus(raw)
          if (parsed.status === "unsat") {
            const perVcMs = (performance.now() - started) / targets.length
            for (const idx of targets) {
              solved.add(idx)
              states[idx] = {
                ...states[idx],
                status: "Correct",
                solverPath: "z3-batch",
                durationMs: perVcMs,
              }
            }
            callbacks.onUpdate([...states])
          }
        }
      }

      // 2. Solve remaining VCs individually for exact failing assertions & counterexamples.
      for (const idx of pendingIndices) {
        if (isCancelled()) break
        if (solved.has(idx)) continue
        const vc = session.vcs[idx]
        if (!vc) continue

        states[idx] = { ...states[idx], status: "solving" }
        callbacks.onUpdate([...states])

        if (vc.uses_shared && sharedCtx !== null) {
          this.activeCtx = sharedCtx
          states[idx] = await evalVcInContext(sharedCtx, vc, true)
        } else {
          const freshCtx = makeFreshContext(api)
          this.activeCtx = freshCtx
          try {
            states[idx] = await evalVcInContext(freshCtx, vc, false)
          } finally {
            api.del_context(freshCtx)
            this.activeCtx = sharedCtx
          }
        }
        solved.add(idx)
        callbacks.onUpdate([...states])
      }
    } finally {
      if (sharedCtx !== null) {
        try {
          api.del_context(sharedCtx)
        } catch {
          // ignore
        }
      }
      if (this.activeRunId === runId) {
        this.activeCtx = null
      }
    }

    return states
  }
}
