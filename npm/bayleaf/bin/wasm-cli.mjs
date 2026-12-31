// WebAssembly CLI fallback for `@ontoapp/bayleaf` when no native binary is available
// or when `BAYLEAF_MODE=wasm` is set.

import { spawnSync } from "node:child_process"
import { accessSync, constants, existsSync, readFileSync, writeFileSync } from "node:fs"
import { basename, delimiter, dirname, join, relative, resolve } from "node:path"
import {
  compileProjectToVcsSessionParts,
  finalizeReport,
  formatDafny,
  resolveDafny,
  version as wasmVersion,
} from "../wasm/index.mjs"

const HELP_TEXT = `bayleaf (WebAssembly fallback) — pure-Rust drop-in replacement for Dafny

Usage:
  bayleaf [command] [options] <file.dfy>...
  dafny   [command] [options] <file.dfy>...

Commands:
  verify   Verify Dafny source files (uses fast-path prover + Z3 when needed)
  resolve  Parse and resolve Dafny source files
  format   Format a Dafny source file (--in-place to rewrite)

Environment:
  BAYLEAF_MODE=wasm         Force WebAssembly fallback instead of native binary
  BAYLEAF_PATH=<path>       Override native bayleaf executable path
  BAYLEAF_Z3_PATH=<path>    Override z3 executable for WASM verification
  BAYLEAF_CACHE_DIR=<dir>   Override native binary cache directory
  BAYLEAF_NO_DOWNLOAD=1     Skip automatic native binary download
`

function isExecutable(path) {
  try {
    accessSync(path, constants.X_OK)
    return true
  } catch {
    return false
  }
}

function findZ3Binary(explicitPath) {
  if (explicitPath) {
    const abs = resolve(explicitPath)
    return existsSync(abs) && isExecutable(abs) ? abs : null
  }
  const envOverride = process.env.BAYLEAF_Z3_PATH?.trim()
  if (envOverride) {
    const abs = resolve(envOverride)
    return existsSync(abs) && isExecutable(abs) ? abs : null
  }
  const pathEnv = process.env.PATH ?? ""
  for (const dir of pathEnv.split(delimiter)) {
    if (!dir) continue
    const candidate = join(dir, "z3")
    if (existsSync(candidate) && isExecutable(candidate)) return candidate
  }
  return null
}

function parseIncludes(source) {
  const includes = []
  let i = source.startsWith("\uFEFF") ? 1 : 0
  while (i < source.length) {
    const ch = source[i]
    const next = source[i + 1]
    if (ch === "/" && next === "/") {
      const nl = source.indexOf("\n", i + 2)
      i = nl < 0 ? source.length : nl + 1
      continue
    }
    if (ch === "/" && next === "*") {
      let depth = 1
      i += 2
      while (i < source.length && depth > 0) {
        if (source[i] === "/" && source[i + 1] === "*") {
          depth += 1
          i += 2
        } else if (source[i] === "*" && source[i + 1] === "/") {
          depth -= 1
          i += 2
        } else {
          i += 1
        }
      }
      continue
    }
    if (source.startsWith("include", i) && !/[A-Za-z0-9_']/.test(source[i - 1] ?? "") && !/[A-Za-z0-9_']/.test(source[i + 7] ?? "")) {
      let j = i + 7
      while (j < source.length && /\s/.test(source[j])) j += 1
      if (source[j] === '"') {
        const end = source.indexOf('"', j + 1)
        if (end > j) {
          includes.push(source.slice(j + 1, end))
          i = end + 1
          continue
        }
      } else if (source[j] === "@" && source[j + 1] === '"') {
        const end = source.indexOf('"', j + 2)
        if (end > j + 1) {
          includes.push(source.slice(j + 2, end))
          i = end + 1
          continue
        }
      }
    }
    i += 1
  }
  return includes
}

function loadProjectFiles(entryArg) {
  const entryAbs = resolve(entryArg)
  const visited = new Map()
  const stack = [entryAbs]
  while (stack.length > 0) {
    const abs = stack.pop()
    if (visited.has(abs)) continue
    if (!existsSync(abs)) {
      throw new Error(`file not found: ${abs}`)
    }
    const content = readFileSync(abs, "utf8")
    visited.set(abs, content)
    for (const inc of parseIncludes(content)) {
      stack.push(resolve(dirname(abs), inc))
    }
  }
  const absPaths = [...visited.keys()]
  let commonDir = dirname(entryAbs)
  for (const abs of absPaths) {
    while (commonDir !== dirname(commonDir)) {
      const rel = relative(commonDir, abs)
      if (!rel.startsWith("..") && !rel.startsWith("/")) break
      commonDir = dirname(commonDir)
    }
  }
  const files = absPaths.map((abs) => ({
    path: relative(commonDir, abs).replaceAll("\\", "/"),
    content: visited.get(abs),
  }))
  const entryFile = relative(commonDir, entryAbs).replaceAll("\\", "/")
  return { files, entryFile, entryAbs }
}

function formatDiagnostic(diag) {
  const label = diag.severity === "warning" ? "Warning" : diag.severity === "info" ? "Info" : "Error"
  if (diag.span) {
    return `${diag.span.file}(${diag.span.line},${diag.span.column}): ${label}: ${diag.message}`
  }
  return `${label}: ${diag.message}`
}

function splitFlagValue(arg) {
  const eq = arg.indexOf("=")
  const colon = arg.indexOf(":")
  const idx = eq >= 0 && (colon < 0 || eq < colon) ? eq : colon
  if (idx < 0) return [arg, null]
  return [arg.slice(0, idx), arg.slice(idx + 1)]
}

function parseVerifyArgs(args) {
  const opts = {
    allow_warnings: false,
    unicode_char: true,
    standard_libraries: false,
    timeout_secs: 10,
    verify_included_files: false,
  }
  const files = []
  let solverPath = null
  let logFormat = null
  let extractCounterexample = false
  let allowDeprecation = false

  for (let i = 0; i < args.length; i += 1) {
    const raw = args[i]
    if (raw === "--") {
      files.push(...args.slice(i + 1))
      break
    }
    if (!raw.startsWith("-")) {
      files.push(raw)
      continue
    }
    const [flag, inlineVal] = splitFlagValue(raw)
    const takeVal = () => (inlineVal !== null ? inlineVal : args[++i])

    switch (flag) {
      case "--standard-libraries":
        opts.standard_libraries = true
        break
      case "--verification-time-limit":
        opts.timeout_secs = Math.max(1, Number(takeVal()) || 10)
        break
      case "--unicode-char":
        opts.unicode_char = takeVal() !== "false"
        break
      case "--allow-warnings":
        opts.allow_warnings = inlineVal === null ? true : inlineVal !== "false"
        break
      case "--allow-deprecation":
        allowDeprecation = true
        break
      case "--verify-included-files":
        opts.verify_included_files = true
        break
      case "--disable-nonlinear-arithmetic":
        opts.disable_nonlinear_arithmetic = true
        break
      case "--extract-counterexample":
        extractCounterexample = true
        break
      case "--rlimit":
      case "--resource-limit":
        opts.rlimit = Math.max(1, Number(takeVal()) || 0)
        break
      case "--isolate-assertions":
      case "--no-verify":
      case "--warn-shadowing":
      case "--warn-missing-constructor-parentheses":
      case "--type-system-refresh":
      case "--general-newtypes":
      case "--general-traits":
      case "--fast-smt":
        if (flag === "--general-traits" && inlineVal === null && args[i + 1] && !args[i + 1].startsWith("-")) {
          i += 1
        }
        break
      case "--boogie": {
        const val = takeVal() ?? ""
        const m = val.match(/-randomSeed:(\d+)/)
        if (m) opts.random_seed = Number(m[1])
        break
      }
      case "--solver-option": {
        const val = takeVal() ?? ""
        const m = val.match(/smt\.random_seed=(\d+)/)
        if (m) opts.random_seed = Number(m[1])
        break
      }
      case "--solver-path":
        solverPath = takeVal() ?? null
        break
      case "--log-format":
        logFormat = takeVal() ?? null
        break
      default:
        break
    }
  }
  return { opts, files, solverPath, logFormat, extractCounterexample, allowDeprecation }
}

function parseLogFormatSpec(spec) {
  if (!spec) return null
  const parts = spec.split(";")
  const format = parts[0]?.toLowerCase()
  if (format !== "json") return null
  let target = "-"
  for (const part of parts.slice(1)) {
    const m = part.match(/^LogFileName=(.+)$/i)
    if (m) target = m[1]
  }
  return { format: "json", target }
}

function parseZ3Output(stdout) {
  const lines = stdout.split(/\r?\n/).map((l) => l.trim()).filter(Boolean)
  for (const line of lines) {
    if (line === "unsat") return "Unsat"
    if (line === "sat") return "Sat"
    if (line === "unknown") return "Unknown"
  }
  return "Unknown"
}

function runExternalZ3(z3Bin, smt2, opts) {
  const args = ["-smt2", "-in", `-T:${opts.timeout_secs ?? 10}`]
  if (opts.rlimit) args.push(`rlimit=${opts.rlimit}`)
  if (opts.random_seed !== undefined) args.push(`smt.random_seed=${opts.random_seed}`)
  const start = performance.now()
  const res = spawnSync(z3Bin, args, {
    input: smt2,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    timeout: ((opts.timeout_secs ?? 10) + 5) * 1000,
  })
  const durationMicros = Math.round((performance.now() - start) * 1000)
  if (res.error) {
    if (res.error.code === "ETIMEDOUT") {
      return { status: "TimedOut", durationMicros, counterexampleRaw: "" }
    }
    throw res.error
  }
  const stdout = res.stdout ?? ""
  const status = parseZ3Output(stdout)
  return {
    status: status === "Unknown" && /timeout/i.test(stdout + (res.stderr ?? "")) ? "TimedOut" : status,
    durationMicros,
    counterexampleRaw: status === "Sat" ? stdout : "",
  }
}

async function runZ3WasmFallback(smt2, opts) {
  const mod = await import("z3-solver")
  const { Context } = await mod.init()
  const ctx = new Context("bayleaf")
  const solver = new ctx.Solver()
  if (opts.timeout_secs) solver.set("timeout", opts.timeout_secs * 1000)
  if (opts.rlimit) solver.set("rlimit", opts.rlimit)
  if (opts.random_seed !== undefined) solver.set("random_seed", opts.random_seed)
  solver.fromString(smt2)
  const start = performance.now()
  const check = await solver.check()
  const durationMicros = Math.round((performance.now() - start) * 1000)
  if (check === "unsat") return { status: "Unsat", durationMicros, counterexampleRaw: "" }
  if (check === "sat") return { status: "Sat", durationMicros, counterexampleRaw: solver.model().toString() }
  return { status: "Unknown", durationMicros, counterexampleRaw: "" }
}

const OUTCOME_BY_STATUS = new Map([
  ["Unsat", "Correct"],
  ["Sat", "Errors"],
  ["TimedOut", "TimedOut"],
  ["OutOfResource", "OutOfResource"],
])

async function cmdVerify(rawArgs) {
  const { opts, files: inputFiles, solverPath, logFormat } = parseVerifyArgs(rawArgs)
  if (inputFiles.length === 0) {
    process.stderr.write("error: verify requires at least one .dfy file\n")
    return 2
  }
  const z3Bin = findZ3Binary(solverPath)
  const logSpec = parseLogFormatSpec(logFormat)
  let totalVerified = 0
  let totalErrors = 0
  let hadToolError = false

  for (const inputFile of inputFiles) {
    let loaded
    try {
      loaded = loadProjectFiles(inputFile)
    } catch (err) {
      process.stderr.write(`error: ${err instanceof Error ? err.message : String(err)}\n`)
      return 2
    }

    let sharedPreamble = ""
    let diagnostics = []
    const vcs = []
    const status = compileProjectToVcsSessionParts(loaded.files, loaded.entryFile, opts, (part) => {
      if ("shared_preamble" in part) {
        sharedPreamble = part.shared_preamble
        diagnostics = part.diagnostics ?? []
      } else if (part.vcs) {
        vcs.push(...part.vcs)
      }
    })
    const allDiags = diagnostics.length > 0 ? diagnostics : (status.diagnostics ?? [])
    for (const d of allDiags) {
      if (d.severity === "error" || !opts.allow_warnings) {
        process.stdout.write(`${formatDiagnostic(d)}\n`)
      }
    }
    if (!status.ok || !status.complete) {
      return 2
    }

    const verdicts = []
    for (const vc of vcs) {
      if (vc.proved_by_fast_path) {
        totalVerified += 1
        verdicts.push({
          member: vc.member,
          kind: vc.kind,
          outcome: "Correct",
          durationMicros: 0,
          resourceCount: 0,
          message: "",
          counterexampleRaw: "",
          line: vc.span?.line ?? 1,
          column: vc.span?.column ?? 1,
        })
        continue
      }

      const fullSmt2 = vc.uses_shared && sharedPreamble ? `${sharedPreamble}\n${vc.smt2}` : vc.smt2
      let res
      if (z3Bin) {
        res = runExternalZ3(z3Bin, fullSmt2, opts)
      } else {
        try {
          res = await runZ3WasmFallback(fullSmt2, opts)
        } catch {
          process.stderr.write(
            "error: this proof requires Z3, but neither native bayleaf nor z3 (nor z3-solver) is available. " +
              "Allow native download (unset BAYLEAF_MODE/BAYLEAF_NO_DOWNLOAD) or put z3 on PATH.\n"
          )
          return 2
        }
      }

      const outcome = OUTCOME_BY_STATUS.get(res.status) ?? "Inconclusive"
      const meta = vc.assertions?.[0]
      if (outcome === "Correct") {
        totalVerified += 1
      } else {
        totalErrors += 1
        const line = meta?.span?.line ?? vc.span?.line ?? 1
        const col = meta?.span?.column ?? vc.span?.column ?? 1
        const msg = meta?.message ?? `verification ${outcome.toLowerCase()}`
        process.stdout.write(`${loaded.entryFile}(${line},${col}): Error: ${msg}\n`)
      }
      verdicts.push({
        member: vc.member,
        kind: vc.kind,
        outcome,
        durationMicros: res.durationMicros ?? 0,
        resourceCount: 0,
        message: outcome === "Errors" ? (meta?.message ?? "assertion could not be proved") : "",
        counterexampleRaw: res.counterexampleRaw ?? "",
        line: meta?.span?.line ?? vc.span?.line ?? 1,
        column: meta?.span?.column ?? vc.span?.column ?? 1,
      })
    }

    if (logSpec) {
      const report = finalizeReport(loaded.entryFile, verdicts)
      const json = `${JSON.stringify(report)}\n`
      if (logSpec.target === "-") {
        process.stdout.write(json)
      } else {
        writeFileSync(resolve(logSpec.target), json, "utf8")
      }
    }
  }

  if (hadToolError) return 2
  process.stdout.write(`\nDafny program verifier finished with ${totalVerified} verified, ${totalErrors} errors\n`)
  return totalErrors > 0 ? 4 : 0
}

function cmdResolve(rawArgs) {
  const files = rawArgs.filter((a) => !a.startsWith("-"))
  if (files.length === 0) {
    process.stderr.write("error: resolve requires at least one .dfy file\n")
    return 2
  }
  let ok = true
  for (const file of files) {
    const abs = resolve(file)
    if (!existsSync(abs)) {
      process.stderr.write(`error: file not found: ${abs}\n`)
      return 2
    }
    const res = resolveDafny(readFileSync(abs, "utf8"), basename(abs))
    for (const d of res.diagnostics ?? []) {
      process.stdout.write(`${formatDiagnostic(d)}\n`)
    }
    if (!res.ok) ok = false
  }
  return ok ? 0 : 2
}

function cmdFormat(rawArgs) {
  const inPlace = rawArgs.includes("--in-place")
  const files = rawArgs.filter((a) => !a.startsWith("-"))
  if (files.length === 0) {
    process.stderr.write("error: format requires a .dfy file\n")
    return 2
  }
  for (const file of files) {
    const abs = resolve(file)
    if (!existsSync(abs)) {
      process.stderr.write(`error: file not found: ${abs}\n`)
      return 2
    }
    const res = formatDafny(readFileSync(abs, "utf8"))
    if (!res.ok) {
      for (const d of res.diagnostics ?? []) {
        process.stdout.write(`${formatDiagnostic(d)}\n`)
      }
      return 2
    }
    if (inPlace) {
      writeFileSync(abs, res.formatted, "utf8")
    } else {
      process.stdout.write(res.formatted)
    }
  }
  return 0
}

export async function runWasmCli(args) {
  if (args.length === 0 || args.includes("--help") || args.includes("-h")) {
    process.stdout.write(HELP_TEXT)
    return 0
  }
  if (args[0] === "--version" || args[0] === "-v") {
    process.stdout.write(`${wasmVersion()}\n`)
    return 0
  }
  const [sub, ...rest] = args
  if (sub === "verify") return cmdVerify(rest)
  if (sub === "resolve") return cmdResolve(rest)
  if (sub === "format") return cmdFormat(rest)
  if (sub === "smt") {
    process.stderr.write(
      "error: bayleaf smt requires the native bayleaf binary (bundled automatically unless BAYLEAF_MODE=wasm)\n"
    )
    return 2
  }
  if (sub.endsWith(".dfy") || sub.startsWith("-")) return cmdVerify(args)
  process.stderr.write(`error: unsupported command in WASM fallback: ${sub}\n`)
  return 2
}
