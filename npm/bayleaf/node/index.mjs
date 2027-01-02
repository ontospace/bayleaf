// In-process Node.js and Bun N-API v8 SDK for `@ontoapp/bayleaf/node`.
//
// Resolution order:
//   1. `BAYLEAF_NATIVE_ADDON_PATH` override (fails / reports unavailable if missing)
//   2. Version-pinned cached addon (`$BAYLEAF_CACHE_DIR` or `~/.cache/bayleaf/v<ver>/<target>/bayleaf.node`)
//   3. Auto-download SHA-256-verified `bayleaf-node-<target>.tar.gz` from GitHub Releases
//      (unless `BAYLEAF_NO_DOWNLOAD=1` or `BAYLEAF_MODE=wasm`)

import { spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs"
import { createRequire } from "node:module"
import { homedir } from "node:os"
import { dirname, join, resolve } from "node:path"
import { fileURLToPath } from "node:url"

const HERE = dirname(fileURLToPath(import.meta.url))
const PKG = JSON.parse(readFileSync(join(HERE, "../package.json"), "utf8"))
const VERSION = PKG.version
const require = createRequire(import.meta.url)

const TARGET_MAP = new Map([
  ["darwin-arm64", "aarch64-apple-darwin"],
  ["darwin-x64", "x86_64-apple-darwin"],
  ["linux-x64", "x86_64-unknown-linux-gnu"],
  ["linux-arm64", "aarch64-unknown-linux-gnu"],
])

let cachedAddon = null
let cachedAddonPath = null

function cacheRoot() {
  const override = process.env.BAYLEAF_CACHE_DIR?.trim()
  if (override) return resolve(override)
  const xdg = process.env.XDG_CACHE_HOME?.trim()
  return join(xdg || join(homedir(), ".cache"), "bayleaf")
}

function currentTarget() {
  return TARGET_MAP.get(`${process.platform}-${process.arch}`) ?? null
}

function cachedAddonFile(target) {
  return join(cacheRoot(), `v${VERSION}`, target, "bayleaf.node")
}

function resolveExistingAddonPath() {
  const override = process.env.BAYLEAF_NATIVE_ADDON_PATH?.trim()
  if (override) {
    const abs = resolve(override)
    return existsSync(abs) ? abs : null
  }
  const target = currentTarget()
  if (!target) return null
  const candidate = cachedAddonFile(target)
  return existsSync(candidate) ? candidate : null
}

function parseExpectedSha256(text) {
  const first = text.trim().split(/\s+/)[0]?.toLowerCase() ?? ""
  return /^[0-9a-f]{64}$/.test(first) ? first : null
}

async function fetchWithTimeout(url, timeoutMs = 30_000) {
  const res = await fetch(url, { signal: AbortSignal.timeout(timeoutMs) })
  if (!res.ok) {
    throw new Error(`HTTP ${res.status} for ${url}`)
  }
  return res
}

async function downloadAddon(target, destPath) {
  const base = (
    process.env.BAYLEAF_DOWNLOAD_BASE?.trim() ||
    `https://github.com/ontospace/bayleaf/releases/download/v${VERSION}`
  ).replace(/\/+$/, "")
  const archiveName = `bayleaf-node-${target}.tar.gz`
  const archiveUrl = `${base}/${archiveName}`
  const checksumUrl = `${archiveUrl}.sha256`

  const [checksumRes, archiveRes] = await Promise.all([
    fetchWithTimeout(checksumUrl),
    fetchWithTimeout(archiveUrl),
  ])
  const expectedSha = parseExpectedSha256(await checksumRes.text())
  if (!expectedSha) {
    throw new Error(`invalid SHA-256 digest in ${checksumUrl}`)
  }

  const bytes = Buffer.from(await archiveRes.arrayBuffer())
  const actualSha = createHash("sha256").update(bytes).digest("hex")
  if (actualSha !== expectedSha) {
    throw new Error(`SHA-256 mismatch for ${archiveName}: expected ${expectedSha}, got ${actualSha}`)
  }

  const destDir = dirname(destPath)
  mkdirSync(destDir, { recursive: true })
  const tmpDir = mkdtempSync(join(destDir, ".tmp-node-"))
  try {
    const tarball = join(tmpDir, archiveName)
    writeFileSync(tarball, bytes)
    const tar = spawnSync("tar", ["-xzf", tarball, "-C", tmpDir], { stdio: "pipe" })
    if (tar.error || tar.status !== 0) {
      const detail = tar.error?.message ?? tar.stderr?.toString().trim() ?? `exit ${tar.status}`
      throw new Error(`failed to extract ${archiveName}: ${detail}`)
    }
    const extracted = join(tmpDir, "bayleaf.node")
    if (!existsSync(extracted)) {
      throw new Error(`archive ${archiveName} did not contain bayleaf.node`)
    }
    try {
      renameSync(extracted, destPath)
    } catch (err) {
      if (!existsSync(destPath)) throw err
    }
    return destPath
  } finally {
    rmSync(tmpDir, { recursive: true, force: true })
  }
}

function loadAddonSync() {
  const path = resolveExistingAddonPath()
  if (!path) {
    const override = process.env.BAYLEAF_NATIVE_ADDON_PATH?.trim()
    if (override) {
      throw new Error(`BAYLEAF_NATIVE_ADDON_PATH does not exist: ${override}`)
    }
    throw new Error(
      "bayleaf native addon is not cached locally yet; call verifyDafny() or solveSmt2() first or set BAYLEAF_NATIVE_ADDON_PATH"
    )
  }
  if (cachedAddon && cachedAddonPath === path) {
    return cachedAddon
  }
  const addon = require(path)
  cachedAddon = addon
  cachedAddonPath = path
  return addon
}

async function ensureAddon() {
  const override = process.env.BAYLEAF_NATIVE_ADDON_PATH?.trim()
  if (override) {
    const abs = resolve(override)
    if (!existsSync(abs)) {
      throw new Error(`BAYLEAF_NATIVE_ADDON_PATH does not exist: ${override}`)
    }
    return loadAddonSync()
  }

  const existing = resolveExistingAddonPath()
  if (existing) {
    return loadAddonSync()
  }

  if (process.env.BAYLEAF_MODE === "wasm") {
    throw new Error("bayleaf native addon is disabled when BAYLEAF_MODE=wasm")
  }
  if (process.env.BAYLEAF_NO_DOWNLOAD === "1") {
    throw new Error("bayleaf native addon is not cached and BAYLEAF_NO_DOWNLOAD=1")
  }
  const target = currentTarget()
  if (!target) {
    throw new Error(`unsupported platform for bayleaf native addon: ${process.platform}-${process.arch}`)
  }
  const destPath = cachedAddonFile(target)
  await downloadAddon(target, destPath)
  return loadAddonSync()
}

export function isNativeAddonAvailable() {
  return resolveExistingAddonPath() !== null
}

async function runNative(method, source, opts) {
  const addon = await ensureAddon()
  const { signal, ...settings } = opts ?? {}
  const optsJson = opts ? JSON.stringify(settings) : undefined
  if (signal == null) {
    return JSON.parse(await addon[method](source, optsJson))
  }

  const cancelled = (durationMs) => ({
    ...(method === "verifyDafny"
      ? { ok: false, status: "Inconclusive", members: [], counterexample: null, assertionCount: 0 }
      : { status: "unknown", model: null }),
    reason: "cancelled",
    durationMs,
    solverVersion: addon.z3Version(),
  })
  if (signal.aborted) return cancelled(0)
  if (typeof addon.SolveCancellation?.prototype?.[method] !== "function") {
    throw new Error(`${method} cancellation requires a matching Bayleaf native addon`)
  }
  const request = new addon.SolveCancellation()
  const cancel = () => request.cancel()
  signal.addEventListener("abort", cancel, { once: true })
  try {
    const result = JSON.parse(await request[method](source, optsJson))
    // The signal can arrive after the worker finishes but before JS gets the result.
    return signal.aborted ? cancelled(result.durationMs) : result
  } finally {
    signal.removeEventListener("abort", cancel)
  }
}

export function verifyDafny(source, opts) {
  return runNative("verifyDafny", source, opts)
}

export function solveSmt2(smt2, opts) {
  return runNative("solveSmt2", smt2, opts)
}

/** List comment and literal ranges with half-open JavaScript offsets. */
export function sourceRanges(source) {
  return JSON.parse(loadAddonSync().sourceRanges(source))
}

/**
 * Parse an in-memory Dafny file and describe its members, specifications, proof statements and
 * attributes. Like `z3Version`, this needs an addon that is already on disk.
 */
export function programFacts(source, filename = "model.dfy", opts) {
  const optsJson = opts ? JSON.stringify(opts) : undefined
  return JSON.parse(loadAddonSync().programFacts(source, filename, optsJson))
}

export function z3Version() {
  return loadAddonSync().z3Version()
}

export function bayleafVersion() {
  return loadAddonSync().bayleafVersion()
}
