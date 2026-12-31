#!/usr/bin/env node
// Native-first CLI wrapper for `@ontoapp/bayleaf` (exposes both `bayleaf` and `dafny`).
//
// Resolution order (unless `BAYLEAF_MODE=wasm`):
//   1. `BAYLEAF_PATH` environment override (fails loudly if missing/unexecutable)
//   2. Version-pinned cached binary (`$BAYLEAF_CACHE_DIR` or `~/.cache/bayleaf/v<ver>/<target>/bayleaf`)
//   3. Another native (non-script) `bayleaf` executable on `PATH`
//   4. First-run download from GitHub Releases (SHA-256 verified before extraction)
//   5. Automatic fallback to bundled `@ontoapp/bayleaf` WebAssembly (`./wasm-cli.mjs`)

import { spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import {
  accessSync,
  chmodSync,
  constants,
  existsSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readFileSync,
  readSync,
  closeSync,
  realpathSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs"
import { homedir } from "node:os"
import { basename, delimiter, dirname, join, resolve } from "node:path"
import { fileURLToPath } from "node:url"

const HERE = dirname(fileURLToPath(import.meta.url))
const PKG = JSON.parse(readFileSync(join(HERE, "../package.json"), "utf8"))
const VERSION = PKG.version
const SELF_PATH = safeRealpath(fileURLToPath(import.meta.url))
const TARGET_MAP = new Map([
  ["darwin-arm64", "aarch64-apple-darwin"],
  ["darwin-x64", "x86_64-apple-darwin"],
  ["linux-x64", "x86_64-unknown-linux-gnu"],
  ["linux-arm64", "aarch64-unknown-linux-gnu"],
])

function safeRealpath(path) {
  try {
    return realpathSync(path)
  } catch {
    return path
  }
}

function isExecutable(path) {
  try {
    accessSync(path, constants.X_OK)
    return true
  } catch {
    return false
  }
}

function isScriptWrapper(path) {
  let fd
  try {
    fd = openSync(path, "r")
    const buf = Buffer.alloc(2)
    const read = readSync(fd, buf, 0, 2, 0)
    return read === 2 && buf[0] === 0x23 && buf[1] === 0x21 // "#!"
  } catch {
    return false
  } finally {
    if (fd !== undefined) closeSync(fd)
  }
}

function cacheRoot() {
  const override = process.env.BAYLEAF_CACHE_DIR?.trim()
  if (override) return resolve(override)
  const xdg = process.env.XDG_CACHE_HOME?.trim()
  return join(xdg || join(homedir(), ".cache"), "bayleaf")
}

function findNativeOnPath() {
  const pathEnv = process.env.PATH ?? ""
  for (const dir of pathEnv.split(delimiter)) {
    if (!dir) continue
    const candidate = join(dir, "bayleaf")
    if (!existsSync(candidate) || !isExecutable(candidate)) continue
    const real = safeRealpath(candidate)
    if (real === SELF_PATH) continue
    if (isScriptWrapper(real)) continue
    return candidate
  }
  return null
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

async function downloadNativeBinary(target, cachedBin) {
  const base = (
    process.env.BAYLEAF_DOWNLOAD_BASE?.trim() ||
    `https://github.com/ontospace/bayleaf/releases/download/v${VERSION}`
  ).replace(/\/+$/, "")
  const archiveName = `bayleaf-${target}.tar.gz`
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

  const destDir = dirname(cachedBin)
  mkdirSync(destDir, { recursive: true })
  const tmpDir = mkdtempSync(join(destDir, ".tmp-"))
  try {
    const tarball = join(tmpDir, archiveName)
    writeFileSync(tarball, bytes)
    const tar = spawnSync("tar", ["-xzf", tarball, "-C", tmpDir], { stdio: "pipe" })
    if (tar.error || tar.status !== 0) {
      const detail = tar.error?.message ?? tar.stderr?.toString().trim() ?? `exit ${tar.status}`
      throw new Error(`failed to extract ${archiveName}: ${detail}`)
    }
    const extracted = join(tmpDir, "bayleaf")
    if (!existsSync(extracted)) {
      throw new Error(`archive ${archiveName} did not contain a bayleaf executable`)
    }
    chmodSync(extracted, 0o755)
    try {
      renameSync(extracted, cachedBin)
    } catch (err) {
      if (!existsSync(cachedBin)) throw err
    }
    return cachedBin
  } finally {
    rmSync(tmpDir, { recursive: true, force: true })
  }
}

async function resolveNativeBinary() {
  const override = process.env.BAYLEAF_PATH?.trim()
  if (override) {
    const resolved = resolve(override)
    if (!existsSync(resolved) || !isExecutable(resolved)) {
      process.stderr.write(`error: BAYLEAF_PATH does not point to an executable file: ${override}\n`)
      process.exit(2)
    }
    return resolved
  }

  const target = TARGET_MAP.get(`${process.platform}-${process.arch}`)
  const cachedBin = target ? join(cacheRoot(), `v${VERSION}`, target, "bayleaf") : null
  if (cachedBin && existsSync(cachedBin) && isExecutable(cachedBin)) {
    return cachedBin
  }

  const onPath = findNativeOnPath()
  if (onPath) return onPath

  if (target && cachedBin && process.env.BAYLEAF_NO_DOWNLOAD !== "1") {
    try {
      return await downloadNativeBinary(target, cachedBin)
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err)
      process.stderr.write(`warning: native bayleaf unavailable (${msg}); falling back to WASM\n`)
    }
  }
  return null
}

async function main() {
  const rawName = basename(process.argv[1] ?? "bayleaf")
  const argv0 = rawName === "dafny" ? "dafny" : "bayleaf"
  const args = process.argv.slice(2)

  if (process.env.BAYLEAF_MODE !== "wasm") {
    const nativeBin = await resolveNativeBinary()
    if (nativeBin) {
      const res = spawnSync(nativeBin, args, { stdio: "inherit", argv0 })
      if (res.error) {
        process.stderr.write(`error: failed to run native bayleaf (${nativeBin}): ${res.error.message}\n`)
        process.exit(2)
      }
      if (res.signal) {
        process.kill(process.pid, res.signal)
      }
      process.exit(res.status ?? 1)
    }
  }

  const { runWasmCli } = await import("./wasm-cli.mjs")
  const code = await runWasmCli(args, argv0)
  process.exit(code)
}

main().catch((err) => {
  const msg = err instanceof Error ? err.message : String(err)
  process.stderr.write(`error: ${msg}\n`)
  process.exit(2)
})
