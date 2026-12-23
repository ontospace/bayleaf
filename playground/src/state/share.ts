import { strFromU8, strToU8, unzlibSync, zlibSync } from "fflate"
import { DEFAULT_OPTIONS, type PlaygroundOptions, type VirtualFile } from "../types"

const STORAGE_KEY = "bayleaf-playground:v1"

export type PersistedState = {
  files: VirtualFile[]
  activeFile: string
  options: PlaygroundOptions
}

function bytesToBase64Url(bytes: Uint8Array): string {
  let binary = ""
  const chunkSize = 0x8000
  for (let i = 0; i < bytes.length; i += chunkSize) {
    binary += String.fromCharCode(...bytes.subarray(i, i + chunkSize))
  }
  return btoa(binary).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "")
}

function base64UrlToBytes(b64: string): Uint8Array {
  const padded = b64.replaceAll("-", "+").replaceAll("_", "/")
  const padLen = (4 - (padded.length % 4)) % 4
  const binary = atob(padded + "=".repeat(padLen))
  const out = new Uint8Array(binary.length)
  for (let i = 0; i < binary.length; i++) {
    out[i] = binary.charCodeAt(i)
  }
  return out
}

function normalizeState(raw: unknown): PersistedState | null {
  if (!raw || typeof raw !== "object") return null
  const obj = raw as Record<string, unknown>
  if (!Array.isArray(obj.files) || obj.files.length === 0) return null
  const files: VirtualFile[] = []
  for (const item of obj.files) {
    if (
      item &&
      typeof item === "object" &&
      typeof (item as Record<string, unknown>).path === "string" &&
      typeof (item as Record<string, unknown>).content === "string"
    ) {
      files.push({
        path: (item as Record<string, unknown>).path as string,
        content: (item as Record<string, unknown>).content as string,
      })
    }
  }
  if (files.length === 0) return null
  const activeFile =
    typeof obj.activeFile === "string" && files.some((f) => f.path === obj.activeFile)
      ? obj.activeFile
      : files[0].path
  const rawOpts = (obj.options && typeof obj.options === "object" ? obj.options : {}) as Record<
    string,
    unknown
  >
  const options: PlaygroundOptions = {
    allowWarnings:
      typeof rawOpts.allowWarnings === "boolean"
        ? rawOpts.allowWarnings
        : DEFAULT_OPTIONS.allowWarnings,
    unicodeChar:
      typeof rawOpts.unicodeChar === "boolean" ? rawOpts.unicodeChar : DEFAULT_OPTIONS.unicodeChar,
    standardLibraries:
      typeof rawOpts.standardLibraries === "boolean"
        ? rawOpts.standardLibraries
        : DEFAULT_OPTIONS.standardLibraries,
    timeoutSecs:
      typeof rawOpts.timeoutSecs === "number" && Number.isFinite(rawOpts.timeoutSecs)
        ? Math.max(0, Math.min(120, Math.round(rawOpts.timeoutSecs)))
        : DEFAULT_OPTIONS.timeoutSecs,
    rlimit:
      typeof rawOpts.rlimit === "number" && Number.isFinite(rawOpts.rlimit)
        ? Math.max(0, Math.round(rawOpts.rlimit))
        : DEFAULT_OPTIONS.rlimit,
    randomSeed:
      typeof rawOpts.randomSeed === "number" && Number.isFinite(rawOpts.randomSeed)
        ? Math.max(0, Math.round(rawOpts.randomSeed))
        : null,
    disableNonlinearArithmetic:
      typeof rawOpts.disableNonlinearArithmetic === "boolean"
        ? rawOpts.disableNonlinearArithmetic
        : DEFAULT_OPTIONS.disableNonlinearArithmetic,
    verifyIncludedFiles:
      typeof rawOpts.verifyIncludedFiles === "boolean"
        ? rawOpts.verifyIncludedFiles
        : DEFAULT_OPTIONS.verifyIncludedFiles,
  }
  return { files, activeFile, options }
}

export function encodeShareHash(state: PersistedState): string {
  const json = JSON.stringify(state)
  const compressed = zlibSync(strToU8(json), { level: 6 })
  return `#v1=${bytesToBase64Url(compressed)}`
}

export function decodeShareHash(hash: string): PersistedState | null {
  if (!hash.startsWith("#v1=")) return null
  try {
    const encoded = hash.slice(4)
    const compressed = base64UrlToBytes(encoded)
    const json = strFromU8(unzlibSync(compressed))
    return normalizeState(JSON.parse(json))
  } catch {
    return null
  }
}

export function loadSavedState(): PersistedState | null {
  try {
    const raw = window.localStorage.getItem(STORAGE_KEY)
    if (!raw) return null
    return normalizeState(JSON.parse(raw))
  } catch {
    return null
  }
}

export function saveState(state: PersistedState) {
  try {
    window.localStorage.setItem(STORAGE_KEY, JSON.stringify(state))
  } catch {
    // Ignore storage quota errors in private browsing.
  }
}
