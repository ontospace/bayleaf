import type { CodegenTarget, PlaygroundOptions, TranslateResult, VirtualFile } from "../types"

type CodegenWasmExports = {
  default: (init?: { module_or_path?: string | URL } | string | URL) => Promise<unknown>
  version: () => string
  translate_project: (filesJson: string, entryFile: string, target: string, optsJson: string) => string
}

let modulePromise: Promise<CodegenWasmExports> | null = null

export function loadBayleafCodegen(): Promise<CodegenWasmExports> {
  if (!modulePromise) {
    modulePromise = (async () => {
      const url = `${import.meta.env.BASE_URL}wasm/codegen/bayleaf_codegen_wasm.js`
      const mod = (await import(/* @vite-ignore */ url)) as CodegenWasmExports
      await mod.default({
        module_or_path: `${import.meta.env.BASE_URL}wasm/codegen/bayleaf_codegen_wasm_bg.wasm`,
      })
      return mod
    })().catch((err) => {
      modulePromise = null
      throw err
    })
  }
  return modulePromise
}

export async function translateProject(
  files: VirtualFile[],
  entryFile: string,
  target: CodegenTarget,
  opts: PlaygroundOptions,
  testMode = false
): Promise<TranslateResult> {
  const wasm = await loadBayleafCodegen()
  const optsJson = JSON.stringify({
    allow_warnings: opts.allowWarnings,
    unicode_char: opts.unicodeChar,
    standard_libraries: opts.standardLibraries,
    test_mode: testMode,
    optimize_erasable_datatype_wrappers: true,
  })
  return JSON.parse(wasm.translate_project(JSON.stringify(files), entryFile, target, optsJson))
}
