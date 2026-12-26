import type { CodegenTarget, PlaygroundOptions, TranslateResult, VirtualFile } from "../types"
import { wasmLoader } from "./wasm-module"

type CodegenWasmExports = {
  version: () => string
  translate_project: (filesJson: string, entryFile: string, target: string, optsJson: string) => string
}

export const loadBayleafCodegen = wasmLoader<CodegenWasmExports>("codegen", "bayleaf_codegen_wasm")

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
