import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"

const here = dirname(fileURLToPath(import.meta.url))

const pkg = JSON.parse(readFileSync(join(here, "../package.json"), "utf8"))
assert.equal(pkg.name, "@ontoapp/bayleaf")
assert.equal(pkg.optionalDependencies, undefined, "single WASM-first package must not list native optionalDependencies")
assert.equal(pkg.exports["."].workerd, "./wasm/index.mjs")
assert.equal(pkg.exports["."].default, "./wasm/index.mjs")
assert.equal(pkg.exports["./wasm"].workerd, "./wasm/index.mjs")
assert.equal(pkg.exports["./wasm"].default, "./wasm/index.mjs")
assert.equal(pkg.exports["./node"].types, "./node/index.d.ts")
assert.equal(pkg.exports["./node"].default, "./node/index.mjs")
assert.deepEqual(pkg.bin, { bayleaf: "bin/bayleaf.mjs", dafny: "bin/bayleaf.mjs" })
assert.deepEqual(pkg.files, ["README.md", "bin", "node", "wasm/index.mjs", "wasm/index.d.ts", "wasm/pkg"])
assert.ok(existsSync(join(here, "../node/index.mjs")), "Node SDK entry must exist")
assert.ok(existsSync(join(here, "../bin/bayleaf.mjs")), "CLI bin wrapper must exist")
assert.ok(existsSync(join(here, "../bin/wasm-cli.mjs")), "WASM CLI fallback must exist")

const wasmEntry = readFileSync(join(here, "../wasm/index.mjs"), "utf8")
assert.ok(!wasmEntry.includes("WebAssembly.compile"), "wasm entry must not call WebAssembly.compile")
assert.ok(wasmEntry.includes("export function compileToVcsBatched"), "wasm entry must export compileToVcsBatched")
assert.ok(wasmEntry.includes("export function compileToVcsSession"), "wasm entry must export compileToVcsSession")
assert.ok(wasmEntry.includes("export function compileToVcsSessionParts"), "wasm entry must export compileToVcsSessionParts")
assert.ok(wasmEntry.includes("export function programFacts"), "wasm entry must export programFacts")
assert.ok(existsSync(join(here, "../wasm/pkg/bayleaf_wasm_bg.wasm")), "built bayleaf_wasm_bg.wasm must exist")

console.log("resolve.test.js: PASS")
