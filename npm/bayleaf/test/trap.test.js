// A trap in the WASM module is an error with a clear text, and the next call works.
//
// Each scenario runs in its own process, because it breaks the instance of the module.
import assert from "node:assert/strict"
import { spawnSync } from "node:child_process"
import { existsSync, readFileSync } from "node:fs"
import { registerHooks } from "node:module"
import { fileURLToPath } from "node:url"
import { setFlagsFromString } from "node:v8"
import { runInNewContext } from "node:vm"

const SOURCE = "method Inc(x: int) returns (y: int) requires x >= 0 ensures y > x { y := x + 1; }"
const WASM_URL = new URL("../wasm/pkg/bayleaf_wasm_bg.wasm", import.meta.url)

/** Load the wrapper and the exports of its first instance. */
async function load({ asModule = false, noFileSystem = false } = {}) {
  let first = null
  if (asModule) {
    // As in Workers: the import gives a compiled module, not an instance.
    globalThis.testModule = new WebAssembly.Module(readFileSync(WASM_URL))
    registerHooks({
      load: (url, context, next) =>
        url.endsWith(".wasm")
          ? { format: "module", source: "export default globalThis.testModule", shortCircuit: true }
          : next(url, context),
    })
    const { Instance } = WebAssembly
    WebAssembly.Instance = function (...args) {
      const instance = new Instance(...args)
      first ??= instance.exports
      return instance
    }
  } else {
    first = await import(WASM_URL.href)
  }
  if (noFileSystem) process.getBuiltinModule = undefined
  const bayleaf = await import("../wasm/index.mjs")
  return { bayleaf, first }
}

/** Leave no free memory for a source of 8 MB. */
function fillMemory({ memory }) {
  const used = memory.buffer.byteLength / 65536
  for (let pages = 65536 - used; pages >= 1; pages = Math.floor(pages / 2)) {
    try {
      memory.grow(pages)
    } catch {
      // The host limit is lower: try a smaller step.
    }
  }
}

const LARGE_SOURCE = `// ${"x".repeat(8_000_000)}\n${SOURCE}`
const TOO_LARGE = /too large for the WebAssembly memory \(\d+ MiB in use\)/

function assertWorks(bayleaf) {
  assert.equal(bayleaf.compileToVcsSession(SOURCE).vcs.length, 1)
  assert.equal(bayleaf.resolveDafny("method M( {").ok, false)
}

const scenarios = {
  async fullMemory() {
    const { bayleaf, first } = await load()
    assertWorks(bayleaf)
    fillMemory(first)
    assert.throws(() => bayleaf.compileToVcs(LARGE_SOURCE), (error) => {
      assert.match(error.message, TOO_LARGE)
      assert.ok(error.cause instanceof WebAssembly.RuntimeError)
      return true
    })
    assertWorks(bayleaf)
    assert.equal(bayleaf.compileToVcs(LARGE_SOURCE).vcs.length, 1)
  },

  async fullMemoryInWorkers() {
    const { bayleaf, first } = await load({ asModule: true, noFileSystem: true })
    assertWorks(bayleaf)
    fillMemory(first)
    assert.throws(() => bayleaf.compileToVcs(LARGE_SOURCE), TOO_LARGE)
    assertWorks(bayleaf)
  },

  async otherTrapIsNotAMemoryProblem() {
    const { bayleaf, first } = await load()
    new Uint8Array(first.memory.buffer).fill(0xff)
    assert.throws(() => bayleaf.compileToVcs(SOURCE), /^Error: internal error in bayleaf: /)
    assertWorks(bayleaf)
  },

  async repeatedTrapsStartOneInstanceEachAndReleaseTheMemory() {
    const { bayleaf, first } = await load()
    const memories = []
    const { Instance } = WebAssembly
    WebAssembly.Instance = function (...args) {
      const instance = new Instance(...args)
      memories.push(new WeakRef(instance.exports.memory))
      return instance
    }
    const breakInstance = (memory) => new Uint8Array(memory.buffer).fill(0xff)
    breakInstance(first.memory)
    for (let trap = 1; trap <= 3; trap += 1) {
      assert.throws(() => bayleaf.compileToVcs(SOURCE), /internal error in bayleaf/)
      assertWorks(bayleaf)
      assert.equal(memories.length, trap)
      if (trap < 3) breakInstance(memories.at(-1).deref())
    }
    setFlagsFromString("--expose-gc")
    const collectGarbage = runInNewContext("gc")
    for (let i = 0; i < 20 && memories.filter((ref) => ref.deref()).length > 1; i += 1) {
      await new Promise((resolve) => setTimeout(resolve, 10))
      collectGarbage()
    }
    assert.equal(memories.filter((ref) => ref.deref()).length, 1)
  },

  async withoutAModuleTheNextCallIsAClearError() {
    const { bayleaf, first } = await load({ noFileSystem: true })
    new Uint8Array(first.memory.buffer).fill(0xff)
    assert.throws(() => bayleaf.compileToVcs(SOURCE), /internal error in bayleaf/)
    assert.throws(() => bayleaf.compileToVcs(SOURCE), /load the module again/)
    assert.throws(() => bayleaf.version(), /load the module again/)
  },

  async callbackErrorsPassUnchanged() {
    const { bayleaf } = await load()
    const parts = (onPart) => bayleaf.compileToVcsSessionParts(SOURCE, "m.dfy", 10, [], onPart)
    // For example a trap of a solver that is also a WebAssembly module.
    for (const error of [new Error("stop"), new WebAssembly.RuntimeError("unreachable")]) {
      let thrown = null
      try {
        parts(() => {
          throw error
        })
      } catch (e) {
        thrown = e
      }
      assert.equal(thrown, error)
    }
    const received = []
    const status = parts((part) => {
      received.push(part)
      assertWorks(bayleaf)
    })
    assert.equal(status.complete, true)
    assert.equal(received[0].vc_count, 1)
    assert.equal(received[1].vcs.length, 1)
  },

  async trapInANestedCallStopsTheOuterCall() {
    const { bayleaf, first } = await load()
    const outer = () =>
      bayleaf.compileToVcsSessionParts(SOURCE, "m.dfy", 10, [], () => {
        fillMemory(first)
        assert.throws(() => bayleaf.compileToVcs(LARGE_SOURCE), TOO_LARGE)
        assert.throws(() => bayleaf.version(), /load the module again/)
      })
    assert.throws(outer, TOO_LARGE)
    assertWorks(bayleaf)
  },
}

const name = process.argv[2]
if (name) {
  await scenarios[name]()
} else {
  assert.ok(existsSync(WASM_URL), "built bayleaf_wasm_bg.wasm must exist")
  for (const scenario of Object.keys(scenarios)) {
    const run = spawnSync(process.execPath, [fileURLToPath(import.meta.url), scenario], { encoding: "utf8" })
    assert.equal(run.status, 0, `${scenario} failed (${run.signal}):\n${run.stderr}`)
  }
  console.log("trap.test.js: PASS")
}
