type WasmExports = { memory: WebAssembly.Memory }

type WasmGlue = {
  default: (init: { module_or_path: string }) => Promise<WasmExports>
}

const GIB = 2 ** 30
const PAGES_64_MIB = 1024

/** Whether the memory is full: near 4 GiB, or at a lower limit of the browser. */
function isMemoryFull(memory: WebAssembly.Memory): boolean {
  if (memory.buffer.byteLength >= 3 * GIB) return true
  try {
    memory.grow(PAGES_64_MIB)
    return false
  } catch {
    return true
  }
}

/** The error to show if `error` stopped the instance, and `null` for all other errors. */
function describeFailure(error: unknown, memory: WebAssembly.Memory): Error | null {
  const { name, message } = error as Error
  if (name === "InternalError" || (error instanceof RangeError && /call stack/i.test(message))) {
    return new Error("The program is nested too deeply for the WebAssembly stack.", { cause: error })
  }
  if (!(error instanceof WebAssembly.RuntimeError)) return null
  if (isMemoryFull(memory)) {
    return new Error(
      "The program is too large for the WebAssembly memory. Use the native bayleaf program for it.",
      { cause: error }
    )
  }
  return new Error(`Internal error in bayleaf: ${message}`, { cause: error })
}

/**
 * Return a function that loads the module `name` in `public/wasm/<dir>` once.
 *
 * An instance is not usable after a trap, so a trap becomes an error with a clear text and the
 * next load starts a new instance.
 */
export function wasmLoader<T extends object>(dir: string, name: string): () => Promise<T> {
  let current: Promise<T> | null = null
  let restarts = 0

  async function load(): Promise<T> {
    const base = `${import.meta.env.BASE_URL}wasm/${dir}/${name}`
    // The glue keeps its instance in a module variable, so a restart needs a new copy of it.
    const url = restarts === 0 ? `${base}.js` : `${base}.js?restart=${restarts}`
    const { default: init, ...functions } = (await import(/* @vite-ignore */ url)) as WasmGlue
    const { memory } = await init({ module_or_path: `${base}_bg.wasm` })
    const guard = (fn: (...args: unknown[]) => unknown) =>
      (...args: unknown[]) => {
        try {
          return fn(...args)
        } catch (error) {
          const failure = describeFailure(error, memory)
          if (!failure) throw error
          restarts += 1
          current = null
          throw failure
        }
      }
    const entries = Object.entries(functions as Record<string, (...args: unknown[]) => unknown>)
    return Object.fromEntries(entries.map(([key, fn]) => [key, guard(fn)])) as T
  }

  return () => {
    current ??= load().catch((error) => {
      current = null
      throw error
    })
    return current
  }
}
