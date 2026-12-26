type WasmExports = { memory: WebAssembly.Memory }

type WasmGlue = {
  /** Start the first instance. Later calls return the exports of the running instance. */
  initSync: (init?: { module: WebAssembly.Module }) => WasmExports
  /** Replace the instance with a new one of the same compiled module. */
  __wbg_reset_state: () => void
}

type WasmFunction = (...args: unknown[]) => unknown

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
 * An instance is not usable after a trap, so a trap becomes an error with a clear text, and a new
 * instance replaces the old one. All callers share one glue module: no caller can keep the old
 * instance, and its memory is released.
 */
export function wasmLoader<T extends object>(dir: string, name: string): () => Promise<T> {
  let current: Promise<T> | null = null

  async function load(): Promise<T> {
    const base = `${import.meta.env.BASE_URL}wasm/${dir}/${name}`
    const glue = (await import(/* @vite-ignore */ `${base}.js`)) as WasmGlue
    // Not the default export: it keeps the first instance, and so its memory, for ever.
    glue.initSync({ module: await WebAssembly.compileStreaming(fetch(`${base}_bg.wasm`)) })

    // The error of a dead instance that has no replacement yet.
    let stopped: Error | null = null
    const restart = () => {
      glue.__wbg_reset_state()
      stopped = null
    }
    const guard =
      (fn: WasmFunction): WasmFunction =>
      (...args) => {
        if (stopped) restart()
        try {
          return fn(...args)
        } catch (error) {
          stopped = describeFailure(error, glue.initSync().memory)
          if (!stopped) throw error
          const failure = stopped
          try {
            // Now, and not at the next call, to release the memory of the dead instance.
            restart()
          } catch {
            // There is no memory for a new instance yet. The next call tries again.
          }
          throw failure
        }
      }
    const internal = ["default", "initSync", "__wbg_reset_state"]
    const functions = Object.entries(glue).filter(([key]) => !internal.includes(key))
    return Object.fromEntries(functions.map(([key, fn]) => [key, guard(fn as WasmFunction)])) as T
  }

  return () => {
    current ??= load().catch((error) => {
      current = null
      throw error
    })
    return current
  }
}
