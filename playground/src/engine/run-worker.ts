type RunRequest = {
  code: string
}

type RunMessage =
  | { type: "stdout"; text: string }
  | { type: "stderr"; text: string }
  | { type: "done"; exitCode: number; durationMs: number }
  | { type: "error"; message: string; durationMs: number }

self.onmessage = (event: MessageEvent<RunRequest>) => {
  const started = performance.now()
  const post = (msg: RunMessage) => {
    self.postMessage(msg)
  }

  const processShim = {
    exitCode: 0,
    // The generated `main` passes these to `Main(args: seq<string>)`.
    argv: ["node", "main.js"],
    stdout: {
      write(chunk: unknown) {
        post({ type: "stdout", text: String(chunk) })
      },
    },
    stderr: {
      write(chunk: unknown) {
        post({ type: "stderr", text: String(chunk) })
      },
    },
  }

  const formatArgs = (args: unknown[]) =>
    args
      .map((a) => {
        if (typeof a === "string") return a
        try {
          return JSON.stringify(a)
        } catch {
          return String(a)
        }
      })
      .join(" ")

  const consoleShim = {
    log(...args: unknown[]) {
      post({ type: "stdout", text: `${formatArgs(args)}\n` })
    },
    info(...args: unknown[]) {
      post({ type: "stdout", text: `${formatArgs(args)}\n` })
    },
    warn(...args: unknown[]) {
      post({ type: "stderr", text: `${formatArgs(args)}\n` })
    },
    error(...args: unknown[]) {
      post({ type: "stderr", text: `${formatArgs(args)}\n` })
    },
  }

  try {
    const fn = new Function("process", "console", event.data.code)
    fn(processShim, consoleShim)
    post({
      type: "done",
      exitCode: Number(processShim.exitCode || 0),
      durationMs: performance.now() - started,
    })
  } catch (err) {
    const message = err instanceof Error ? err.message : String(err)
    post({
      type: "error",
      message,
      durationMs: performance.now() - started,
    })
  }
}
