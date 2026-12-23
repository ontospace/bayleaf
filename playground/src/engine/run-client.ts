export type RunEvent =
  | { type: "stdout"; text: string }
  | { type: "stderr"; text: string }
  | { type: "done"; exitCode: number; durationMs: number }
  | { type: "error"; message: string; durationMs: number }
  | { type: "timeout"; timeoutMs: number }

export class JsRunClient {
  private worker: Worker | null = null
  private timer: number | null = null

  stop() {
    if (this.timer !== null) {
      window.clearTimeout(this.timer)
      this.timer = null
    }
    if (this.worker) {
      this.worker.terminate()
      this.worker = null
    }
  }

  run(code: string, onEvent: (ev: RunEvent) => void, timeoutMs = 5000): Promise<void> {
    this.stop()
    return new Promise((resolve) => {
      const worker = new Worker(new URL("./run-worker.ts", import.meta.url), { type: "module" })
      this.worker = worker

      const finish = () => {
        this.stop()
        resolve()
      }

      this.timer = window.setTimeout(() => {
        onEvent({ type: "timeout", timeoutMs })
        finish()
      }, timeoutMs)

      worker.onmessage = (event: MessageEvent<RunEvent>) => {
        const msg = event.data
        onEvent(msg)
        if (msg.type === "done" || msg.type === "error") {
          finish()
        }
      }

      worker.onerror = (event) => {
        onEvent({
          type: "error",
          message: event.message || "Worker execution error",
          durationMs: 0,
        })
        finish()
      }

      worker.postMessage({ code })
    })
  }
}
