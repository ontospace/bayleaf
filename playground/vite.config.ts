import tailwindcss from "@tailwindcss/vite"
import react from "@vitejs/plugin-react"
import { defineConfig } from "vite"

const base = process.env.VITE_BASE_PATH || "/"
const coiHeaders = {
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Embedder-Policy": "require-corp",
}

export default defineConfig({
  base,
  plugins: [react(), tailwindcss()],
  server: {
    headers: coiHeaders,
    port: 5173,
  },
  preview: {
    headers: coiHeaders,
    port: 4173,
  },
  build: {
    target: "es2022",
    sourcemap: false,
  },
  worker: {
    format: "es",
  },
})
