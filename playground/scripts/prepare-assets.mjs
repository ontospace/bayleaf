import { copyFileSync, existsSync, mkdirSync, readdirSync } from "node:fs"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"

const root = dirname(dirname(fileURLToPath(import.meta.url)))
const publicDir = join(root, "public")
const z3Out = join(publicDir, "z3")

mkdirSync(z3Out, { recursive: true })

// Copy z3-solver browser runtime assets unbundled so Emscripten worker paths stay intact.
const z3Build = join(root, "node_modules", "z3-solver", "build")
if (!existsSync(z3Build)) {
  console.error(`Missing ${z3Build}. Run npm install inside playground/.`)
  process.exit(1)
}
const copied = []
for (const entry of readdirSync(z3Build)) {
  if (entry.startsWith("z3-built.") && (entry.endsWith(".js") || entry.endsWith(".wasm"))) {
    copyFileSync(join(z3Build, entry), join(z3Out, entry))
    copied.push(entry)
  }
}
if (!copied.includes("z3-built.wasm") || !copied.includes("z3-built.js")) {
  console.error(`Expected z3-built.js and z3-built.wasm in ${z3Build}, found: ${copied.join(", ")}`)
  process.exit(1)
}

// Copy coi-serviceworker for GitHub Pages COOP/COEP headers (SharedArrayBuffer support).
const coiDir = join(root, "node_modules", "coi-serviceworker")
const coiCandidates = ["coi-serviceworker.min.js", "coi-serviceworker.js"]
const coiFile = coiCandidates.find((name) => existsSync(join(coiDir, name)))
if (!coiFile) {
  console.error(`Missing coi-serviceworker script in ${coiDir}`)
  process.exit(1)
}
copyFileSync(join(coiDir, coiFile), join(publicDir, "coi-serviceworker.min.js"))

console.log(`Prepared static assets: z3=[${copied.join(", ")}], coi=${coiFile}`)
