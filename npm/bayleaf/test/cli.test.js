import assert from "node:assert/strict"
import { spawn, spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import { chmodSync, existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import http from "node:http"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"

const here = dirname(fileURLToPath(import.meta.url))
const binPath = join(here, "../bin/bayleaf.mjs")
const pkg = JSON.parse(readFileSync(join(here, "../package.json"), "utf8"))

const TARGET_MAP = new Map([
  ["darwin-arm64", "aarch64-apple-darwin"],
  ["darwin-x64", "x86_64-apple-darwin"],
  ["linux-x64", "x86_64-unknown-linux-gnu"],
  ["linux-arm64", "aarch64-unknown-linux-gnu"],
])

function runCli(args, env = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(process.execPath, [binPath, ...args], {
      env: { ...process.env, ...env },
      stdio: ["ignore", "pipe", "pipe"],
    })
    let stdout = ""
    let stderr = ""
    child.stdout.on("data", (d) => { stdout += d })
    child.stderr.on("data", (d) => { stderr += d })
    child.on("error", reject)
    child.on("close", (status) => resolve({ status, stdout, stderr }))
  })
}

const work = mkdtempSync(join(tmpdir(), "bayleaf-cli-test-"))
try {
  // 1. BAYLEAF_PATH override forwards arguments and exit code faithfully.
  const stub = join(work, "stub-bayleaf.sh")
  writeFileSync(stub, "#!/bin/sh\necho \"stub:$0:$*\"\nexit 7\n")
  chmodSync(stub, 0o755)
  const overrideRes = await runCli(["verify", "foo.dfy"], {
    BAYLEAF_MODE: "",
    BAYLEAF_PATH: stub,
    BAYLEAF_NO_DOWNLOAD: "1",
  })
  assert.equal(overrideRes.status, 7)
  assert.ok(overrideRes.stdout.includes("verify foo.dfy"), `unexpected stdout: ${overrideRes.stdout}`)

  // 2. First-run download verifies SHA-256, caches binary, and rejects corrupt checksum.
  const target = TARGET_MAP.get(`${process.platform}-${process.arch}`)
  if (target) {
    const binDir = join(work, "fake-release")
    const fakeTarDir = join(work, "fake-tar")
    const { mkdirSync } = await import("node:fs")
    mkdirSync(binDir, { recursive: true })
    mkdirSync(fakeTarDir, { recursive: true })
    const fakeBin = join(fakeTarDir, "bayleaf")
    writeFileSync(fakeBin, "#!/bin/sh\necho \"cached-native:$*\"\nexit 0\n")
    chmodSync(fakeBin, 0o755)
    const archiveName = `bayleaf-${target}.tar.gz`
    const archivePath = join(binDir, archiveName)
    const tar = spawnSync("tar", ["-czf", archivePath, "-C", fakeTarDir, "bayleaf"])
    assert.equal(tar.status, 0)
    const tarBytes = readFileSync(archivePath)
    const goodSha = createHash("sha256").update(tarBytes).digest("hex")

    let hits = 0
    let serveBadSha = false
    const server = http.createServer((req, res) => {
      hits += 1
      if (req.url === `/${archiveName}`) {
        res.writeHead(200, { "content-type": "application/gzip" })
        res.end(tarBytes)
      } else if (req.url === `/${archiveName}.sha256`) {
        res.writeHead(200, { "content-type": "text/plain" })
        const digest = serveBadSha ? "0".repeat(64) : goodSha
        res.end(`${digest}  ${archiveName}\n`)
      } else {
        res.writeHead(404)
        res.end()
      }
    })
    await new Promise((r) => server.listen(0, "127.0.0.1", r))
    const { port } = server.address()
    const baseUrl = `http://127.0.0.1:${port}`
    const cacheDir = join(work, "cache-good")

    try {
      const first = await runCli(["--hello"], {
        BAYLEAF_MODE: "",
        BAYLEAF_PATH: "",
        PATH: "/usr/bin:/bin",
        BAYLEAF_CACHE_DIR: cacheDir,
        BAYLEAF_DOWNLOAD_BASE: baseUrl,
      })
      assert.equal(first.status, 0, first.stderr)
      assert.equal(first.stdout.trim(), "cached-native:--hello")
      assert.equal(hits, 2)
      assert.ok(existsSync(join(cacheDir, `v${pkg.version}`, target, "bayleaf")))

      const second = await runCli(["--again"], {
        BAYLEAF_MODE: "",
        BAYLEAF_PATH: "",
        PATH: "/usr/bin:/bin",
        BAYLEAF_CACHE_DIR: cacheDir,
        BAYLEAF_DOWNLOAD_BASE: baseUrl,
      })
      assert.equal(second.status, 0, second.stderr)
      assert.equal(second.stdout.trim(), "cached-native:--again")
      assert.equal(hits, 2, "second run must reuse cached binary without downloading")

      serveBadSha = true
      const badCache = join(work, "cache-bad")
      const badRes = await runCli(["--help"], {
        BAYLEAF_MODE: "",
        BAYLEAF_PATH: "",
        PATH: "/usr/bin:/bin",
        BAYLEAF_CACHE_DIR: badCache,
        BAYLEAF_DOWNLOAD_BASE: baseUrl,
      })
      assert.equal(badRes.status, 0)
      assert.ok(badRes.stderr.includes("SHA-256 mismatch"), `expected checksum warning, got: ${badRes.stderr}`)
      assert.ok(badRes.stdout.toLowerCase().includes("bayleaf"), "must fall back to WASM help")
      assert.ok(!existsSync(join(badCache, `v${pkg.version}`, target, "bayleaf")))
    } finally {
      server.close()
    }
  }

  // 3. WASM fallback: --version, --help, fast-path verify with empty PATH, syntax error, and JSON report.
  const ver = await runCli(["--version"], { BAYLEAF_MODE: "wasm", PATH: "" })
  assert.equal(ver.status, 0, ver.stderr)
  assert.ok(ver.stdout.trim().length > 0)

  const help = await runCli(["--help"], { BAYLEAF_MODE: "wasm", PATH: "" })
  assert.equal(help.status, 0, help.stderr)
  assert.ok(help.stdout.toLowerCase().includes("bayleaf"))

  const okFile = join(work, "ok.dfy")
  writeFileSync(
    okFile,
    "method Inc(x: int) returns (y: int)\n  requires x >= 0\n  ensures y > x\n{\n  y := x + 1;\n}\n"
  )
  const okRes = await runCli(["verify", okFile], { BAYLEAF_MODE: "wasm", PATH: "" })
  assert.equal(okRes.status, 0, okRes.stdout + okRes.stderr)
  assert.ok(okRes.stdout.includes("1 verified, 0 errors"), `unexpected stdout: ${okRes.stdout}`)

  const jsonRes = await runCli(["verify", "--log-format", "json;LogFileName=-", okFile], {
    BAYLEAF_MODE: "wasm",
    PATH: "",
  })
  assert.equal(jsonRes.status, 0, jsonRes.stdout + jsonRes.stderr)
  const reportLine = jsonRes.stdout.split(/\r?\n/).find((l) => l.startsWith('{"version":1'))
  assert.ok(reportLine, `expected JSON report line in stdout:\n${jsonRes.stdout}`)
  const report = JSON.parse(reportLine)
  assert.equal(report.version, 1)
  assert.equal(report.members[0]?.outcome, "Correct")

  const badFile = join(work, "bad.dfy")
  writeFileSync(badFile, "method M( {\n")
  const badRes = await runCli(["verify", badFile], { BAYLEAF_MODE: "wasm", PATH: "" })
  assert.equal(badRes.status, 2)

  const smtWasm = await runCli(["smt", "--version"], { BAYLEAF_MODE: "wasm", PATH: "" })
  assert.equal(smtWasm.status, 2)
  assert.ok(smtWasm.stderr.includes("requires the native bayleaf binary"), `unexpected stderr: ${smtWasm.stderr}`)

  // 4. Optional Z3-backed verification when z3 is present on PATH.
  const z3Probe = spawnSync("z3", ["--version"], { encoding: "utf8" })
  if (z3Probe.status === 0) {
    const z3FailFile = join(work, "fail.dfy")
    writeFileSync(z3FailFile, "method Bad(x: int) returns (y: int) ensures y > x { y := x - 1; }\n")
    const failRes = await runCli(["verify", z3FailFile], { BAYLEAF_MODE: "wasm" })
    assert.equal(failRes.status, 4, failRes.stdout + failRes.stderr)
    assert.ok(failRes.stdout.includes("1 errors"), `unexpected stdout: ${failRes.stdout}`)
  }

  console.log("cli.test.js: PASS")
} finally {
  rmSync(work, { recursive: true, force: true })
}
