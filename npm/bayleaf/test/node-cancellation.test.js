import assert from "node:assert/strict"
import { solveSmt2, verifyDafny, z3Version } from "../node/index.mjs"

// Fourteen holes cannot hold fifteen pigeons. Use the individual clauses so
// the solver is still searching when the abort arrives.
function pigeonholes(n) {
  const clauses = []
  for (let p = 0; p <= n; p++) {
    const row = Array.from({ length: n }, (_, h) => `p${p}_${h}`)
    for (const name of row) clauses.push(`(declare-const ${name} Bool)`)
    clauses.push(`(assert (or ${row.join(" ")}))`)
    for (let h = 0; h < n; h++) {
      for (let q = 0; q < p; q++) {
        clauses.push(`(assert (not (and p${p}_${h} p${q}_${h})))`)
      }
    }
  }
  clauses.push("(check-sat)", "(get-model)")
  return clauses.join("\n")
}

function incomplete(result, reason) {
  assert.equal(result.status, "unknown", JSON.stringify(result))
  assert.equal(result.reason, reason, JSON.stringify(result))
  assert.equal(result.model, null)
  assert.equal(result.solverVersion, z3Version())
}

const impossible = "(assert false) (check-sat)"
const before = new AbortController()
before.abort()
incomplete(await solveSmt2(impossible, { signal: before.signal }), "cancelled")

const query = pigeonholes(14)
const running = new AbortController()
const timeoutMs = 30_000
const start = Date.now()
const timer = setTimeout(() => running.abort(), 150)
try {
  const result = await solveSmt2(query, { signal: running.signal, timeoutMs })
  incomplete(result, "cancelled")
  // A JS-only rejection would leave the worker running to its full timeout.
  assert.ok(result.durationMs > 0 && result.durationMs < timeoutMs / 2, JSON.stringify(result))
  assert.ok(Date.now() - start < timeoutMs / 2, JSON.stringify(result))
} finally {
  clearTimeout(timer)
}

// A timeout is local to one call. Neither it nor a cancelled sibling can
// suppress an independent counterexample or turn it into a proof.
const next = new AbortController()
const options = { signal: next.signal }
incomplete(await solveSmt2(query, { ...options, timeoutMs: 50 }), "timeout")
const sat = await solveSmt2(
  "(declare-const x Int) (assert (= x 42)) (check-sat) (get-model)",
  options
)
assert.equal(sat.status, "sat", JSON.stringify(sat))
assert.ok(sat.model?.includes("(define-fun x () Int 42)"), JSON.stringify(sat))
assert.equal((await solveSmt2(impossible)).status, "unsat")
assert.equal((await solveSmt2("(assert", options)).status, "error")

function cancelledVerification(result) {
  assert.equal(result.ok, false)
  assert.equal(result.status, "Inconclusive", JSON.stringify(result))
  assert.equal(result.reason, "cancelled")
  assert.deepEqual(result.members, [])
  assert.equal(result.assertionCount, 0)
  assert.equal(result.counterexample, null)
}

const identity = "lemma Identity(x:int) ensures x == x {}"
cancelledVerification(await verifyDafny(identity, { signal: before.signal }))
const birds = Array.from({ length: 18 }, (_, i) => `p${i}`)
const proof = [
  identity,
  `lemma Distinct(${birds.map((p) => p + ": int").join(", ")})`,
  ...birds.flatMap((p, i) => [
    `requires 0 <= ${p} < ${birds.length - 1}`,
    ...birds.slice(0, i).map((other) => `requires ${p} != ${other}`),
  ]),
  "ensures false {}",
].join("\n")
const verify = new AbortController()
const cancelProof = setTimeout(() => verify.abort(), 300)
try {
  const result = await verifyDafny(proof, {
    signal: verify.signal,
    timeoutSecs: 60,
    extractCounterexample: true,
  })
  cancelledVerification(result)
  assert.ok(result.durationMs > 0 && result.durationMs < 30_000, JSON.stringify(result))
} finally {
  clearTimeout(cancelProof)
}

const valid = await verifyDafny(identity, options)
assert.equal(valid.status, "Correct", JSON.stringify(valid))
assert.equal(valid.ok, true)
const invalid = await verifyDafny(identity.replace("x == x", "x == x + 1"), {
  ...options,
  extractCounterexample: true,
})
assert.equal(invalid.status, "Errors", JSON.stringify(invalid))
assert.equal(invalid.ok, false)
assert.ok(invalid.counterexample?.length > 0, JSON.stringify(invalid))

console.log("node-cancellation.test.js: PASS")
