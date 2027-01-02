import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"
import {
  bayleafVersion,
  isNativeAddonAvailable,
  programFacts,
  solveSmt2,
  sourceRanges,
  verifyDafny,
  z3Version,
} from "../node/index.mjs"

const here = dirname(fileURLToPath(import.meta.url))
const pkg = JSON.parse(readFileSync(join(here, "../package.json"), "utf8"))

assert.equal(
  isNativeAddonAvailable(),
  true,
  "expected native addon to be cached or pointed to by BAYLEAF_NATIVE_ADDON_PATH"
)

const z3Ver = z3Version()
assert.ok(/\d+\.\d+/.test(z3Ver), `unexpected z3Version(): ${z3Ver}`)

const blVer = bayleafVersion()
assert.ok(blVer.startsWith(pkg.version), `expected bayleafVersion() to start with ${pkg.version}, got: ${blVer}`)

const fragment = "x' /*🎨 /* nested */ */ print @\"😀\"\"ok\"; // tail\r\n'z' \"/*\""
assert.deepEqual(
  sourceRanges(fragment).map(({ kind, start, end }) => [kind, fragment.slice(start, end)]),
  [
    ["block-comment", "/*🎨 /* nested */ */"],
    ["verbatim-string", '@"😀""ok"'],
    ["line-comment", "// tail"],
    ["char", "'z'"],
    ["string", '"/*"'],
  ]
)

// programFacts: facts from the syntax tree, and none for a source with errors
const facts = programFacts('lemma {:axiom} L() requires false /* assume */\nmethod M() { { assume false; } print "assume"; }')
assert.equal(facts.ok, true, JSON.stringify(facts))
assert.deepEqual(facts.members.map((m) => [m.name, m.has_body]), [["L", false], ["M", true]])
assert.equal(facts.members[0].attributes[0].name, "axiom")
assert.equal(facts.members[0].requires[0].literal, false)
assert.deepEqual(facts.statements.map((s) => [s.kind, s.member, s.expression.literal]), [["assume", "M", false]])
assert.deepEqual(Object.keys(programFacts("lemma L( {")), ["ok", "diagnostics"])
const utf16 = 'const c := "\\uD83D"'
assert.equal(programFacts(utf16, "u.dfy").ok, false)
assert.equal(programFacts(utf16, "u.dfy", { unicodeChar: false }).ok, true)

// 1. verifyDafny: verified
const ok = await verifyDafny(
  "method Inc(x: int) returns (y: int)\n  requires x >= 0\n  ensures y > x\n{\n  y := x + 1;\n}\n"
)
assert.equal(ok.ok, true, JSON.stringify(ok))
assert.equal(ok.status, "Correct")
assert.ok(/\d+\.\d+/.test(ok.solverVersion), JSON.stringify(ok))
assert.ok(ok.durationMs >= 0)

// 2. verifyDafny: refuted with counterexample
const bad = await verifyDafny(
  "method Bad(x: int) returns (y: int)\n  requires x >= 0\n  ensures y > x\n{\n  y := x - 1;\n}\n",
  { extractCounterexample: true }
)
assert.equal(bad.ok, false, JSON.stringify(bad))
assert.equal(bad.status, "Errors")
assert.ok(typeof bad.counterexample === "string" && bad.counterexample.length > 0, JSON.stringify(bad))

// 3. verifyDafny: string subtraction rejected at type resolution
const seqSub = await verifyDafny(
  "method Cat(a: string, b: string) returns (r: string) {\n  r := a - b;\n}\n"
)
assert.equal(seqSub.ok, false, JSON.stringify(seqSub))
assert.equal(seqSub.status, "Error", JSON.stringify(seqSub))
assert.equal(
  seqSub.reason,
  "<stdin>(2,9): Error: type of - must be of a numeric type, a bitvector type, ORDINAL, char, or a set-like or map-like type (instead got string)\n1 resolution/type errors detected in <stdin>"
)
const difference = await verifyDafny(
  "method Difference(a: int, b: int) returns (r: int) ensures r == a - b { r := a - b; }"
)
assert.equal(difference.ok, true, JSON.stringify(difference))
assert.equal(difference.status, "Correct", JSON.stringify(difference))

// Keep the original assertion text on both branches, including assert-by.
const custom = await verifyDafny(
  'method Custom(x: int) { assert {:error "check both"} x > 0 && x < 0 by {} }'
)
assert.equal(custom.status, "Errors", JSON.stringify(custom))
assert.deepEqual(
  custom.members.flatMap((m) => m.assertions.filter((a) => a.failed).map((a) => a.message)),
  ["check both", "check both"]
)

const contracts = await verifyDafny(
  'method Both(x: int) ensures {:error "check both"} x > 0 && x < 0 {}'
)
assert.equal(contracts.status, "Errors", JSON.stringify(contracts))
assert.deepEqual(
  contracts.members.flatMap((m) => m.assertions.filter((a) => a.failed).map((a) => a.related_message)),
  ["check both", "check both"]
)

// Match the driver's distinguishes_utf16_vs_unicode_scalar_strings regression.
// Neither an explicit option nor the counterexample pass may affect later calls.
const emojiLen = 'lemma EmojiLen() ensures |"😀"| == 2 {}'
for (const [options, status] of [
  [undefined, "Errors"],
  [{ unicodeChar: false }, "Correct"],
  [{ unicodeChar: true, extractCounterexample: true }, "Errors"],
  [undefined, "Errors"],
]) {
  const result = await verifyDafny(emojiLen, options)
  assert.equal(result.status, status, JSON.stringify(result))
}
const scalar = await verifyDafny('lemma Scalar() ensures |"😀"| == 1 {}', {
  unicodeChar: false,
  extractCounterexample: true,
})
assert.equal(scalar.status, "Errors", JSON.stringify(scalar))

// Verify selected declarations, with both modules still present at resolution.
const modules = `
module Primary { lemma Preserve(n:int) ensures n+1 > n {} }
module Secondary { lemma Broken(n:int) ensures n+1 == n {} }
module Third { lemma Other(n:int) ensures n*2 == n+n {} }
`
const chosen = await verifyDafny(modules, { filterSymbol: "Primary" })
assert.equal(chosen.status, "Correct", JSON.stringify(chosen))
assert.deepEqual(chosen.members.map(m => m.name), ["Primary.Preserve"])
const rejected = await verifyDafny(modules, { filterSymbol: "Broken.", extractCounterexample: true })
assert.equal(rejected.status, "Errors", JSON.stringify(rejected))
assert.deepEqual(rejected.members.map(m => m.name), ["Secondary.Broken"])
const none = await verifyDafny(modules, { filterSymbol: "Primary." })
assert.equal(none.members.length, 0, JSON.stringify(none))
const unfiltered = await verifyDafny(modules)
assert.equal(unfiltered.status, "Errors", JSON.stringify(unfiltered))
assert.equal(unfiltered.members.length, 3)
const malformed = await verifyDafny(modules, { filterSymbol: [1] })
assert.equal(malformed.status, "Error", JSON.stringify(malformed))

const arithmetic = await verifyDafny(modules, {
  arithmeticSolver: 6,
  extractCounterexample: true,
})
assert.equal(arithmetic.status, "Errors", JSON.stringify(arithmetic))
assert.equal(arithmetic.members.length, 3)
for (const arithmeticSolver of [2, 6.5, "6", null, "arith.solver=6", "O:arith.solver=6"]) {
  const result = await verifyDafny(modules, { arithmeticSolver })
  assert.equal(result.status, "Error", JSON.stringify(result))
}

// Large integer units occur when a caller models a binary64 value as a
// multiple of the least positive subnormal. Check every member in a batch.
const unit = 1n << 1074n
const wide = await verifyDafny(
  `function Scale(x: int, y: int): int { (x * y) / ${unit} }
   lemma Exact() ensures Scale(${unit},${unit}) == ${unit} {}
   lemma Zero() ensures Scale(0,0) == ${unit} {}
   lemma Product() ensures Scale(${unit},${2n * unit}) == 0 {}
   lemma Tie() ensures (${unit} + 1) % ${unit} == 0 {}`,
  { arithmeticSolver: 6, seed: 17 }
)
assert.equal(wide.status, "Errors", JSON.stringify(wide))
for (const name of ["Zero", "Product", "Tie", "Exact"]) {
  const member = wide.members.find((m) => m.name.split(".").at(-1) === name && m.kind === "correctness")
  assert.equal(member?.outcome, name === "Exact" ? "Correct" : "Errors", JSON.stringify(wide))
}

// 4. solveSmt2: QF_LIA sat with model
const lia = await solveSmt2(
  "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 41))\n(assert (< x 43))\n(check-sat)\n(get-model)\n"
)
assert.equal(lia.status, "sat", JSON.stringify(lia))
assert.ok(lia.model?.includes("(define-fun x () Int 42)"), JSON.stringify(lia))

// 5. solveSmt2: QF_S with model
const qfs = await solveSmt2(
  '(set-logic QF_S)\n(declare-const url String)\n(assert (str.prefixof "http://" url))\n(assert (str.contains url "169.254.169.254"))\n(check-sat)\n(get-model)\n'
)
assert.equal(qfs.status, "sat", JSON.stringify(qfs))
assert.ok(qfs.model?.includes("169.254.169.254"), JSON.stringify(qfs))

// 6. solveSmt2: unsat
const unsat = await solveSmt2(
  "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 5))\n(assert (< x 5))\n(check-sat)\n"
)
assert.equal(unsat.status, "unsat", JSON.stringify(unsat))
assert.equal(unsat.model, null)

await import("./node-cancellation.test.js")

const runtime = typeof Bun !== "undefined" ? `bun ${Bun.version}` : `node ${process.version}`
console.log(`node-api.test.js (${runtime}): PASS`)
