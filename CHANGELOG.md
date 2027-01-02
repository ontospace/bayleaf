# Changelog

## [0.10.5] - 2027-01-02

- Added `programFacts` to `@ontoapp/bayleaf` and `@ontoapp/bayleaf/node`. It parses a source and returns its members, specifications, loop invariants, `assert`/`assume`/`expect` statements and attributes from the syntax tree. A source with syntax errors returns its diagnostics and no facts.
- Bundled pinned Z3 4.16.0 statically and hardened raw SMT string and datatype-projection lowering (`raw_string.rs`, `raw_projection.rs`) to avoid shifted `z3-sys` `FuncDecl::kind` enum discriminants.
- Added the sound `Seq#FromArray` `alloc`-update invariance axiom in the Boogie prelude and aligned `verifier_parity_regressions` and `loop_triggers` expectations with upstream Dafny 4.11.0.
- Fixed remaining lowering regressions: havoc assignment constraint assumption (`q := *;`), literal unary negation `0`-check guards, empty-type-sound antecedent lifting for `:|` implication witnesses, and on-demand tag-parameterized predicates (`$Is_<dt>$P*`) for generic recursive datatypes.
- Bumped verification cache salts (`bayleaf-prog-v54`, `bayleaf-member-v16`, `bayleaf-vc-v10-`).

## [0.10.4] - 2027-01-01

- Prevented exponential expansion of shared ground terms when a raw SMT query requests a model. Bayleaf now emits scoped SMT-LIB `let` bindings for large terms. The solver verdict and modeled values are unchanged.
- Parallelized the native addon and profile-guided CLI builds for all release platforms.

## [0.10.3] - 2027-01-01

- Added `unicodeChar` to native `verifyDafny` for Node and Bun. Set it to `false` to model JavaScript strings as UTF-16 code units. Each verification uses its own setting. The default stays in Unicode scalar mode.
- Added `filterSymbol` to the Node and Bun verification API. Selection happens before solving, including on the counterexample pass.
- Aligned `--filter-symbol` selection with the pinned Dafny nightly for trailing dots and repeated options. The final option wins.

## [0.10.2] - 2026-12-31

- Fixed resolver parity bugs against pinned upstream Dafny nightly (`nightly-2026-12-28-60a6cc8` / `4.11.1+60a6cc8`): mutable `var` fields in non-reference traits, `null` vs non-reference diagnostics, skipped outer-module warning suppression, `set<Node?>` local widening on union while preserving non-null LHS types on `set`/`iset`/`multiset` difference (`SchorrWaite.dfy`), block-scoped assert labels (`reveal`), tuple-destructuring type inference for empty sequences, and explicit lemma `{:induction}` trigger warnings.
- Fixed verifier parity bugs: avoided duplicate well-formedness procedures for `by method` functions, recursed through `if`/`match` for checked arrow types, defaulted `--error-limit` to `5` per procedure (`0` = unlimited), supported ordinal vs `[nat]` `greatest lemma` limit continuity and two-step codatatype prefix unfolding (`Zip.dfy`), kept `ORD#IsNat` for `least lemma` prefix assumptions (`git-issue-895.dfy`), emitted separate trait override check procedures, added array-element allocation assumptions, and added `Seq#Index` opaque element boxing assumptions (`Bug165.dfy`).
- Added `--diff-fixtures`, `--diff-tsv`, `--diff-corpus` (with `--known-diffs`, `--strict-diffs`, and `--suites`), and `--diff-mutate` differential/mutation parity modes to `compat-harness`, plus `scripts/setup_dafny_corpus.sh` and pinned 950-job external corpus manifests (`HumanEval-Dafny`, `e-voting`, `DafnyMPI`, `DafnyBench`) wired into `Justfile` and `.github/workflows/compat.yml` with burn-down baselines (`known-fixture-diffs.txt`, `corpus/known-diffs.txt`).
- Added `--check-docs` version sync enforcement in `scripts/sync_upstream_dafny.sh` (wired into `Justfile`, `compat.yml`, and `upstream-watch.yml`), documented upstream Dafny crash non-replication in `README.md`, and added 3 verified `4.11.1+60a6cc8` upstream crash entries to `KNOWN_BUGS.md`.
- Sped up verification across the 950-job corpus (`702.0s -> 241.7s` on common matched jobs, `2.90x` faster; `verify-lit` `869/869` in `48.77s` on 4 workers) by retaining `VcPlan::wp_goal` for a bounded polarity-pure backward WP fast path (`10M` rlimit / `2.5s` cap) and migrating `DafnyMultiSet` from Z3 `(Array DafnyBox Int)` to an uninterpreted sort with upstream `MultiSet#UnionOne` and direct `MultiSet#FromSeq` axioms.

## [0.10.0] - 2026-12-31

- Added `bayleaf smt` subcommand exposing Bayleaf's statically linked Z3 for raw SMT-LIB2 queries (`QF_S`, `QF_LIA`, `QF_LRA`, `QF_LIRA`, `QF_NRA`, `ALL`) with `--timeout`, `--rlimit`, `--seed`, `--stdin`/`-in`/`-`, `--version`, and `-h`/`--help`.
- Added in-process Node.js / Bun N-API v8 native addon (`crates/bayleaf-napi`) and typed `@ontoapp/bayleaf/node` SDK (`verifyDafny`, `solveSmt2`, `z3Version`, `bayleafVersion`, `isNativeAddonAvailable`) with SHA-256-verified auto-download.
- Fixed type resolution to reject binary `-` on `seq<T>` / `string` operands (matching Dafny).
- Updated `.github/workflows/release.yml` to build and publish `bayleaf-node-<target>.tar.gz` and `.sha256` checksums across all four native targets.

## [0.9.0] - 2026-12-31

- Expanded the pure-Rust prover fast path and reduced driver, WASM, and VC overhead (#62).
- Synced upstream Dafny `nightly-2026-12-28-60a6cc8` (#58, #63).
- Migrated `DafnySet` from Z3 `(Array DafnyBox Bool)` to an uninterpreted `DafnySet` sort with upstream set cardinality/absorption axioms and alpha-canonical comprehension sharing across default fuel layers (#64).

## [0.8.0] - 2026-12-31

- Added `bayleaf` and `dafny` CLI bin wrappers to `@ontoapp/bayleaf` (`npm/bayleaf/bin/bayleaf.mjs` and `wasm-cli.mjs`) that automatically use a native binary (from `BAYLEAF_PATH`, version-pinned `~/.cache/bayleaf`, `PATH`, or SHA-256-verified first-run download from GitHub Releases) and fall back to the bundled WebAssembly solver (`BAYLEAF_MODE=wasm`, fast-path prover + external `z3` or `z3-solver` when needed). Keeps pure-WASM `workerd` exports (`.` and `./wasm`) unchanged with zero `optionalDependencies`.
- Updated `.github/workflows/release.yml` to publish `.tar.gz.sha256` checksum files alongside every native release tarball, run `npm/bayleaf/test/cli.test.js`, and publish `@ontoapp/bayleaf` only after all four native archives succeed.

## [0.7.0] - 2026-12-30

- Enabled `lto = "fat"` (`codegen-units = 1`) in `[profile.release]` and added Profile-Guided Optimization (`scripts/build_pgo.sh`, `just build-pgo`, and native release CI in `.github/workflows/release.yml`).
- Added zero-unsafe `FxHasher` / `FastHashMap` / `FastHashSet` in `bayleaf-core`, eliminated allocations and deep `Ty` cloning in `bayleaf-resolve` trigger/underspecified passes, memoized `is_open`, skipped resolving `.doo` library method and `by_method` bodies on non-compile commands, and switched `call_graph`/`type_args`/`rewrite`/`prune` hot maps to fast hashing (`--upstream-parse` `109.42 s -> 33.18 s`, `--standard-libraries` `12.31 s -> 5.78–7.97 s`).
- Improved Z3 query shaping, pruning, and caching: tightened `uses` tags and gated cross-op `Seq` axioms in `DafnyPrelude`, fixed `insert_map_theories` false matching, added `ensure_shared_preamble`/`vc_delta_smt2`/`narrow_proved_assertions`, added an `Unsat`-only `SharedPreambleSession` (capped at `150_000` rlimit / `150 ms`), switched multi-assertion fallback to `Query::WholeAfterLoad` with suspect subset checks, and skipped `timeout`/`rlimit` in solver option validation (`--verify-lit` `599.67 s -> 247.23 s`, `0` timeouts).
- Expanded `bayleaf-prover` for both native and WebAssembly (`bayleaf-wasm`): added backward cone-of-influence slicing (`slice.rs`), exact rational Dual Simplex Farkas solver (`simplex.rs`), `IteTrue`/`IteFalse` proof rules and ground BitVec evaluation in `checker.rs`, fixed an O(F·A²·rounds) EUF hashing/cloning loop, added `prove_assertions_with_steps` with tight step/slice budgets, and wired sliced discharge and partial assertion narrowing into `bayleaf-driver` and `bayleaf-wasm` (explicit `{:rlimit}` VCs always go to Z3; `bayleaf-wasm` tests `33.60 s -> 4.88 s`, `.wasm` `2.68 MB` gzipped).
- Added CLI fast paths in `bayleaf-cli` / `bayleaf-driver` to handle `--version`, `--help`, and warm `ProgramCache` hits directly on the main thread without spawning the deep-nesting stack thread (`--version` `21.22 ms -> 10.79 ms`).

## [0.6.1] - 2026-12-27

- Bumped `z3` from `0.25.0` to `0.25.2` to resolve `RUSTSEC-2026-0725`, and propagated `CancelToken` across `z3::with_z3_config`'s spawned context thread in `bayleaf-smt` (#52).
- Stubbed `*commits/97b3bc0)` in `audit_wp42.rs` so the upstream sync test stays green after `refs/tags/nightly` rotates (#52).
- Matched pinned Dafny nightly `4.11.1+97b3bc0` for null-only collection displays and `Ap(F, null)` by gating legacy `is_null_display`, `joins_null_display`, and `accept_null` behavior on `!type_system_refresh` (#53).
- Closed all remaining logger/isolation/non-null parity diffs against pinned nightly: `ProofDependencyWarnings.dfy` (`32 verified, 0 errors`, exact 18/18 warnings including `(354,23)` and bounded unsat-core minimization), `FunctionHidingRefactoring.dfy` (`12 verified, 0 errors`, 11/11 hints), `ByProofRefactoring.dfy` (`14 verified, 0 errors`, 7/7 hints), and aligned non-null diagnostic wording to `because it could not be proved to be non-null` (#55).
- Added RAII `Drop` guards for `codegen.rs` temp work directories and all remaining `temp_dir()` test files, hardened `scripts/sync_upstream_dafny.sh` staging cleanup under macOS bash 3.2 `set -e`, and swept dead-PID `$TMPDIR` leftovers (#56).
- Updated `KNOWN_BUGS.md` to track only open upstream Dafny nightly bugs verified against `dafny-lang/dafny` `origin/master` (`2f03ebe9`), Boogie `3.5.8`, and existing GitHub issues (removed 6 fixed entries across #51 and #54; linked 8 open upstream issues; verified 18 unfiled bugs).

## [0.6.0] - 2026-12-27

- Synced upstream Dafny nightly to `nightly-2026-12-26-97b3bc0` (`4.11.1+97b3bc0`, Boogie `3.5.8`) and enabled `--type-system-refresh`, `--general-newtypes`, and `--general-traits=datatype` by default.
- Added Z3 unsat-core proof dependency tracking: `--warn-contradictory-assumptions`, `--warn-redundant-assumptions`, `--analyze-proofs`, `--suggest-proof-refactoring` (with `--show-hints` gating `Info:` hints), `hidden functions:` hints, and `--verification-coverage-report` / `--no-timestamp-for-coverage-report`, supporting both in-process and external pipe Z3 with unchanged default SMT-LIB2 output.
- Honored `{:isolate_assertions}`, `{:IsolateAssertions}`, and `{:vcs_split_on_every_assert}` (zero-argument only), modeled `$IsGoodMultiSet` soundly, and extended automatic and multi-variable induction to `set`, `multiset`, `bool`, and `map`.
- Isolated per-`requires` quantifier reads checks via `WfItem::Isolated` so duplicate `exists`/`forall` preconditions cannot mask each other (matching Dafny's fresh havoc'd witnesses and `b$reqreads#i`).
- Wrapped bit-vector-to-integer conversions in Dafny's `nat_from_bvN` helper with its range axiom, and avoided eager `dtype` instantiations for collection elements and redundant field refinement checks. This fixes the `SchorrWaite-stages` verification timeout regression from PR #36 and speeds up `comp/rust/newtypes`.
- Checked nested arrow types inside collections and maps, and matched Dafny's default collection-element type inference on array assignments.
- Fixed false proofs: a function could use its own postcondition before its termination check, for example in a lambda expression or in `seq(3, i => F(i))`. As in Dafny, facts about a call are now known only where the call is well-formed.
- Fixed false proofs: a cast, an assignment, an argument or a result that goes from a parent type to a child type now needs a proof of the dynamic type, and a type test is no longer true for each object. The same check exists for type arguments, elements of displays and arrays, `return` of a value outside of a subset type, and casts between numbers. Programs without such a proof no longer verify, as in Dafny.
- A function with a precondition or a `reads` clause is not a value of type `A -> B`, and `requires` and `reads` of a function value are ghost. The constraint of a subset type or newtype must be well-formed.
- More programs verify: `a[i] in a[..]`, `multiset(a[..n + 1])`, facts about heap functions whose arguments are parts of a set, `x in m` of a multiset in a quantifier, and `{:autotriggers false}` now work as in Dafny.
- The checks and preconditions contain the bodies of the predicates, as in Dafny. Some programs that had a time-out now verify.
- Options that had no effect now work as in Dafny: `--warn-shadowing`, `--warn-missing-constructor-parentheses`, `--find-project`, and `--methods-to-test`. An unknown key or a wrong value type in `[options]` of `dfyconfig.toml` gives the message of Dafny.
- Fixed false proofs: a function, lambda expression, constant or type constraint could call a function that reads more than the `reads` clause permits. The clause now also applies to the fields that it names, and to methods with `--reads-clauses-on-methods`.
- The body of an iterator is always checked, and `yield`, `yield requires`, `yield ensures`, `Valid()` and `MoveNext()` follow the rules of Dafny. The parameters and the yield histories of an iterator cannot be assigned.
- `yield` checks the number and the types of its values, and an iterator cannot assign its own parameters. An error in a postcondition of an iterator is at its body.
- `f.requires(x)` and `f.reads(x)` of a function value need the same `reads` clause as `f(x)`, also in the form `(f.requires)(x)`. An argument of type `-->` or `->` reads nothing.
- The branches of `if *` count as one verified part.
- `new` finds the anonymous constructor and uses its default values, and the default values of iterator parameters work.
- `--enforce-determinism` applies the rules of Dafny, and gives exit code `1` together with `--relax-definite-assignment`.
- Added the warnings of Dafny about redundant `match` branches, unusual indentation, and methods in failure types. All warnings are in the order of Dafny. These warnings give exit code `2` without `--allow-warnings`.
- `audit`, `format`, `measure-complexity`, and `--log-format text|csv|trx` write the reports of Dafny. `--no-verify` shows that nothing was verified.
- Errors, warnings, and related locations have the line and the column of Dafny: at the operator of `1 / x`, the parenthesis of a call, the name of a member or of a declaration, and the part of a condition that fails. They are also in the order of Dafny.
- Included files are read in the order of Dafny, and programs with deep nesting no longer stop the program.
- `find-dead-code` finds the same blocks as Dafny, writes its output and its coverage report, and accepts its options.
- `--library` accepts a `.dfy` file, a folder, and a list with commas. `run`, `build`, `translate`, and `test` stop after the warning about such a file, unless `--allow-warnings` is given.
- `dfyconfig.toml` accepts file names in another letter case, numbers for the values of an option, and an empty array.
- A comparison of a local variable with `null` gives a warning only if the variable cannot be null.
- Fixed a WebAssembly trap (out of memory) in `compileToVcs`, `compileToVcsBatched` and `compileToVcsSession` on large programs. Each script is now made, written and dropped before the next one. A result that does not fit in one string, or memory that ends while the conditions are made, is `ok: false` with an error diagnostic.
- Added `compileToVcsSessionParts` and `compileProjectToVcsSessionParts` to `@ontoapp/bayleaf`: they give a session of any total size in parts.
- A WebAssembly trap in `@ontoapp/bayleaf` or the playground is now an error with a clear text, and the next call uses a new instance where the runtime permits it.
- `@ontoapp/bayleaf` loads in Bun without a plugin.
- The resolver finds the types of local variables and the omitted type arguments as Dafny does. For example, a local variable keeps the type `nat` of an element of a `seq<nat>`, but has the type `int` after `n + 1`.
- Added the errors of Dafny about types that nothing in the program determines, type arguments without the necessary characteristics such as `(==)` and `(0)`, wrong bounds of type arguments, duplicate names, and members that a type must or cannot declare again from its traits.
- Modules that import or contain a module with errors are not checked, as in Dafny.
- The verifier knows that a function value of type `->` has no precondition if its parameters have scalar types, or collections and tuples of them.
- Added `KNOWN_BUGS.md`, a list of the bugs of Dafny that bayleaf found and how bayleaf treats them.
- The verifier accepts a declared function for an arrow type only if the declaration gives that type, as in Dafny: `var f: nat -> nat := Abs` with `function Abs(x: int): int` is an error, also if all results are in `nat`. The body decides only for lambda expressions.
- An `if` or `match` expression between functions of different types gets the arrow type that Dafny gives it.
- A function of type `D -> R` is a function without a precondition also after an assignment to a variable of type `D --> R`, if `D` is a datatype, an opaque type or a type parameter.
- Operators such as `in` and `==` require operands that support equality, matching Dafny.
- Rejects assigning a value-trait expression to an `object` array element under `--type-system-refresh` and `--general-traits`, and checks type arguments of objects in collections and tuples.
- The variance of type parameters, and the number of type arguments of types, functions, methods, constructors and datatype values are checked as in Dafny. Before, for example, `D<int, int>` was accepted for a type `D<T>`.
- Constructors can have type parameters, and a constructor of a generic class can use its precondition with the type arguments of the class.
- A statement with a ghost guard is a ghost statement, so an empty `if` with a ghost condition is accepted. Ghost witnesses, ghost components of tuples, and `x :| P` with a ghost `P` or a field as target give the errors of Dafny. Errors about ghost members have the text and the position of Dafny.
- `--verbose` adds the identifier and the explanation of each error, and lists the translated files. `--progress Symbol|Batch` shows each declaration and each part of its proof.
- `--spill-translation` keeps the translated files of `run` and `build`. `--emit-uncompilable-code` translates programs that the Rust backend does not support.

## [0.5.0] - 2026-12-23

- Added `bayleaf-prover`, a pure-Rust fast-path prover. An independent checker verifies each proof before the result is used, and Z3 solves every VC that the prover cannot prove.
- Added a three-level cache: whole-program results, per-member results with dependency tracking, and a structural VC cache that stores `unsat` and deterministic `sat` results.
- Cold verification builds Z3 ASTs directly instead of SMT-LIB2 text, falls back to SMT-LIB2 when necessary, shares preambles between VCs, and prunes declarations with bitsets.
- Added `compileToVcsSession` to `@ontoapp/bayleaf`: a shared preamble, one delta per VC, and an optional member filter.
- Added the `BAYLEAF_PROFILE=1` environment variable, which writes one JSON line of pipeline timings to stderr.

## [0.4.0] - 2026-12-22

- Added `compileToVcsBatched` to `@ontoapp/bayleaf`: disjunctive VC batches with per-VC fallback queries.
- Added support for `hide`, `reveal`, isolated `call by { ... }` blocks, and `--default-function-opacity autoRevealDependencies`.
- Fixed SMT-LIB2 encoding errors for refined opaque types, exported synonym types, boxed references, and captured old or labeled heaps.
- Completed the multiset theory (disjointness, difference, intersection) and added runtime type tags for parameterized classes and arrays.
- Fixed slow or timed-out proofs: double solver runs on failed VCs, trigger loops in `least` and `greatest` predicates, mixed-width bit-vector shifts, and conversions from wide bit-vectors to `char`.
- The `compat-harness --verify-lit` run now covers 19 upstream suites (`809` tests).

## [0.3.2] - 2026-12-22

- `assume` without `{:axiom}` now gives the Dafny warning and exits with code `2`, unless `--allow-warnings` or `--allow-axioms` is set.
- Reserved the keywords `assigned`, `colemma`, `copredicate`, `inductive`, `nameonly`, and `replaces`, and rejected declared names that start with `_`, as Dafny does.
- Fixed datatype update checks, ordering operand rules, cardinality on types that are not finite collections, and definite assignment in `assume`.
- Fixed a trigger loop on recursive datatypes, slow checks of large `seq` literals, and the time budget for each VC with in-process Z3.
- WASM diagnostics include a `severity` field.

## [0.3.1] - 2026-12-21

- Added `@ontoapp/bayleaf`, an npm package with a WebAssembly build for Cloudflare Workers, browsers, Bun, and Node.
- Added the `--log-format json` verification log with assertion spans and counterexample bindings; `json;LogFileName=-` writes it to stdout.
- Added prebuilt binaries for `x86_64-apple-darwin` and `aarch64-unknown-linux-gnu`.

## [0.3.0] - 2026-12-21

- Cold verification is `2.17x` faster than `v0.2.0` (`28.9x` faster than Dafny `4.11.0`, `0.478 s` vs `13.796 s`; `74.6x` warm at `0.185 s`; `35.6x` resolve at `0.158 s`; `16.0x` CLI cold start at `7.3 ms`).
- Added gated datatype/container rank axioms, interned ground sequence displays (`$SeqLit#N`), model-free disjunctive VC batching with selector guards, fast-capped incremental/non-incremental solver scheduling, and CLI exit skipping AST/Boogie drop teardown.
- Fixed datatype constructor/destructor name collisions, exact self-result calls in function `ensures` falsely marking functions recursive, opaque `reveal_` constants pulling uncalled axioms into `CheckWellformed`, stale char-index cast types, and `arith.solver=6` fallback for incomplete real arithmetic.
- Verified `100.0%` parity against upstream Dafny `4.11.0` LitTests (`1769/1769` parse/resolve, `721/721` verify with `0` errors, `45/45` compile/execute on all 6 targets `rs`/`js`/`py`/`go`/`cs`/`java`, `12/12` mutation checks with `0` false accepts, `5/5` CLI smoke checks), plus `575/575` real-world LemmaScript proofs with zero external Z3 or .NET dependencies.
- Added LemmaScript `PATH` override documentation (global symlink, per-command shim, and GitHub Actions workflow) to `README.md`.

## [0.2.0] - 2026-12-19

- Z3 is bundled in the binary and runs in-process, so no external Z3 installation is necessary.
- Verification reached `721/721` upstream LitTest parity.
- The Python, C#, Java, and Go backends reached `45/45` upstream LitTest `comp` parity.
- Improved related-location and timeout diagnostics to match Dafny.

## [0.1.0] - 2026-12-18

- Pure-Rust (`#![forbid(unsafe_code)]`, zero third-party workspace dependencies) drop-in replacement for Dafny `4.11.0`, published as 11 crates on crates.io (`bayleaf-core` through `bayleaf-cli`) and as prebuilt `aarch64-apple-darwin` and `x86_64-unknown-linux-gnu` release binaries.
- Full CLI, UTF-16 diagnostic spans, exit codes `0..5`, config-aware lexer/parser, name/type resolution, Boogie `3.5.5` lowering and WP VCGen, warm Z3 worker pool, and SHA-256 `unsat` cache.
- Code generation for `rs`, `js`, `py`, `go`, `cs`, and `java` (`45/45` Rust and `45/45` JavaScript upstream LitTest `comp` parity), plus `bayleaf-lsp`, `format`, `audit`, `measure-complexity`, and experimental commands (`doc`, `generate-tests`, `find-dead-code`, `merge-coverage-reports`).
- Parity results: `1769/1769` (`100.0%`) upstream LitTest parse/resolve, `718/721` (`99.6%`, `0` SMT-LIB errors) upstream LitTest verify, `12/12` mutation checks, and `5/5` CLI smoke checks.
- Benchmarks vs Dafny `4.11.0` (Apple M2 Max, `Darwin arm64`, `rustc 1.100.0`, Z3 `5.5.0`, `--release`): `31.3x` CLI cold start, `103.1x` resolve, `18.5x` cold verify, and `55.5x` warm verify.
- Upstream Dafny sync tooling (`scripts/sync_upstream_dafny.sh`, `Justfile` recipes, `.github/workflows/upstream-watch.yml`, and `docs/upstream-sync.md`).
