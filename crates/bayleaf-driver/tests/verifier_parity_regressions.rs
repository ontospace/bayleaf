//! Regression tests for verifier parity fixes against the pinned upstream Dafny nightly.

use std::path::PathBuf;

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn run(args: &[&str], stdin: Option<&str>) -> (ExitValue, String) {
    let opts = parse_cli_args(args).expect("parse args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, stdin.map(str::to_owned), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

fn fixture(rel: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(rel)
        .to_string_lossy()
        .into_owned()
}

#[test]
fn by_method_does_not_duplicate_wellformedness_proc() {
    let path = fixture("options/cp3.dfy");
    let (exit, out) = run(&["verify", "--allow-warnings", "--no-cache", &path], None);
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 6 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn if_widened_arrow_preserves_empty_reads_axiom() {
    let path = fixture("function_values_in_clauses.dfy");
    let (exit, out) = run(&["verify", "--allow-warnings", "--no-cache", &path], None);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 9 verified, 22 errors"),
        "out={out}"
    );
}

#[test]
fn error_limit_defaults_to_five_per_procedure_and_supports_zero() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../bayleaf-boogie/tests/golden/connective_chains.dfy")
        .to_string_lossy()
        .into_owned();
    let (exit, out) = run(&["verify", "--allow-warnings", "--no-cache", &path], None);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 4 verified, 139 errors"),
        "out={out}"
    );

    let (exit_unlim, out_unlim) = run(
        &[
            "verify",
            "--allow-warnings",
            "--no-cache",
            "--error-limit:0",
            &path,
        ],
        None,
    );
    assert_eq!(exit_unlim, ExitValue::VerificationError, "out={out_unlim}");
    assert!(
        out_unlim.contains("Dafny program verifier finished with 4 verified, 153 errors"),
        "out={out_unlim}"
    );
}

#[test]
fn greatest_lemma_ordinal_vs_nat_and_limit_continuity() {
    let prefix = fixture("options/warn/prefix-3.dfy");
    let (exit, out) = run(&["verify", "--allow-warnings", "--no-cache", &prefix], None);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 0 verified, 7 errors"),
        "out={out}"
    );

    let progress = fixture("options/progress/p.dfy");
    let (exit_p, out_p) = run(
        &["verify", "--allow-warnings", "--no-cache", &progress],
        None,
    );
    assert_eq!(exit_p, ExitValue::VerificationError, "out={out_p}");
    assert!(
        out_p.contains("Dafny program verifier finished with 3 verified, 12 errors"),
        "out={out_p}"
    );

    let src = concat!(
        "greatest predicate Q(x: int)\n",
        "greatest lemma G_ord[ORDINAL]() ensures Q(1) { while true }\n",
        "greatest predicate Qn[nat](x: int)\n",
        "greatest lemma G_nat[nat]() ensures Qn(1) { while true }\n",
    );
    let (exit_s, out_s) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(src),
    );
    assert_eq!(exit_s, ExitValue::VerificationError, "out={out_s}");
    assert!(
        out_s.contains("Dafny program verifier finished with 1 verified, 1 error"),
        "out={out_s}"
    );
}

#[test]
fn trait_override_check_is_separate_procedure() {
    let path = fixture("positions/declarations.dfy");
    let (exit, out) = run(&["verify", "--allow-warnings", "--no-cache", &path], None);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 3 verified, 23 errors"),
        "out={out}"
    );
}

#[test]
fn array_2d_element_alloc_assumption_in_old_and_modifies() {
    let src = concat!(
        "method Modify2D(arr: array<array<int>>, i1: nat, i2: nat, val: int)\n",
        "  requires i1 < arr.Length && i2 < arr[i1].Length\n",
        "  requires forall i, j :: 0 <= i < j < arr.Length ==> arr[i] != arr[j]\n",
        "  modifies arr[i1]\n",
        "  ensures arr[i1][i2] == val\n",
        "  ensures forall i, j :: 0 <= i < arr.Length && 0 <= j < arr[i].Length && (i != i1 || j != i2) ==> arr[i][j] == old(arr[i][j])\n",
        "{\n",
        "  arr[i1][i2] := val;\n",
        "}\n",
    );
    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 2 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn multiset_empty_from_set_and_seq_membership_axioms() {
    let src = concat!(
        "datatype State = State(m: map<int, bool>)\n",
        "datatype MyDt = MakeA(x: int, bool) | MakeB(s: multiset<int>, t: State)\n",
        "lemma EmptyFromSet(a: MyDt, b: MyDt)\n",
        "  requires a.MakeB? && b.MakeB?\n",
        "  requires a.s == multiset(a.t.m.Keys) && |b.s| == 0\n",
        "  requires a.t.m == map[] && |b.t.m| == 0\n",
        "{\n",
        "  assert a == b;\n",
        "}\n",
        "lemma SeqMultisetWitness(s: seq<int>, t: seq<int>)\n",
        "  requires multiset(s) == multiset(t)\n",
        "  ensures forall i :: 0 <= i < |s| ==> exists j :: 0 <= j < |t| && s[i] == t[j]\n",
        "{\n",
        "  assert forall i :: 0 <= i < |s| ==> s[i] in multiset(t);\n",
        "}\n",
        "method SortFive(a: array<int>)\n",
        "  modifies a\n",
        "  ensures multiset(a[..]) == multiset(old(a[..]))\n",
        "  ensures forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j]\n",
        "method TestSortFive() {\n",
        "  var a := new int[] [9, 4, 3, 6, 8];\n",
        "  assert a[..] == [9, 4, 3, 6, 8];\n",
        "  SortFive(a);\n",
        "  assert a[..] == [3, 4, 6, 8, 9];\n",
        "}\n",
    );
    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 6 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn multiset_opaque_type_equality_uses_seq_contains_boxing() {
    let src = concat!(
        "type T\n",
        "ghost function f(a: T): bool\n",
        "method Select(s1: seq<T>) returns (r: seq<T>)\n",
        "  ensures forall e: T :: f(e) ==> multiset(s1)[e] == multiset(r)[e]\n",
        "  ensures forall e: T :: !f(e) ==> 0 == multiset(r)[e]\n",
        "method Main(s1: seq<T>) {\n",
        "  var r1 := Select(s1);\n",
        "  var r2 := Select(s1);\n",
        "  assert multiset(r1) == multiset(r2);\n",
        "}\n",
    );
    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 1 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn greatest_lemma_induction_false_still_uses_limit_continuity() {
    let src = concat!(
        "codatatype Stream<T> = Cons(head: T, tail: Stream)\n",
        "ghost function Up(n: int): Stream<int> { Cons(n, Up(n + 1)) }\n",
        "ghost function Inc(s: Stream<int>): Stream<int> { Cons(s.head + 1, Inc(s.tail)) }\n",
        "greatest lemma {:induction false} CoUpLemma(n: int)\n",
        "  ensures Inc(Up(n)) == Up(n + 1)\n",
        "{\n",
        "  CoUpLemma(n + 1);\n",
        "}\n",
        "greatest predicate Pos(s: Stream<int>) { s.head > 0 && Pos(s.tail) }\n",
        "greatest lemma {:induction false} UpPos(n: int)\n",
        "  requires n > 0\n",
        "  ensures Pos(Up(n))\n",
        "{\n",
        "  UpPos(n + 1);\n",
        "}\n",
    );
    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 2 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn least_lemma_such_that_unfolds_at_nat_prefix() {
    let src = concat!(
        "module A {\n",
        "  ghost predicate Init(s: int) { s == 0 }\n",
        "  ghost predicate Next(s: int, s': int) { s' == s + 1 }\n",
        "  least predicate Reachable(s: int) {\n",
        "    Init(s) || (exists s0 :: Reachable(s0) && Next(s0, s))\n",
        "  }\n",
        "}\n",
        "module B {\n",
        "  import A\n",
        "  least lemma ReachableImpliesNonneg(s: int)\n",
        "    requires A.Reachable(s)\n",
        "    ensures s >= 0\n",
        "  {\n",
        "    if A.Init(s) {\n",
        "    } else {\n",
        "      var s0: int :| A.Reachable(s0) && A.Next(s0, s);\n",
        "      ReachableImpliesNonneg(s0);\n",
        "    }\n",
        "  }\n",
        "}\n",
    );
    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 1 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn greatest_lemma_two_step_codatatype_unfold_at_limit_ordinal() {
    let src = concat!(
        "codatatype Stream<T> = Cons(hd: T, tl: Stream)\n",
        "ghost function zip(xs: Stream, ys: Stream): Stream { Cons(xs.hd, Cons(ys.hd, zip(xs.tl, ys.tl))) }\n",
        "ghost function even(xs: Stream): Stream { Cons(xs.hd, even(xs.tl.tl)) }\n",
        "ghost function odd(xs: Stream): Stream { even(xs.tl) }\n",
        "greatest lemma EvenOddLemma(xs: Stream)\n",
        "  ensures zip(even(xs), odd(xs)) == xs\n",
        "{ EvenOddLemma(xs.tl.tl); }\n",
        "greatest lemma EvenZipLemma(xs: Stream, ys: Stream)\n",
        "  ensures even(zip(xs, ys)) == xs\n",
        "{}\n",
    );
    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 2 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn default_time_limit_is_30s_and_zero_disables_it() {
    use bayleaf_core::{DEFAULT_VERIFICATION_TIME_LIMIT_SECS, DafnyOptions};
    assert_eq!(DEFAULT_VERIFICATION_TIME_LIMIT_SECS, 30);

    let default_opts = DafnyOptions::default();
    assert_eq!(
        default_opts.effective_verification_time_limit(None),
        Some(30)
    );
    assert_eq!(
        default_opts.effective_verification_time_limit(Some(7)),
        Some(7)
    );
    assert_eq!(
        default_opts.effective_verification_time_limit(Some(0)),
        None
    );

    let zero_opts =
        parse_cli_args(["verify", "--verification-time-limit:0", "--stdin"]).expect("parse args");
    assert_eq!(zero_opts.effective_verification_time_limit(None), None);
    assert_eq!(
        zero_opts.effective_verification_time_limit(Some(12)),
        Some(12)
    );

    let explicit_opts =
        parse_cli_args(["verify", "--verification-time-limit:15", "--stdin"]).expect("parse args");
    assert_eq!(
        explicit_opts.effective_verification_time_limit(None),
        Some(15)
    );
}

#[test]
fn included_dfy_validates_non_reference_trait_reads_clause() {
    let dir = std::env::temp_dir().join(format!("bayleaf-frame-include-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let inc = dir.join("base.dfy");
    let main = dir.join("main.dfy");
    std::fs::write(
        &inc,
        "trait T {\n  ghost predicate Valid() reads this { true }\n}\n",
    )
    .expect("write inc");
    std::fs::write(&main, "include \"base.dfy\"\nmethod M() {}\n").expect("write main");
    let main_s = main.to_string_lossy().into_owned();
    let (exit, out) = run(&["verify", "--no-cache", &main_s], None);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(exit, ExitValue::DafnyError, "out={out}");
    assert!(
        out.contains(
            "a reads clause can only refer to reference types (consider declaring the trait 'T' with 'extends object')"
        ),
        "out={out}"
    );
    assert!(
        out.contains("1 resolution/type errors detected in main.dfy"),
        "out={out}"
    );
}

#[test]
fn let_such_that_in_recursive_fn_deduplicates_skolem_and_skips_unused_fuel() {
    let src = concat!(
        "ghost function SetProduct(s: set<int>): int {\n",
        "  if s == {} then 1\n",
        "  else var x :| x in s; x * SetProduct(s - {x})\n",
        "}\n",
    );
    let opts = parse_cli_args(["verify", "--allow-warnings", "--no-cache", "--stdin"])
        .expect("parse args");
    let mut sm = bayleaf_core::SourceMap::new();
    let loaded =
        bayleaf_syntax::load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
    let resolved = bayleaf_resolve::resolve_units(&loaded.units, &opts).expect("resolve");
    let rewritten = bayleaf_rewrite::rewrite_program(&resolved, &opts);
    let bpl = bayleaf_boogie::translate_to_boogie(&rewritten, &opts);
    let text = bayleaf_boogie::format_boogie_program(&bpl);
    let let_st_decls: Vec<&str> = text
        .lines()
        .filter(|l| l.starts_with("function LetST_"))
        .collect();
    assert_eq!(
        let_st_decls.len(),
        1,
        "expected exactly one deduplicated LetST symbol, got: {let_st_decls:?}"
    );
    assert!(
        !let_st_decls[0].contains("$ly"),
        "pure `x in s` witness must not capture $ly: {}",
        let_st_decls[0]
    );
}

#[test]
fn prime_mod_quantifier_gets_mod_trigger() {
    let src =
        "ghost predicate prime(n: nat) { n > 1 && (forall nr | 1 < nr < n :: n % nr != 0) }\n";
    let opts = parse_cli_args(["verify", "--allow-warnings", "--no-cache", "--stdin"])
        .expect("parse args");
    let mut sm = bayleaf_core::SourceMap::new();
    let loaded =
        bayleaf_syntax::load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
    let resolved = bayleaf_resolve::resolve_units(&loaded.units, &opts).expect("resolve");
    let rewritten = bayleaf_rewrite::rewrite_program(&resolved, &opts);
    let bpl = bayleaf_boogie::translate_to_boogie(&rewritten, &opts);
    let text = bayleaf_boogie::format_boogie_program(&bpl);
    assert!(
        text.contains("{ Mod("),
        "expected Mod auto-trigger in prime predicate axiom, got:\n{text}"
    );
}

#[test]
fn stdlib_resolve_error_summary_names_user_file_not_doo() {
    let dir = std::env::temp_dir().join(format!("bayleaf-stdlib-summary-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let main = dir.join("user_input.dfy");
    std::fs::write(&main, "method M() { var x: int := true; }\n").expect("write main");
    let main_s = main.to_string_lossy().into_owned();
    let (exit, out) = run(
        &["verify", "--standard-libraries", "--no-cache", &main_s],
        None,
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(exit, ExitValue::DafnyError, "out={out}");
    assert!(
        out.contains("resolution/type errors detected in user_input.dfy"),
        "out={out}"
    );
    assert!(
        !out.contains("detected in DafnyStandardLibraries.doo"),
        "out={out}"
    );
}

#[test]
fn mod_wrapping_recursive_call_does_not_become_looping_ih_trigger() {
    let src = concat!(
        "ghost predicate EVEN(n: nat) { n % 2 == 0 }\n",
        "ghost function binom(a: nat, b: nat): nat {\n",
        "  if b == 0 then 1 else if a == 0 then 0 else binom(a-1, b) + binom(a-1, b-1)\n",
        "}\n",
        "lemma Lucas_Binary(a: nat, b: nat)\n",
        "  ensures binom(a, b) % 2 == if EVEN(a) && !EVEN(b) then 0 else binom(a / 2, b / 2) % 2\n",
        "{\n",
        "  if a == 0 || b == 0 {} else {\n",
        "    Lucas_Binary(a - 1, b);\n",
        "    Lucas_Binary(a - 1, b - 1);\n",
        "  }\n",
        "}\n",
    );
    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(src),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 4 verified, 0 errors"),
        "out={out}"
    );
}
