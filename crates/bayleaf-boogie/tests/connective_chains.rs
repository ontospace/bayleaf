//! Lowered output of `&&`, `||`, `==>` and `<==` chains.

use bayleaf_boogie::{BoogieProgram, format_boogie_program, translate_to_boogie};
use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::load_program_with_includes;

/// The lowered program without the prelude and the core declarations.
fn lower(src: &str) -> String {
    let opts = DafnyOptions::default();
    let mut sm = SourceMap::new();
    let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
    let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
    let rewritten = rewrite_program(&resolved, &opts);
    let mut bpl = translate_to_boogie(&rewritten, &opts);
    let decls = bpl.decls.split_off(bpl.core_decl_count);
    format_boogie_program(&BoogieProgram {
        prelude_text: String::new(),
        core_decl_count: 0,
        decls,
        procs: bpl.procs,
        proof_deps: Vec::new(),
    })
}

fn assert_golden(src: &str, expected: &str) {
    let actual = lower(src);
    for (idx, (a, e)) in actual.lines().zip(expected.lines()).enumerate() {
        assert_eq!(a, e, "first difference at golden line {}", idx + 1);
    }
    assert_eq!(actual.len(), expected.len());
}

/// The golden text was captured before well-formedness lowering shared the lowered left operand,
/// updated when guarded well-formedness obligations switched to `if (cond)` blocks, and has a
/// check for each part of a postcondition. The Even predicate uses the same Mod
/// symbol for a ground witness as for a symbolic divisor, like the pinned nightly.
/// The correctness procedure for M keeps the forall and its guarded
/// instance at the literal endpoint from |s| > 5. The well-formedness
/// procedure must still establish the precondition before assuming it.
/// Fresh-name numbers and emitted declarations are part of the comparison.
#[test]
fn chains_lower_to_the_golden_text() {
    assert_golden(
        include_str!("golden/connective_chains.dfy"),
        include_str!("golden/connective_chains.bpl"),
    );
}

/// As above, for the `#canCall` conjuncts of function definition axioms.
#[test]
fn can_call_chains_lower_to_the_golden_text() {
    assert_golden(
        include_str!("golden/can_call_chains.dfy"),
        include_str!("golden/can_call_chains.bpl"),
    );
}

#[test]
fn conversions_to_real_remove_only_the_integer_literal_marker() {
    let actual = lower(
        r"method Check(i: int) {
  assert (0 as real) == 0.0;
  assert (-2 as real) == -2.0;
  assert ((1 + 2) as real) == 3.0;
  assert (3.0 as int) == 3;
  assert ((i + 1) as real) == (i as real) + 1.0;
}",
    );
    assert!(
        actual.contains("Real#FromInt(0) == LitReal(0.0)"),
        "{actual}"
    );
    assert!(actual.contains("Real#FromInt((1 + 2))"), "{actual}");
    assert!(!actual.contains("Real#FromInt(LitInt("), "{actual}");
    assert!(
        actual.contains("Real#Floor(LitReal(3.0)) == LitInt(3)"),
        "{actual}"
    );
}

#[test]
fn collection_comparisons_use_the_values_inside_literal_markers() {
    let actual = lower(
        r"predicate Compare(s: seq<int>, t: set<int>, b: multiset<int>, m: map<int,int>, k: int)
{
  s != [] && {} == t && b == multiset{} && map[] != m && k == 0
}",
    );
    for kind in ["Seq", "Set", "MultiSet", "Map"] {
        assert!(actual.contains(&format!("{kind}#Equal(")), "{actual}");
        assert!(actual.contains(&format!("{kind}#Empty")), "{actual}");
        assert!(!actual.contains(&format!("Lit{kind}(")), "{actual}");
    }
    assert!(actual.contains("== LitInt(0)"), "{actual}");
}

const LONG_CHAIN: usize = 1500;

fn long_chain(op: &str, operand: impl Fn(usize) -> String) -> String {
    let operands: Vec<String> = (0..LONG_CHAIN).map(operand).collect();
    operands.join(op)
}

/// The parser and the lowering recurse once per operand.
fn lower_with_large_stack(src: String) -> String {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || lower(&src))
        .expect("spawn")
        .join()
        .expect("lower")
}

fn assert_longest_chain(text: &str, op: &str) {
    let longest = text.lines().map(|l| l.matches(op).count()).max();
    assert!(longest >= Some(LONG_CHAIN - 1), "{op}: {longest:?}");
}

/// Before the lowered left operand was shared, the cost here was cubic in the chain length.
#[test]
fn long_chains_lower_each_operand_once() {
    for op in [" && ", " || "] {
        let chain = long_chain(op, |i| format!("x != {i}"));
        let text = lower_with_large_stack(format!(
            "lemma Chain(x: int)\n  requires {chain}\n  ensures x == x\n{{}}\n"
        ));
        assert_longest_chain(&text, op);
    }
}

/// As above, for a function body. Few operands are calls, because each call prints its guard.
#[test]
fn long_function_body_chains_lower_each_operand_once() {
    for op in [" && ", " || "] {
        let chain = long_chain(op, |i| {
            if i % 100 == 99 {
                format!("P(x + {i})")
            } else {
                format!("x != {i}")
            }
        });
        // The quantified copy also runs the bound-variable check on each prefix.
        let text = lower_with_large_stack(format!(
            "predicate P(x: int) {{ x > 3 }}\n\
             ghost predicate Chain(x: int) {{\n  {chain}\n}}\n\
             ghost predicate Bound(x: int) {{\n  forall y: int :: ({chain}) || P(y)\n}}\n"
        ));
        assert_longest_chain(&text, op);
        assert!(text.matches("P#canCall((").count() >= 2 * LONG_CHAIN / 100);
    }
}
