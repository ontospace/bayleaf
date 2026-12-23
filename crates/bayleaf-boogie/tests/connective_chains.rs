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
    })
}

/// The golden text was captured before well-formedness lowering shared the lowered left operand.
/// Fresh-name numbers and emitted declarations are part of the comparison.
#[test]
fn chains_lower_to_the_golden_text() {
    let actual = lower(include_str!("golden/connective_chains.dfy"));
    let expected = include_str!("golden/connective_chains.bpl");
    for (idx, (a, e)) in actual.lines().zip(expected.lines()).enumerate() {
        assert_eq!(a, e, "first difference at golden line {}", idx + 1);
    }
    assert_eq!(actual.len(), expected.len());
}

/// Before the lowered left operand was shared, the cost here was cubic in the chain length.
#[test]
fn long_chains_lower_each_operand_once() {
    const LEN: usize = 1500;
    let lower_chain = |op: &str| {
        let operands: Vec<String> = (0..LEN).map(|i| format!("x != {i}")).collect();
        let chain = operands.join(op);
        let src = format!("lemma Chain(x: int)\n  requires {chain}\n  ensures x == x\n{{}}\n");
        // The parser and the lowering recurse once per operand.
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn(move || lower(&src))
            .expect("spawn")
            .join()
            .expect("lower")
    };
    for op in [" && ", " || "] {
        let text = lower_chain(op);
        let longest = text.lines().map(|l| l.matches(op).count()).max();
        assert_eq!(longest, Some(LEN - 1), "{op}");
    }
}
