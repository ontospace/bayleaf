//! Source locations for SMT option failures.
//!
//! The prover sets global parameters after opening the session and again
//! after setting the limits of a particular task. Z3 reports columns in
//! the actual option command. The surrounding lines in its process input
//! include reset commands that are absent from a solver log.
use std::collections::HashSet;
use std::io::Write;

use bayleaf_boogie::{BBinOp, BoogieCmd, BoogieExpr, BoogieProc, BoogieProgram, BoogieSort};
use bayleaf_smt::prover_options::ParameterError;
use bayleaf_vc::VerificationCondition;

const HANDSHAKE: &str = "(reset)
(set-option :rlimit 0)
; did a full reset
(reset)
(get-info :name)
(set-option :print-success false)
(set-info :smt-lib-version 2.6)
(set-option :produce-models true)
";

/// A triggered axiom occupies its main line and a line for each
/// attribute and continuation. A weight and pattern can share the
/// continuation.
fn triggered(patterns: usize, weights: usize) -> usize {
    1 + patterns + weights + patterns.max(weights)
}

/// Count the wrappers retained by the erased assertion. Positive equality
/// and non-strict bounds use the literal term. The corresponding negative
/// checks use the unwrapped argument. An integer or real literal also
/// requires the polymorphic literal for its boxed image.
fn literal_types(expr: &BoogieExpr, types: &mut HashSet<&'static str>) {
    match expr {
        BoogieExpr::BoolLit(_) => {
            types.insert("Lit");
        }
        BoogieExpr::Binary(BBinOp::Eq | BBinOp::Ge | BBinOp::Le, l, r) => {
            for arg in [&**l, &**r] {
                if let BoogieExpr::App(name, _) = arg {
                    match name.as_str() {
                        "LitInt" => types.extend(["LitInt", "Lit"]),
                        "LitReal" => types.extend(["LitReal", "Lit"]),
                        _ => {}
                    }
                }
            }
        }
        BoogieExpr::Binary(BBinOp::And | BBinOp::Or | BBinOp::Implies, l, r) => {
            literal_types(l, types);
            literal_types(r, types);
        }
        _ => {}
    }
}

/// Additional declarations and axioms surviving the erasure of a
/// primitive function contract or a sequence domain check.
fn type_frame(function: bool, sequence: bool) -> usize {
    if !function && !sequence {
        return 0;
    }
    let tag = ["T", "TagT", "alloc", "Tag", "$Is"];
    // distinct, the type tag equation, and the primitive membership axiom.
    let mut count = tag.len() + 2 + 1 + triggered(1, 0);
    if function {
        // Signature and canCall, definition and consequence.
        count += 2 + 2 * triggered(1, 0);
    }
    if sequence {
        let symbols = [
            "TagSeq",
            "Seq#Length",
            "Seq#Empty",
            "$IsAllocBox",
            "$IsAlloc",
            "$IsBox",
            "SeqType",
            "TSeq",
            "Seq#Index",
            "Inv0_TSeq",
        ];
        let laws = [
            "allocated box",
            "primitive box",
            "box membership",
            "nonnegative length",
            "element tag projection",
            "sequence tag",
            "sequence box",
            "empty converse",
            "primitive allocation",
        ];
        // Empty length and the sequence constructor are ground. Sequence
        // membership and allocation both quantify over the index as well.
        count += symbols.len() + laws.len() * triggered(1, 0) + 2 + 2 * triggered(2, 0);
    }
    count
}

/// Count commands by declaration kind. For a different collection theory,
/// report the native SMT command's location.
fn task_frame(proc: &BoogieProc, vc: &VerificationCondition) -> Option<usize> {
    let function = !proc.is_method_or_ctor
        && proc.kind == "well-formedness"
        && vc
            .smt2
            .lines()
            .any(|l| l.starts_with("(declare-fun ") && l.contains("#canCall"));
    let sequence = proc.params.iter().any(|(_, s)| *s == BoogieSort::Seq);
    if (!proc.is_method_or_ctor || proc.has_call) && !function
        || proc.params.iter().chain(&proc.locals).any(|(_, s)| {
            !matches!(
                s,
                BoogieSort::Seq
                    | BoogieSort::Int
                    | BoogieSort::Bool
                    | BoogieSort::Real
                    | BoogieSort::Fp32
                    | BoogieSort::Fp64
            )
        })
    {
        return None;
    }
    // The declarations of U, T, real_pow, the two ordering predicates,
    // tickleBool and its ground assertion.
    let base = 2 + 1 + 2 + 2;
    // Two map casts and a constructor, then a type tag and both casts for
    // each primitive. Ten heap helpers accompany the heap map selection.
    let primitives = [BoogieSort::Bool, BoogieSort::Int, BoogieSort::Real];
    let declarations = 2 + 1 + 3 * primitives.len() + 1 + 10;
    let cast_inverses = triggered(2 * primitives.len(), 0);
    let map_casts = triggered(1, 0) + triggered(1, 1);
    // Five weighted heap/type implications and two triggered projections
    // in one conjunction. The store-select axiom is a separate command.
    let heap_axioms = 1 + 2 * (5 + 2) + triggered(1, 0);
    let mut literal_sorts = HashSet::new();
    for command in &proc.body {
        if let BoogieCmd::Assert(_, expr) = command {
            literal_types(expr, &mut literal_sorts);
        }
    }
    let literals = literal_sorts.len() * (1 + 2 * triggered(1, 0));
    // push, ControlFlow, four heap/frame constants, two heap predicates,
    // and the free scalar parameters.
    // A type tag hoists alloc into the shared declarations. Function
    // specifications also have a result symbol in their local frame.
    let frame = [
        "ControlFlow",
        "$frame",
        "null",
        "$Heap",
        "$IsGoodHeap",
        "$IsHeapAnchor",
    ];
    let task = 1
        + frame.len()
        + usize::from(!sequence && !function)
        + usize::from(function)
        + proc.params.len()
        + type_frame(function, sequence);
    Some(base + declarations + cast_inverses + map_casts + heap_axioms + literals + task)
}

fn task_line(
    error: &ParameterError,
    vc: &VerificationCondition,
    program: &BoogieProgram,
) -> Option<usize> {
    let procedure = program.procs.iter().find(|proc| proc.name == vc.name)?;
    let frame = task_frame(procedure, vc)?;
    // print-success, version and model generation are in the handshake.
    let defaults = vc
        .smt2
        .lines()
        .take_while(|l| !l.is_empty())
        .filter(|l| {
            l.starts_with("(set-option :")
                && !l.starts_with("(set-option :print-success ")
                && !l.starts_with("(set-option :produce-models ")
                && !l.starts_with("(set-option :timeout ")
                && !l.starts_with("(set-option :rlimit ")
        })
        .count()
        .checked_sub(error.count)?;
    let options_end = "; done setting options\n\n\n(set-info :category \"industrial\")\n";
    let limits = ["timeout", "rlimit"];
    Some(
        HANDSHAKE.lines().count()
            + error.count
            + defaults
            + options_end.lines().count()
            + frame
            + limits.len()
            + error.index
            + 1,
    )
}

pub fn report(
    errors: &[ParameterError],
    vcs: &[VerificationCondition],
    program: &BoogieProgram,
    out: &mut impl Write,
) {
    for error in errors {
        for _ in vcs {
            let line = HANDSHAKE.lines().count() + error.index + 1;
            let _ = writeln!(out, "Prover error: line {line} {}\n", error.detail);
        }
    }
    if let [error] = errors {
        for vc in vcs {
            let at = task_line(error, vc, program).or_else(|| {
                vc.smt2
                    .lines()
                    .position(|l| l == error.command)
                    .map(|i| i + 1)
            });
            if let Some(line) = at {
                let _ = writeln!(out, "Prover error: line {line} {}\n", error.detail);
            }
        }
    }
}
