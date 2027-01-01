//! Regression tests for resolver parity against pinned upstream Dafny nightly.

use bayleaf_core::{DafnyOptions, GeneralTraits, Severity, SourceMap};
use bayleaf_resolve::model::hir::{TypedStmtKind, TypedVarInit};
use bayleaf_resolve::model::types::Ty;
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

fn run_resolve(
    source: &str,
    opts: &DafnyOptions,
) -> (
    Vec<String>,
    Vec<String>,
    Option<bayleaf_resolve::ResolvedProgram>,
) {
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(source.to_owned()), opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{source}");
    let fmt = |d: bayleaf_core::Diagnostic| {
        let file = sources.get(d.span.file).expect("diagnostic file");
        let at = file.line_col(d.span.start);
        let kind = match d.severity {
            Severity::Error => "Error",
            Severity::Warning => "Warning",
            Severity::Info => "Info",
        };
        format!("{},{}: {kind}: {}", at.line, at.col_zero_based, d.message)
    };
    match resolve_units(&loaded.units, opts) {
        Ok(program) => {
            let warnings = program.warnings.iter().cloned().map(fmt).collect();
            (Vec::new(), warnings, Some(program))
        }
        Err(diags) => {
            let errors = diags
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .cloned()
                .map(fmt)
                .collect();
            let warnings = diags
                .iter()
                .filter(|d| d.severity == Severity::Warning)
                .cloned()
                .map(fmt)
                .collect();
            (errors, warnings, None)
        }
    }
}

#[test]
fn mutable_fields_in_non_reference_types() {
    let default_opts = DafnyOptions::default();
    let legacy_opts = DafnyOptions {
        general_traits: GeneralTraits::Legacy,
        ..DafnyOptions::default()
    };

    let (errs, _, _) = run_resolve("trait T { var y: int }", &default_opts);
    assert_eq!(
        errs,
        vec![
            "1,14: Error: mutable fields are allowed only in reference types (consider declaring the field as a 'const' or declaring the trait with 'extends object')"
        ]
    );

    let (errs, _, _) = run_resolve("trait T { var y: int }", &legacy_opts);
    assert!(errs.is_empty(), "{errs:?}");

    let (errs, _, _) = run_resolve("trait T extends object { var y: int }", &default_opts);
    assert!(errs.is_empty(), "{errs:?}");

    let (errs, _, _) = run_resolve("trait T { const c: int }", &default_opts);
    assert!(errs.is_empty(), "{errs:?}");

    let (errs, _, _) = run_resolve(
        "datatype D = A { var x: int }\nnewtype N = int { var y: int }",
        &default_opts,
    );
    assert_eq!(
        errs,
        vec![
            "1,21: Error: mutable fields are allowed only in reference types (consider declaring the field as a 'const')",
            "2,22: Error: mutable fields are allowed only in reference types (consider declaring the field as a 'const')",
        ]
    );

    // Earlier body errors suppress post-resolution mutable trait field checks, matching Dafny.
    let (errs, _, _) = run_resolve(
        "trait T { var x: int }\nmethod M() { var y: int := true; }",
        &default_opts,
    );
    assert_eq!(
        errs,
        vec!["2,27: Error: boolean literal used as if it had type int"]
    );
}

#[test]
fn null_compared_or_used_as_non_reference_type() {
    let opts = DafnyOptions::default();
    let src = "\
trait Tr { }
trait RefTr extends object { }
method M(t: Tr, r: RefTr, n: int, s: iset<Tr>, si: iset<int>) {
  var a := null == t;
  var b := t == null;
  var c := null != n;
  var d := n != null;
  var e := null in s;
  var f := null in si;
  var g := null == r;
  var h := r == null;
  var x: Tr := null;
  var y: RefTr := null;
}
";
    let (errs, _, _) = run_resolve(src, &opts);
    assert_eq!(
        errs,
        vec![
            "4,11: Error: type of 'null' is a reference type, but it is used as Tr",
            "5,16: Error: type of 'null' is a reference type, but it is used as Tr",
            "6,11: Error: type of 'null' is a reference type, but it is used as int",
            "7,16: Error: type of 'null' is a reference type, but it is used as int",
            "8,11: Error: type of 'null' is a reference type, but it is used as Tr",
            "9,11: Error: type of 'null' is a reference type, but it is used as int",
            "12,15: Error: type of 'null' is a reference type, but it is used as Tr",
        ]
    );
}

#[test]
fn skipped_outer_module_suppresses_resolver_warnings() {
    let opts = DafnyOptions::default();
    let src = "\
lemma Pr() ensures true
method {:timeLimitMultiplier 2} {:timeLimit 3} TL() { }
module MM {
  trait Tr { }
  newtype nt = x: int | x == 0 witness (var t: Tr? := null; if t == null then 0 else 0)
  method M(t: Tr) {
    ghost var i: iset<Tr> := iset{};
    assert null != t && null in i;
  }
}
";
    let (errs, warns, _) = run_resolve(src, &opts);
    assert_eq!(
        warns,
        vec!["2,47: Warning: timeLimitMultiplier annotation overrides timeLimit annotation"]
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("type of 'null' is a reference type, but it is used as ()")),
        "{errs:?}"
    );
    assert!(
        errs.iter()
            .any(|e| e.contains("type of 'null' is a reference type, but it is used as Tr")),
        "{errs:?}"
    );
    assert!(
        errs.iter().any(|e| e.contains(
            "not resolving module '_module' because there were errors in resolving its nested module 'MM'"
        )),
        "{errs:?}"
    );
}

#[test]
fn assert_labels_do_not_leak_out_of_blocks() {
    let opts = DafnyOptions::default();
    let src = "\
lemma L(a: bool) {
  if a {
    assert 3: a;
  } else {
    assert 6: !a;
    assert !a by { reveal 6,3; }
  }
}
";
    let (errs, _, _) = run_resolve(src, &opts);
    assert_eq!(
        errs,
        vec!["6,19: Error: can't use parenthesis when hiding or revealing"]
    );
}

#[test]
fn empty_seq_inferred_through_tuple_destructuring() {
    let opts = DafnyOptions::default();
    let src = "\
method M(x: int) {
  var pos_i := [];
  assert forall k :: 0 <= k < |pos_i| ==> var (a, b) := pos_i[k]; a == x && b == 0;
  assert (x, 0) in pos_i;
  pos_i := pos_i + [(x, 0)];
}
";
    let (errs, _, _) = run_resolve(src, &opts);
    assert!(errs.is_empty(), "{errs:?}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn explicit_lemma_induction_warns_without_trigger() {
    let opts = DafnyOptions::default();
    let src = "\
function IsEven(a: int): bool requires a >= 0 {
  if a == 0 then true else if a == 1 then false else IsEven(a - 2)
}
lemma {:induction x} EvenPlus(x: int, y: int)
  requires x >= 0 && y >= 0 && IsEven(x) && IsEven(y)
  ensures IsEven(x + y)
{
  if x >= 2 { EvenPlus(x - 2, y); }
}
lemma {:induction x} EvenSelf(x: int, y: int)
  requires x >= 0 && y >= 0 && IsEven(x) && IsEven(y)
  ensures IsEven(x)
{}
";
    let (errs, warns, _) = run_resolve(src, &opts);
    assert!(errs.is_empty(), "{errs:?}");
    assert_eq!(
        warns,
        vec![
            "4,21: Warning: Could not find a trigger for the induction hypothesis. Without a trigger, this may cause brittle verification. Change or remove the {:induction} attribute to generate a different induction hypothesis, or add {:nowarn} to silence this warning. For more information, see the section on quantifier instantiation rules in the reference manual."
        ]
    );
}

#[test]
fn set_local_widens_to_nullable_on_union() {
    let opts = DafnyOptions::default();
    let src = "\
class Node {
  var next: Node?
  constructor () { next := null; }
  method D() { var s := {this}; s := s + {next}; if null in s { print 1; } }
}
";
    let (errs, warns, program) = run_resolve(src, &opts);
    assert!(errs.is_empty(), "{errs:?}");
    assert!(warns.is_empty(), "{warns:?}");
    let program = program.expect("resolved program");
    let method = program
        .methods
        .iter()
        .find(|m| m.name == "D")
        .expect("method D");
    let body = method.body.as_ref().expect("body");
    let Some(TypedStmtKind::VarDecl {
        vars,
        init: Some(TypedVarInit::Assign(_)),
    }) = body.first().map(|s| &s.kind)
    else {
        panic!("expected VarDecl for s, got {:?}", body.first());
    };
    assert_eq!(vars[0].name, "s");
    assert!(
        matches!(
            &vars[0].ty,
            Ty::Set(elem) if matches!(elem.as_ref(), Ty::Class { nullable: true, .. })
        ),
        "expected set<Node?>, got {}",
        vars[0].ty
    );
}

#[test]
fn set_difference_preserves_non_null_lhs_type() {
    let opts = DafnyOptions::default();
    let src = "\
class Node { }
method M(s: set<Node>, t: Node?) {
  var rem := s - {t};
  var add := s + {t};
}
";
    let (errs, warns, program) = run_resolve(src, &opts);
    assert!(errs.is_empty(), "{errs:?}");
    assert!(warns.is_empty(), "{warns:?}");
    let program = program.expect("resolved program");
    let method = program
        .methods
        .iter()
        .find(|m| m.name == "M")
        .expect("method M");
    let body = method.body.as_ref().expect("body");
    let Some(TypedStmtKind::VarDecl { vars: rem_vars, .. }) = body.first().map(|s| &s.kind) else {
        panic!("expected VarDecl for rem, got {:?}", body.first());
    };
    let Some(TypedStmtKind::VarDecl { vars: add_vars, .. }) = body.get(1).map(|s| &s.kind) else {
        panic!("expected VarDecl for add, got {:?}", body.get(1));
    };
    assert!(
        matches!(
            &rem_vars[0].ty,
            Ty::Set(elem) if matches!(elem.as_ref(), Ty::Class { nullable: false, .. })
        ),
        "expected set<Node>, got {}",
        rem_vars[0].ty
    );
    assert!(
        matches!(
            &add_vars[0].ty,
            Ty::Set(elem) if matches!(elem.as_ref(), Ty::Class { nullable: true, .. })
        ),
        "expected set<Node?>, got {}",
        add_vars[0].ty
    );
}
