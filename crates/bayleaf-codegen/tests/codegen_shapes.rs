use bayleaf_codegen::common::{
    CodegenCtx, GO_RESERVED, NamingConfig, exec_call_args, exec_ctor_args, exec_method_outs,
    exec_pattern_ctor_args, exec_return_values, exec_var_decl_inits, merge_or_bindings,
    unique_name,
};
use bayleaf_codegen::dast::{
    CompiledProgram, escape_go_rune_lit, method_is_compiled, sanitize_ident,
};
use bayleaf_codegen::outline::Outline;
use bayleaf_codegen::{CodegenOptions, Target, compile_program};
use bayleaf_core::{DafnyOptions, FileId, GeneralTraits, SourceMap, Span};
use bayleaf_resolve::hir::{
    DatatypeCtorHir, DatatypeFieldHir, MethodHir, ResolvedProgram, TypedAssignLhs, TypedAssignRhs,
    TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, VarDeclHir,
};
use bayleaf_resolve::resolve_units;
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{MethodKind, load_program_with_includes};

fn resolve_src(src: &str) -> ResolvedProgram {
    let opts = DafnyOptions::default();
    let mut sm = SourceMap::new();
    let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
    assert_eq!(
        loaded.diagnostics,
        Vec::new(),
        "parse errors in test source:\n{src}"
    );
    resolve_units(&loaded.units, &opts).expect("test source must resolve")
}

fn options(target: Target, stem: &str) -> CodegenOptions {
    CodegenOptions {
        target,
        stem: stem.to_owned(),
        test_mode: false,
        test_filters: Vec::new(),
        optimize_erasable_datatype_wrappers: true,
        unicode_char: true,
        enforce_determinism: true,
        emit_uncompilable_code: false,
        general_traits: GeneralTraits::Legacy,
        outline: Outline::default(),
    }
}

fn compile_src(src: &str, target: Target) -> Result<String, String> {
    let prog = resolve_src(src);
    let generated = compile_program(&prog, &options(target, "test_mod"))?;
    Ok(generated
        .files
        .into_iter()
        .next()
        .map_or_else(String::new, |(_, c)| c))
}

fn all_targets() -> [Target; 6] {
    [
        Target::Rs,
        Target::Js,
        Target::Py,
        Target::Go,
        Target::Cs,
        Target::Java,
    ]
}

#[test]
fn euclidean_div_mod_helpers_handle_negative_divisors() {
    let src = "method Main() { print -7 / -3, -7 % -3, 7 / -3, 7 % -3; }";
    let rs = compile_src(src, Target::Rs).expect("rs");
    assert!(rs.contains("a.checked_div_euclid(b)"), "{rs}");
    assert!(rs.contains("a.checked_rem_euclid(b)"), "{rs}");

    let js = compile_src(src, Target::Js).expect("js");
    assert!(
        js.contains("if (r < 0n) return b < 0n ? q + 1n : q - 1n;"),
        "{js}"
    );
    assert!(
        js.contains("if (r < 0n) return r + (b < 0n ? -b : b);"),
        "{js}"
    );

    let go = compile_src(src, Target::Go).expect("go");
    assert!(
        go.contains("if r.Sign() < 0 {\n\t\tif ib.Sign() < 0 {\n\t\t\treturn q.Add(q, big.NewInt(1))\n\t\t}\n\t\treturn q.Sub(q, big.NewInt(1))"),
        "{go}"
    );
    assert!(
        go.contains("if ib.Sign() < 0 {\n\t\t\treturn r.Sub(r, ib)\n\t\t}"),
        "{go}"
    );
}

fn make_one_tuple_program() -> ResolvedProgram {
    let span = Span::dummy();
    let mut prog = ResolvedProgram::default();
    let tup_ty = Ty::Tuple(vec![Ty::Int]);
    let local_var = vdecl(1, "t", tup_ty.clone(), span);
    let tup_expr = TypedExpr {
        kind: TypedExprKind::Tuple(vec![TypedExpr {
            kind: TypedExprKind::IntLit("42".to_owned()),
            ty: Ty::Int,
            span,
        }]),
        ty: tup_ty,
        span,
    };
    let idx_expr = TypedExpr {
        kind: TypedExprKind::TupleIndex {
            receiver: Box::new(TypedExpr {
                kind: TypedExprKind::Local(LocalId(1), "t".to_owned()),
                ty: Ty::Tuple(vec![Ty::Int]),
                span,
            }),
            index: 0,
        },
        ty: Ty::Int,
        span,
    };
    prog.methods.push(MethodHir {
        body_start: None,
        id: DefId(1),
        module_path: Vec::new(),
        name: "Main".to_owned(),
        full_name: "Main".to_owned(),
        boogie_name: "Main".to_owned(),
        enclosing_datatype: None,
        is_static: true,
        kind: MethodKind::Method,
        is_ghost: false,
        is_test: false,
        is_opaque: false,
        is_axiom: false,
        is_concurrent: false,
        verify_disabled: false,
        is_recursive: false,
        scc_id: None,
        induction_disabled: false,
        induction_vars: Vec::new(),
        resource_limit: None,
        isolate_assertions: false,
        time_limit: None,
        auto_reveal_depth: None,
        type_params: Vec::new(),
        k_param: None,
        k_is_nat: false,
        this_param: None,
        params: Vec::new(),
        returns: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        has_explicit_reads: false,
        reads_star: false,
        reads_star_star: false,
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: Some(vec![
            TypedStmt {
                kind: TypedStmtKind::VarDecl {
                    vars: vec![local_var],
                    init: Some(bayleaf_resolve::hir::TypedVarInit::Assign(vec![
                        TypedAssignRhs::Expr(tup_expr),
                    ])),
                },
                span,
            },
            TypedStmt {
                kind: TypedStmtKind::Print(vec![idx_expr]),
                span,
            },
        ]),
        file_id: FileId(0),
        is_included: false,
        span,
    });
    prog
}

#[test]
fn one_tuples_emit_valid_rust_and_target_shapes() {
    let prog = make_one_tuple_program();

    for target in all_targets() {
        let code = compile_program(&prog, &options(target, "one_tuple"))
            .expect("compile 1-tuple")
            .files[0]
            .1
            .clone();
        match target {
            Target::Rs => {
                assert!(
                    code.contains("(DafnyInt,)"),
                    "missing 1-tuple ty in:\n{code}"
                );
                assert!(
                    code.contains("(DafnyInt::S(42),)"),
                    "missing 1-tuple expr in:\n{code}"
                );
                assert!(
                    code.contains("impl<A: DafnyPrint> DafnyPrint for (A,)"),
                    "{code}"
                );
            }
            Target::Py => assert!(code.contains("_dafny_tuple(42)"), "{code}"),
            Target::Js => assert!(code.contains("_dafny.tuple(42n)"), "{code}"),
            Target::Go => assert!(code.contains("DafnyNewTuple(big.NewInt(42))"), "{code}"),
            Target::Java | Target::Cs => assert!(code.contains("new DafnyTuple("), "{code}"),
        }
    }
}

fn unary_int_ctor(name: &str, field_id: u32, span: Span) -> DatatypeCtorHir {
    DatatypeCtorHir {
        is_ghost: false,
        name: name.to_owned(),
        params: vec![DatatypeFieldHir {
            id: LocalId(field_id),
            name: "v".to_owned(),
            ty: Ty::Int,
            is_ghost: false,
            is_declared_ghost: false,
            default: None,
            span,
        }],
        span,
    }
}

fn make_or_pattern_dt(dt_id: DefId, span: Span) -> bayleaf_resolve::hir::DatatypeHir {
    bayleaf_resolve::hir::DatatypeHir {
        id: dt_id,
        module_path: Vec::new(),
        name: "Expr".to_owned(),
        boogie_name: "Expr".to_owned(),
        is_codatatype: false,
        type_params: Vec::new(),
        extends: Vec::new(),
        ctors: vec![
            unary_int_ctor("Lit", 1, span),
            unary_int_ctor("Neg", 2, span),
        ],
        consts: Vec::new(),
        methods: Vec::new(),
        functions: Vec::new(),
        span,
    }
}

fn vdecl(id: u32, name: &str, ty: Ty, span: Span) -> VarDeclHir {
    VarDeclHir {
        id: LocalId(id),
        name: name.to_owned(),
        ty,
        is_ghost: false,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span,
    }
}

fn make_or_pattern_hir_program() -> ResolvedProgram {
    let span = Span::dummy();
    let mut prog = ResolvedProgram::default();
    let dt_id = DefId(1);
    let dt_ty = Ty::Datatype {
        id: dt_id,
        name: "Expr".to_owned(),
        args: Vec::new(),
    };
    prog.datatypes.push(make_or_pattern_dt(dt_id, span));
    let param_e = vdecl(3, "e", dt_ty.clone(), span);
    let bind_x = vdecl(4, "x", Ty::Int, span);
    let pat = TypedPattern::Or {
        left: Box::new(TypedPattern::Ctor {
            datatype: dt_id,
            ctor_idx: 0,
            type_args: Vec::new(),
            args: vec![TypedPattern::Var(bind_x.clone())],
            ty: dt_ty.clone(),
            span,
        }),
        right: Box::new(TypedPattern::Ctor {
            datatype: dt_id,
            ctor_idx: 1,
            type_args: Vec::new(),
            args: vec![TypedPattern::Var(bind_x)],
            ty: dt_ty.clone(),
            span,
        }),
        ty: dt_ty.clone(),
        span,
    };
    prog.functions.push(bayleaf_resolve::hir::FunctionHir {
        id: DefId(2),
        module_path: Vec::new(),
        name: "Eval".to_owned(),
        full_name: "Eval".to_owned(),
        boogie_name: "Eval".to_owned(),
        enclosing_datatype: None,
        is_static: true,
        kind: bayleaf_syntax::FunctionKind::Function,
        is_ghost: false,
        is_opaque: false,
        is_abstemious: false,
        is_axiom: false,
        is_concurrent: false,
        verify_disabled: false,
        is_recursive: false,
        scc_id: None,
        fuel: None,
        resource_limit: None,
        isolate_assertions: false,
        time_limit: None,
        auto_reveal_depth: None,
        type_params: Vec::new(),
        k_param: None,
        this_param: None,
        params: vec![param_e],
        return_ty: Ty::Int,
        return_var: None,
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        reads_star: false,
        reads_star_star: false,
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: Some(TypedExpr {
            kind: TypedExprKind::Match {
                scrutinee: Box::new(TypedExpr {
                    kind: TypedExprKind::Local(LocalId(3), "e".to_owned()),
                    ty: dt_ty,
                    span,
                }),
                cases: vec![bayleaf_resolve::hir::TypedMatchCaseExpr {
                    pattern: pat,
                    body: TypedExpr {
                        kind: TypedExprKind::Local(LocalId(4), "x".to_owned()),
                        ty: Ty::Int,
                        span,
                    },
                    span,
                }],
            },
            ty: Ty::Int,
            span,
        }),
        by_method: None,
        by_method_scc_id: None,
        by_span: None,
        file_id: FileId(0),
        is_included: false,
        span,
    });
    prog
}

#[test]
fn or_pattern_bindings_unify_across_all_targets() {
    let prog = make_or_pattern_hir_program();
    let rs = compile_program(&prog, &options(Target::Rs, "or_pat"))
        .expect("rs")
        .files[0]
        .1
        .clone();
    assert!(
        rs.contains("Expr::Lit { v:") && rs.contains(" | Expr::Neg { v:"),
        "missing unified Or pattern in Rust:\n{rs}"
    );
    let src = r"
datatype Expr = Lit(v: int) | Neg(v: int)
method Main() {
  var e := Neg(41);
  var r := 0;
  match e {
    case Lit(_) | Neg(_) => r := 1;
  }
  print r;
}
";
    let js = compile_src(src, Target::Js).expect("js");
    assert!(
        js.contains("_tag === \"Lit\"") && js.contains("_tag === \"Neg\""),
        "{js}"
    );
    let py = compile_src(src, Target::Py).expect("py");
    assert!(py.contains("isinstance(") && py.contains(" or "), "{py}");
    for target in [Target::Go, Target::Java, Target::Cs] {
        let code = compile_src(src, target).expect("compile or-pattern");
        assert!(code.contains("Lit") && code.contains("Neg"), "{code}");
    }
}

#[test]
fn for_continue_avoids_infinite_loop_and_unbounded_for_errors() {
    let src = r"
method Main() {
  var sum := 0;
  for i := 0 to 10 {
    if i % 2 == 0 {
      continue;
    }
    sum := sum + i;
  }
  for j := 5 downto 0 {
    if j == 2 {
      continue;
    }
    sum := sum + j;
  }
  print sum;
}
";
    let rs = compile_src(src, Target::Rs).expect("rs");
    assert!(
        rs.contains("'_step_"),
        "Rust for+continue must use labeled step block:\n{rs}"
    );
    assert!(
        rs.contains("break '_step_"),
        "Rust continue inside for-to must break step block:\n{rs}"
    );

    let py = compile_src(src, Target::Py).expect("py");
    assert!(
        py.contains("in range("),
        "Python for must use range():\n{py}"
    );

    for target in [Target::Js, Target::Go, Target::Java, Target::Cs] {
        let code = compile_src(src, target).expect("compile for+continue");
        assert!(code.contains("continue"), "{code}");
    }

    let unbounded = r"
method Main() decreases * {
  var i := 0;
  for k := 0 to * {
    i := i + 1;
    if i == 3 { break; }
  }
}
";
    for target in all_targets() {
        let code = compile_src(unbounded, target).expect("unbounded for should compile");
        let needle = match target {
            Target::Rs => "loop {",
            Target::Js => "for (; ;",
            Target::Py => "while True:",
            // Java rejects a statement after a loop without a condition.
            Target::Java => "; DafnyBool(true); ",
            Target::Cs | Target::Go => "; ; ",
        };
        assert!(
            code.contains(needle),
            "{target:?} missing {needle}:\n{code}"
        );
    }
}

#[test]
fn ghost_zipping_across_ctor_vardecl_methodcall_return_and_new() {
    let src = r"
datatype Tagged = Tag(ghost g: int, val: int)

class Box {
  var x: int
  constructor Init(ghost g: int, v: int) {
    x := v;
  }
}

method PairWithGhost(a: int) returns (ghost g: int, r: int) {
  return a + 10, a * 2;
}

method Main() {
  var t := Tag(999, 7);
  ghost var g_local: int := 100;
  var real_v: int := 200;
  var b := new Box.Init(123, 55);
  var out_g: int, out_r: int;
  out_g, out_r := PairWithGhost(5);
  match t {
    case Tag(pg, pv) => print pv + real_v + b.x + out_r;
  }
}
";
    for target in all_targets() {
        let code = compile_src(src, target).expect("compile ghost zipping");
        assert!(
            !code.contains("999"),
            "ghost ctor arg leaked in {target:?}:\n{code}"
        );
        assert!(
            !code.contains("123"),
            "ghost new-object arg leaked in {target:?}:\n{code}"
        );
        assert!(
            code.contains("200"),
            "non-ghost vardecl rhs missing in {target:?}:\n{code}"
        );
        assert!(
            code.contains("55"),
            "non-ghost ctor arg missing in {target:?}:\n{code}"
        );
    }
}

#[test]
fn chained_relations_bind_intermediates_once() {
    let src = r"
function Bump(x: int): int { x + 1 }

method Main() {
  var ok := 0 <= Bump(3) < 10;
  print ok;
}
";
    for target in all_targets() {
        let code = compile_src(src, target).expect("compile chained rel");
        assert!(
            code.contains("_cr_"),
            "missing chained-rel intermediate binding in {target:?}:\n{code}"
        );
        // `Bump(` appears once in its declaration and once inside `_cr_0 = Bump(...)` in Main.
        assert_eq!(
            code.matches("Bump(").count(),
            2,
            "intermediate evaluated more than once in {target:?}:\n{code}"
        );
    }
}

#[test]
fn boxed_recursive_datatypes_and_datatype_update_in_rust() {
    let src = r"
datatype IntList = Nil | Cons(head: int, tail: IntList)
datatype Pair = Pair(a: int, b: int) | Single(a: int)

method Main() {
  var xs := Cons(1, Cons(2, Nil));
  var p := Pair(10, 20);
  var p2 := p.(a := 30, b := 40);
  var sum := match xs {
    case Nil => 0
    case Cons(h, Nil) => h
    case Cons(h, Cons(h2, _)) => h + h2
  };
  print sum, p2.a, p2.b;
}
";
    let rs = compile_src(src, Target::Rs).expect("rs");
    assert!(
        rs.contains("Rc<IntList>"),
        "recursive field must be boxed:\n{rs}"
    );
    assert!(rs.contains("Rc::new("), "recursive ctor must box:\n{rs}");
    assert!(
        rs.contains("impl Default for IntList"),
        "datatype must impl Default:\n{rs}"
    );
    assert!(
        !rs.contains("IntList::Single") && !rs.contains("Pair::Single { a } => Pair::Single"),
        "DatatypeUpdate must only match constructors possessing all updated fields:\n{rs}"
    );
}

#[test]
fn go_java_cs_target_bugs_fixed() {
    // Go: no unused math/os imports, rune '"' unescaped, slice equality via dafnyEq, Havoc default
    let go_src = r#"
method Main() {
  var ch := '"';
  var s1 := [1, 2];
  var s2 := [1, 2];
  var x: int := *;
  print ch, s1 == s2, x;
}
"#;
    let go = compile_src(go_src, Target::Go).expect("go");
    assert!(
        !go.contains("\t\"math\"\n"),
        "unused math import in Go:\n{go}"
    );
    assert!(
        go.contains("\t\"os\"\n"),
        "expected os import used by DafnyExit in Go:\n{go}"
    );
    assert!(
        go.contains("DafnyChar{Code: 0x22}"),
        "rune double-quote must use codepoint literal:\n{go}"
    );
    assert!(
        go.contains("DafnyEq("),
        "missing slice structural eq in Go:\n{go}"
    );

    // Java: String SeqDisplay, Havoc typed temp, NewArray unique temps
    let java_src = r"
method Main() {
  var s: string := ['h', 'i'];
  var x: int := *;
  var b := new int[1](j => j);
  var a := new int[2](i => i);
  print s, x, a[1];
}
";
    let java = compile_src(java_src, Target::Java).expect("java");
    assert!(
        java.contains("DafnyStr.fromUnits(new int[]{"),
        "Java string SeqDisplay:\n{java}"
    );
    assert!(
        !java.contains("var _rhs_"),
        "Java Havoc assign must use explicit type:\n{java}"
    );
    assert!(
        java.contains("_n_0") && java.contains("_n_5"),
        "Java NewArray temps must be unique:\n{java}"
    );

    // C#: static method call qualification, structural List equality
    let cs_src = r"
class Util {
  static method Ping() returns (r: int) { return 7; }
}
method Main() {
  var x := Util.Ping();
  var s1 := [1, 2];
  var s2 := [1, 2];
  print x, s1 == s2;
}
";
    let cs = compile_src(cs_src, Target::Cs).expect("cs");
    assert!(
        cs.contains("Util.Ping()"),
        "C# static call must qualify owner:\n{cs}"
    );
    assert!(
        cs.contains("DafnyEq("),
        "C# seq equality must use DafnyEq:\n{cs}"
    );
}

#[test]
fn rust_js_py_target_bugs_fixed() {
    // Rust: This, DafnyReal norm, empty SetDisplay turbofish, MultiSet ops
    let rs_src = r"
class Node {
  var v: int
  method Me() returns (r: Node) { return this; }
}
method Main() {
  var emptySet: set<int> := {};
  var ms1 := multiset{1, 2, 2};
  var ms2 := multiset{2};
  var r := 0.0 == -0.0;
  print |emptySet|, ms1 !! ms2, ms1 <= ms2, ms1[2], r;
}
";
    let rs = compile_src(rs_src, Target::Rs).expect("rs");
    assert!(
        rs.contains("_dafny_this.clone()"),
        "Rust This in class:\n{rs}"
    );
    assert!(
        rs.contains("BTreeSet::<DafnyInt>::new()"),
        "Rust empty SetDisplay turbofish:\n{rs}"
    );
    assert!(rs.contains("is_disjoint"), "Rust multiset disjoint:\n{rs}");
    assert!(rs.contains("is_submultiset"), "Rust multiset <=:\n{rs}");
    assert!(rs.contains("num.gcd(&den)"), "Rust DafnyReal norm:\n{rs}");

    // JS / Python: array ref eq vs seq value eq, seq prefix, empty-block pass, JS multiset/map ops
    let js_py_src = r"
method Main() {
  var a := new int[2](_ => 1);
  var b := new int[2](_ => 1);
  var s1 := [1, 2];
  var s2 := [1, 2, 3];
  if s1 < s2 {
    assert true;
  }
  var ms := multiset{1, 1} + multiset{2} - multiset{1};
  var mp := map[1 := 10] + map[2 := 20];
  print a == b, s1 < s2, s1 == s2[..2], |ms|, mp[2];
}
";
    let js = compile_src(js_py_src, Target::Js).expect("js");
    assert!(
        js.contains("_isDafnyArray"),
        "JS array ref equality marker:\n{js}"
    );
    assert!(js.contains("_dafny.seqPrefix("), "JS seq prefix:\n{js}");
    assert!(
        js.contains("_dafny.msUnion(") && js.contains("_dafny.mapUnion("),
        "JS multiset/map ops:\n{js}"
    );

    let py = compile_src(js_py_src, Target::Py).expect("py");
    assert!(
        py.contains("class _DafnyArray(list):"),
        "Py array ref eq class:\n{py}"
    );
    assert!(py.contains("_dafny_seq_prefix("), "Py seq prefix:\n{py}");
    assert!(
        py.contains("    pass\n"),
        "Py ghost-only if branch must emit pass:\n{py}"
    );
}

#[test]
fn unsupported_constructs_return_explicit_errors() {
    let quantifier_src =
        "method Main() { var b := forall x: int | 0 <= x < 3 :: x >= 0; print b; }";
    let set_comp_src = "method Main() { var s := set x: int | 0 <= x < 3; print |s|; }";
    let assign_st_src = "method Main() { var x: int :| x > 0; print x; }";
    for src in [quantifier_src, set_comp_src, assign_st_src] {
        for target in all_targets() {
            let result = compile_src(src, target);
            if src == assign_st_src && target == Target::Rs {
                // Dafny's Rust backend has no search without an upper bound.
                let error = result.expect_err("a refusal");
                assert!(error.contains("<i>EmitNull</i>"), "{error}");
            } else {
                assert!(result.is_ok(), "expected Ok for {target:?} on:\n{src}");
            }
        }
    }
}

#[test]
fn common_naming_and_method_compiled_edge_cases() {
    let mut used = std::collections::HashSet::new();
    assert_eq!(unique_name(&mut used, "Foo", DefId(1), GO_RESERVED), "Foo");
    assert_eq!(
        unique_name(&mut used, "Foo", DefId(2), GO_RESERVED),
        "Foo_2"
    );
    assert_eq!(sanitize_ident("123abc", GO_RESERVED), "d123abc");
    assert_eq!(escape_go_rune_lit("\""), "\"");

    let span = Span::dummy();
    let bodyless_with_req = MethodHir {
        body_start: None,
        id: DefId(10),
        module_path: Vec::new(),
        name: "NoBody".to_owned(),
        full_name: "NoBody".to_owned(),
        boogie_name: "NoBody".to_owned(),
        enclosing_datatype: None,
        is_static: true,
        kind: MethodKind::Method,
        is_ghost: false,
        is_test: true,
        is_opaque: false,
        is_axiom: false,
        is_concurrent: false,
        verify_disabled: false,
        is_recursive: false,
        scc_id: None,
        induction_disabled: false,
        induction_vars: Vec::new(),
        resource_limit: None,
        isolate_assertions: false,
        time_limit: None,
        auto_reveal_depth: None,
        type_params: Vec::new(),
        k_param: None,
        k_is_nat: false,
        this_param: None,
        params: Vec::new(),
        returns: Vec::new(),
        requires: vec![bayleaf_resolve::hir::SpecClauseHir {
            error_message: None,
            kind: bayleaf_resolve::hir::SpecKind::Requires,
            is_free: false,
            label: None,
            expr: TypedExpr {
                kind: TypedExprKind::BoolLit(true),
                ty: Ty::Bool,
                span,
            },
            span,
        }],
        ensures: Vec::new(),
        reads: Vec::new(),
        has_explicit_reads: false,
        reads_star: false,
        reads_star_star: false,
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        file_id: FileId(0),
        is_included: false,
        span,
    };
    assert!(!method_is_compiled(&bodyless_with_req));
}

#[test]
fn common_ghost_zip_and_or_merge_edge_cases() {
    let span = Span::dummy();

    // Ghost-zipping unit checks
    let ctor = DatatypeCtorHir {
        is_ghost: false,
        name: "C".to_owned(),
        params: vec![
            DatatypeFieldHir {
                id: LocalId(1),
                name: "g".to_owned(),
                ty: Ty::Int,
                is_ghost: true,
                is_declared_ghost: true,
                default: None,
                span,
            },
            DatatypeFieldHir {
                id: LocalId(2),
                name: "x".to_owned(),
                ty: Ty::Int,
                is_ghost: false,
                is_declared_ghost: false,
                default: None,
                span,
            },
        ],
        span,
    };
    let e1 = TypedExpr {
        kind: TypedExprKind::IntLit("1".to_owned()),
        ty: Ty::Int,
        span,
    };
    let e2 = TypedExpr {
        kind: TypedExprKind::IntLit("2".to_owned()),
        ty: Ty::Int,
        span,
    };
    let ctor_args = [e1.clone(), e2.clone()];
    let zipped = exec_ctor_args(&ctor, &ctor_args);
    assert_eq!(zipped.len(), 1);
    assert_eq!(zipped[0].0.name, "x");
    assert_eq!(zipped[0].1, &e2);

    let pat_args = [
        TypedPattern::Wildcard(Ty::Int, span),
        TypedPattern::Wildcard(Ty::Int, span),
    ];
    let p_zipped = exec_pattern_ctor_args(&ctor, &pat_args);
    assert_eq!(p_zipped.len(), 1);
    assert_eq!(p_zipped[0].0.name, "x");

    let vars = vec![
        VarDeclHir {
            is_ghost: true,
            ..vdecl(10, "g", Ty::Int, span)
        },
        vdecl(11, "v", Ty::Int, span),
    ];
    let rhs_inits = [
        TypedAssignRhs::Expr(e1.clone()),
        TypedAssignRhs::Expr(e2.clone()),
    ];
    let inits = exec_var_decl_inits(&vars, &rhs_inits).expect("zipped");
    assert_eq!(inits.len(), 1);
    assert_eq!(inits[0].0.name, "v");

    assert_eq!(
        exec_call_args(Some(&vars), &[e1.clone(), e2.clone()]).len(),
        1
    );
    let outs = vec![
        TypedAssignLhs::Local(LocalId(10), "g".to_owned(), Ty::Int, span),
        TypedAssignLhs::Local(LocalId(11), "v".to_owned(), Ty::Int, span),
    ];
    assert_eq!(exec_method_outs(Some(&vars), &outs).len(), 1);
    assert_eq!(exec_return_values(&vars, &[e1, e2]).len(), 1);
}

#[test]
fn common_or_merge_and_ctx_edge_cases() {
    let merged = merge_or_bindings(
        "c",
        &[("x_2".to_owned(), "a".to_owned())],
        &[("x_2".to_owned(), "b".to_owned())],
        |c, l, r| format!("({c} ? {l} : {r})"),
    );
    assert_eq!(merged, vec![("x_2".to_owned(), "(c ? a : b)".to_owned())]);

    let empty_prog = ResolvedProgram::default();
    let cp = CompiledProgram::build(&empty_prog, &[]);
    let ctx = CodegenCtx::new(
        &cp,
        NamingConfig {
            reserved: GO_RESERVED,
            main_name: "Main",
            indent_unit: "\t",
            fn_prefix: "f_",
            method_prefix: "m_",
            const_prefix: "c_",
            top_level_static_members: false,
            top_level_datatype_members: false,
        },
    );
    assert!(ctx.reachable.is_empty());
}

#[test]
fn collection_runtimes_do_not_dedup_unique_results_again() {
    let src = r#"
method Main() {
  var m: map<int, int> := map[];
  m := m[1 := 2];
  var s: set<int> := m.Keys + {3};
  var t := m.Items;
  var b: multiset<int> := multiset{1} + multiset{1};
  print m, s, t, b, "\n";
}
"#;
    let js = compile_src(src, Target::Js).expect("js");
    for members in ["map(([k]) => k))", "map(([k, v]) => _dafny.tuple(k, v)))"] {
        let line = js.lines().rfind(|line| line.contains(members));
        assert!(
            line.is_some_and(|line| line.contains("_dafny.setOfUnique(")),
            "js {members}: {line:?}"
        );
    }
    // Each entry is one update or union that must not rebuild from scratch.
    for (target, rebuilds) in [
        (Target::Js, "_dafny.map(m._dafnyMap.concat"),
        (Target::Py, "_DafnyMap(self._entries"),
        (Target::Py, "_DafnySet(self._elems"),
        (Target::Go, "return NewDafnyMap(es)"),
        (Target::Go, "other.Pairs...)\n\treturn NewDafnyMultiSet(ps)"),
        (Target::Java, "return new DafnyMap(es);"),
        (Target::Java, "return new DafnySet(res);"),
        (Target::Cs, "return new DafnyMap(es);"),
        (Target::Cs, "return new DafnySet(res);"),
    ] {
        let code = compile_src(src, target).expect("compile");
        assert!(!code.contains(rebuilds), "{target:?} still has {rebuilds}");
    }
}

/// A `for` loop with only ghost statements is ghost. Its bounds can be ghost variables, which do not
/// exist in the compiled program.
#[test]
fn a_ghost_for_loop_is_not_compiled() {
    let src = r"
method Main() {
  ghost var ghostEnd := 3;
  ghost var last := 0;
  for i := 0 to ghostEnd { last := i; }
  for i := 0 to ghostEnd { }
  print 1;
}
";
    for target in [
        Target::Rs,
        Target::Py,
        Target::Js,
        Target::Go,
        Target::Java,
        Target::Cs,
    ] {
        let code = compile_src(src, target).expect("compile ghost for");
        assert!(!code.contains("ghostEnd"), "{code}");
    }
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn test_filters_match_the_name_with_modules_and_type() {
    let program = resolve_src(
        "module M {
           class C { static method {:test} Z() { print 1; } }
           method {:test} Y() { print 2; }
         }",
    );
    for (filter, runs_z, runs_y) in [
        ("^M.C.Z$", true, false),
        ("C.Z", true, false),
        ("^M.Y$", false, true),
        ("M.*", true, true),
        ("^M.Z$", false, false),
    ] {
        let mut options = options(Target::Js, "tests");
        options.test_mode = true;
        options.test_filters = vec![filter.to_owned()];
        let generated = compile_program(&program, &options).expect("the tests must compile");
        let text: String = generated.files.into_iter().map(|(_, text)| text).collect();
        assert_eq!(text.contains("M.C.Z: "), runs_z, "{filter}");
        assert_eq!(text.contains("M.Y: "), runs_y, "{filter}");
    }
}
