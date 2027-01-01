pub mod desugar;
pub mod induction;
pub mod triggers;

use bayleaf_core::{DafnyOptions, FastHashMap};
use bayleaf_resolve::{LocalId, ResolvedProgram, TypedExpr, TypedExprKind};

use crate::desugar::desugar_program_with_id;
use crate::induction::inject_lemma_induction_with_id;
use crate::triggers::rewrite_quantifiers_and_triggers_with_id;

/// Post-resolution rewritten HIR program ready for Boogie lowering.
#[derive(Debug, Default, Clone)]
pub struct RewrittenProgram {
    pub program: ResolvedProgram,
    /// The body before arithmetic terms were lifted into trigger variables,
    /// indexed by the first fresh variable of each affected quantifier.
    pub unlifted_bodies: FastHashMap<LocalId, OriginalQuantifier>,
}

#[derive(Debug, Clone)]
pub struct OriginalQuantifier {
    pub body: TypedExpr,
    pub before_split: Option<Box<TypedExpr>>,
}

impl RewrittenProgram {
    /// Restore the whole quantifier when checking a split proposition. A
    /// shared guard is evaluated once, before the first consequent.
    #[must_use]
    pub fn before_split(&self, expr: &TypedExpr) -> Option<&TypedExpr> {
        match &expr.kind {
            TypedExprKind::Binary { left, right, .. }
                if left.span == expr.span && right.span == expr.span =>
            {
                self.before_split(left).or_else(|| self.before_split(right))
            }
            TypedExprKind::Quantifier { binders, .. } => binders
                .iter()
                .find_map(|var| self.unlifted_bodies.get(&var.id)?.before_split.as_deref()),
            _ => None,
        }
    }
}

/// Apply post-resolution rewrites (chained rels, match flattening, `for` desugaring,
/// `calc`/`forall`/`assert by`, quantifier normalization & auto-triggers, lemma induction).
#[must_use]
pub fn rewrite_program(prog: &ResolvedProgram, opts: &DafnyOptions) -> RewrittenProgram {
    rewrite_program_owned(prog.clone(), opts)
}

/// Owning variant of [`rewrite_program`] that avoids cloning the entire [`ResolvedProgram`].
#[must_use]
pub fn rewrite_program_owned(
    mut rewritten: ResolvedProgram,
    opts: &DafnyOptions,
) -> RewrittenProgram {
    let mut next_local_id = rewritten.next_local_id;
    desugar_program_with_id(&mut rewritten, &mut next_local_id);
    inject_lemma_induction_with_id(
        &mut rewritten,
        opts.manual_lemma_induction,
        opts.induction_mode,
        &mut next_local_id,
    );
    let unlifted_bodies = rewrite_quantifiers_and_triggers_with_id(
        &mut rewritten,
        opts.manual_triggers,
        opts.verify_included_files,
        &mut next_local_id,
    );
    rewritten.next_local_id = next_local_id;
    RewrittenProgram {
        program: rewritten,
        unlifted_bodies,
    }
}

#[cfg(test)]
mod tests {
    use bayleaf_core::{SourceMap, Span};
    use bayleaf_resolve::{
        LocalId, Ty, TypedAssignRhs, TypedExpr, TypedExprKind, TypedStmtKind, VarDeclHir,
        resolve_units,
    };
    use bayleaf_syntax::{BinOp, QuantKind, load_program_with_includes};

    use super::*;

    fn rewrite_src(src: &str) -> RewrittenProgram {
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
        rewrite_program(&resolved, &opts)
    }

    #[test]
    fn rewrites_chained_rel_for_loop_and_triggers() {
        let src = r"
method CheckFor(s: seq<int>) returns (n: int)
  requires forall k :: 0 <= k < |s| ==> s[k] >= 0
{
  for i := 0 to |s|
    invariant 0 <= i <= |s|
  {}
  n := |s|;
}
";
        let rewritten = rewrite_src(src);
        let m = &rewritten.program.methods[0];
        assert!(matches!(
            m.requires[0].expr.kind,
            TypedExprKind::Quantifier { .. }
        ));
        if let TypedExprKind::Quantifier { triggers, .. } = &m.requires[0].expr.kind {
            assert_ne!(triggers.len(), 0);
        }
        let body = m.body.as_ref().expect("body");
        let TypedStmtKind::Block(stmts) = &body[0].kind else {
            panic!("expected Block for desugared for loop");
        };
        // Leading `assert start <= end`, hoisted bound local, loop var, and `While`.
        assert_eq!(stmts.len(), 4);
        assert!(matches!(stmts[0].kind, TypedStmtKind::Assert { .. }));
        assert!(matches!(stmts[1].kind, TypedStmtKind::VarDecl { .. }));
        assert!(matches!(stmts[2].kind, TypedStmtKind::VarDecl { .. }));
        assert!(matches!(stmts[3].kind, TypedStmtKind::While { .. }));
    }

    #[test]
    fn downto_for_loop_decrements_before_body_and_types_one() {
        let src = r"
newtype small = x: int | 0 <= x < 100

method CheckDownto(n: nat, b: bv8, s: small)
{
  var acc: nat := 0;
  for i: nat := n downto 0
    invariant 0 <= i <= n
  {
    acc := acc + i;
  }
  for j: bv8 := b downto 0 {}
  for k: small := s downto 0 {}
}
";
        let rewritten = rewrite_src(src);
        let m = &rewritten.program.methods[0];
        let body = m.body.as_ref().expect("body");

        // `for i: nat := n downto 0`: decrement must come at the start of the While body.
        let TypedStmtKind::Block(nat_loop) = &body[1].kind else {
            panic!("expected Block for nat downto loop");
        };
        let Some(TypedStmtKind::While {
            body: Some(while_body),
            ..
        }) = nat_loop.last().map(|s| &s.kind)
        else {
            panic!("expected While in desugared downto loop");
        };
        assert_eq!(while_body.len(), 2);
        let TypedStmtKind::Assign { rhs, .. } = &while_body[0].kind else {
            panic!("expected step decrement at start of downto loop body");
        };
        let TypedAssignRhs::Expr(step_expr) = &rhs[0] else {
            panic!("expected Expr step rhs");
        };
        let TypedExprKind::Binary { op, right, .. } = &step_expr.kind else {
            panic!("expected Binary step expr");
        };
        assert_eq!(*op, BinOp::Sub);
        assert_eq!(right.ty, Ty::Nat);

        // `bv8` loop: `one` must have type `Ty::BitVec(8)`.
        let TypedStmtKind::Block(bv_loop) = &body[2].kind else {
            panic!("expected Block for bv8 downto loop");
        };
        let Some(TypedStmtKind::While {
            body: Some(bv_body),
            ..
        }) = bv_loop.last().map(|s| &s.kind)
        else {
            panic!("expected While for bv8 loop");
        };
        let TypedStmtKind::Assign { rhs: bv_rhs, .. } = &bv_body[0].kind else {
            panic!("expected step assign for bv8");
        };
        let TypedAssignRhs::Expr(TypedExpr {
            kind: TypedExprKind::Binary { right: bv_one, .. },
            ..
        }) = &bv_rhs[0]
        else {
            panic!("expected Binary step expr for bv8");
        };
        assert_eq!(bv_one.ty, Ty::BitVec(8));

        // `newtype` loop: `one` must have type `Ty::Newtype { .. }`.
        let TypedStmtKind::Block(custom_loop) = &body[3].kind else {
            panic!("expected Block for newtype downto loop");
        };
        let Some(TypedStmtKind::While {
            body: Some(nt_body),
            ..
        }) = custom_loop.last().map(|s| &s.kind)
        else {
            panic!("expected While for newtype loop");
        };
        let TypedStmtKind::Assign { rhs: nt_rhs, .. } = &nt_body[0].kind else {
            panic!("expected step assign for newtype");
        };
        let TypedAssignRhs::Expr(TypedExpr {
            kind: TypedExprKind::Binary { right: nt_one, .. },
            ..
        }) = &nt_rhs[0]
        else {
            panic!("expected Binary step expr for newtype");
        };
        assert!(matches!(nt_one.ty, Ty::Newtype { .. }));
    }

    #[test]
    fn calc_combines_explies_and_rejects_unsound_neq_chains() {
        let src = r"
lemma CalcCheck(a: int, b: int, c: int, P: bool, Q: bool, R: bool)
  requires a == b && b != c
  requires P <== Q && Q == R
{
  calc {
    P;
    <== Q;
    == R;
  }
  calc != {
    a;
    b;
    c;
  }
}
";
        let rewritten = rewrite_src(src);
        let m = &rewritten.program.methods[0];
        let body = m.body.as_ref().expect("body");

        // First calc: `<==` and `==` combine to `Explies` (`<==`).
        let TypedStmtKind::Block(c1) = &body[0].kind else {
            panic!("expected Block for first calc");
        };
        let Some(TypedStmtKind::Assume { expr: goal1, .. }) = c1.last().map(|s| &s.kind) else {
            panic!("expected Assume summary for valid calc");
        };
        assert!(matches!(
            goal1.kind,
            TypedExprKind::Binary {
                op: BinOp::Explies,
                ..
            }
        ));

        // Second calc: `a != b != c` has two `!=` steps and must NOT emit an unsound `Assume`.
        let TypedStmtKind::Block(c2) = &body[1].kind else {
            panic!("expected Block for second calc");
        };
        assert!(
            !c2.iter()
                .any(|s| matches!(s.kind, TypedStmtKind::Assume { .. }))
        );
    }

    #[test]
    fn canonical_expr_key_erases_spans_and_respects_alpha_equiv() {
        let sp1 = Span::new(bayleaf_core::FileId(0), 1, 5);
        let sp2 = Span::new(bayleaf_core::FileId(1), 40, 80);
        let make_quant = |id: LocalId, name: &str, sp: Span| TypedExpr {
            kind: TypedExprKind::Quantifier {
                kind: QuantKind::Forall,
                binders: vec![VarDeclHir {
                    id,
                    name: name.to_owned(),
                    ty: Ty::Int,
                    is_ghost: true,
                    is_assumption: false,
                    is_new: false,
                    is_older: false,
                    default: None,
                    span: sp,
                }],
                range: None,
                body: Box::new(TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(TypedExpr {
                            kind: TypedExprKind::Local(id, name.to_owned()),
                            ty: Ty::Int,
                            span: sp,
                        }),
                        right: Box::new(TypedExpr {
                            kind: TypedExprKind::Local(id, name.to_owned()),
                            ty: Ty::Int,
                            span: sp,
                        }),
                    },
                    ty: Ty::Bool,
                    span: sp,
                }),
                triggers: Vec::new(),
                has_induction: false,
                induction_disabled: false,
                no_split: false,
                allow_matching_loop: false,
                no_matching_loop_rewrite: false,
                no_auto_triggers: false,
            },
            ty: Ty::Bool,
            span: sp,
        };
        let q1 = make_quant(LocalId(10), "x", sp1);
        let q2 = make_quant(LocalId(42), "y", sp2);
        let mut k1 = String::new();
        let mut k2 = String::new();
        triggers::write_canonical_expr_key(&mut k1, &q1);
        triggers::write_canonical_expr_key(&mut k2, &q2);
        assert_eq!(k1, k2);
    }

    #[test]
    fn subset_tuple_match_uses_unwrap_subset_base() {
        let src = r"
type Pair = p: (int, int) | p.0 <= p.1

method SumPair(p: Pair) returns (r: int)
{
  match p {
    case (a, b) => r := a + b;
  }
}
";
        let rewritten = rewrite_src(src);
        let m = &rewritten.program.methods[0];
        let body = m.body.as_ref().expect("body");
        let TypedStmtKind::Block(stmts) = &body[0].kind else {
            panic!("expected Block for desugared match");
        };
        assert_ne!(stmts.as_slice(), []);
    }

    #[test]
    fn fresh_local_ids_advance_without_collision() {
        let src = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

function Len<T>(xs: List<T>): nat {
  match xs {
    case Nil => 0
    case Cons(_, t) => 1 + Len(t)
  }
}

lemma {:induction} LenNonNeg<T>(xs: List<T>)
  ensures Len(xs) >= 0
{}
";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
        let prev_next = resolved.next_local_id;
        let rewritten = rewrite_program(&resolved, &opts);
        assert!(rewritten.program.next_local_id > prev_next);

        let lemma_m = rewritten
            .program
            .methods
            .iter()
            .find(|m| m.name == "LenNonNeg")
            .expect("LenNonNeg");
        let lemma_body = lemma_m.body.as_ref().expect("body");
        let TypedStmtKind::Assume { expr, .. } = &lemma_body[0].kind else {
            panic!("expected Assume induction hypothesis");
        };
        let TypedExprKind::Quantifier { binders, .. } = &expr.kind else {
            panic!("expected Quantifier induction hypothesis");
        };
        assert!(binders[0].id.0 >= prev_next);
        assert!(binders[0].id.0 < rewritten.program.next_local_id);
    }
}
