//! Boogie asks for one failed assertion at a time. A failure flag already
//! contains the path to the assertion, including all prior assumptions.
//! Bind these definitions as lets so Z3 can reason about the paths directly.

use std::collections::HashMap;
use std::fmt::Write as _;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieExpr};
use bayleaf_core::DafnyOptions;

use crate::smt2::{
    DIAGNOSTIC_BLOCK, DIAGNOSTIC_LABEL, DeclSmtCache, insert_map_theories, query_prefix,
    write_smt_expr, write_smt_sym,
};
use crate::{PrunedDecls, VcPlan};

pub fn emit(
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    cache: &DeclSmtCache<'_>,
    opts: &DafnyOptions,
) -> Option<(String, Vec<i64>)> {
    if !plan.track_ids.is_empty() {
        return None;
    }
    let defs: HashMap<_, _> = plan
        .bool_defs
        .iter()
        .map(|(k, v)| (k.as_str(), v))
        .collect();
    let checks: Vec<_> = plan
        .assertions
        .iter()
        .map(|(_, flag)| guarded_check(defs.get(flag.as_str())?))
        .collect();
    let first = checks.iter().position(|c| {
        c.is_some_and(|(_, p)| {
            // Reflexive equalities simplify before clause distribution.
            !matches!(p, BoogieExpr::Binary(BBinOp::Eq, a, b) if a == b)
        })
    })?;
    let (reach, check) = checks[first]?;
    // In straight-line code each continuation already assumes the exact
    // guard of its successor. Keep explicit reachability for joins and
    // branches, including paths that bypass the first check entirely.
    let linear = checks[first..].windows(2).all(|pair| {
        let [Some((here, assertion)), Some((BoogieExpr::Var(next), _))] = pair else {
            return false;
        };
        matches!(defs.get(next.as_str()), Some(BoogieExpr::Binary(BBinOp::And, r, p))
            if **here == **r && **assertion == **p)
            || (matches!(assertion, BoogieExpr::BoolLit(true))
                && matches!(here, BoogieExpr::Var(v) if v == next))
    });
    let (mut out, start) = query_prefix(plan, pruned, cache, opts, crate::smt2::QueryMode::Single);
    // The forward reachability predicates encode the paths, so we need
    // one control-flow block. Negative destinations label failed checks.
    let count = i64::try_from(checks.len()).ok()?;
    let labels: Vec<_> = (1..=count + 1)
        .rev()
        .filter(|&i| i != DIAGNOSTIC_BLOCK)
        .collect();
    let selector = format!("({DIAGNOSTIC_LABEL} 0 {DIAGNOSTIC_BLOCK})");
    let _ = writeln!(out, "(declare-fun {DIAGNOSTIC_LABEL} (Int Int) Int)");
    out.push_str("(assert ");
    for (name, value) in &plan.bool_defs {
        out.push_str("(let ((");
        write_smt_sym(&mut out, name);
        out.push(' ');
        write_smt_expr(&mut out, value);
        out.push_str(")) ");
    }
    // For each later flag F, the WP is (label == i ==> !F) && (!F ==> rest).
    // Write it iteratively so that long assertion sequences use constant stack.
    out.push_str("(let ((later (not ");
    for (i, (_, flag)) in plan.assertions.iter().enumerate().skip(first + 1) {
        out.push_str("(let ((ok ");
        if linear {
            write_smt_expr(&mut out, checks[i]?.1);
        } else {
            out.push_str("(not ");
            write_smt_sym(&mut out, flag);
            out.push(')');
        }
        let _ = write!(
            out,
            ")) (and (=> (= {selector} (- 0 {})) ok) (=> ok ",
            labels[i]
        );
    }
    out.push_str("true");
    for _ in first + 1..plan.assertions.len() {
        out.push_str(")))");
    }
    out.push_str(")) (reached ");
    write_smt_expr(&mut out, reach);
    out.push_str(") (checked ");
    write_smt_expr(&mut out, check);
    // Z3 4.16 distributes the outer disjunction of conjunctions. Spell out
    // its two clauses for the reached branch. When the check holds, the
    // continuation must fail. Otherwise the model selects this very check.
    out.push_str(")) ");
    if !linear {
        out.push_str("(or (and (not reached) later) ");
    }
    let _ = write!(
        out,
        "(and reached (or checked (= {selector} (- 0 {}))) (or (not checked) later)))",
        labels[first],
    );
    if !linear {
        out.push(')');
    }
    out.extend(std::iter::repeat_n(')', plan.bool_defs.len()));
    out.push_str(")\n(check-sat)\n");
    insert_map_theories(&mut out, start);
    Some((out, labels))
}

fn guarded_check(value: &BoogieExpr) -> Option<(&BoogieExpr, &BoogieExpr)> {
    if let BoogieExpr::Binary(BBinOp::And, reach, negated) = value
        && let BoogieExpr::Unary(BUnOp::Not, check) = &**negated
    {
        return Some((reach, check));
    }
    None
}

/// An already constant-false flag needs no rewrite. Preserve its original
/// reachability predicate for the control-flow query.
pub fn already_false(value: &BoogieExpr) -> bool {
    matches!(guarded_check(value), Some((_, BoogieExpr::BoolLit(true))))
}
