//! Share a counterexample index across a disjunction of failing universals.
//!
//! Suppose f_j = reach_j && !(forall i :: P_j(i)). For any assignment to the
//! program and to the flags, the disjunction of those f_j is equivalent to
//! exists k :: OR_j (f_j && !P_j(k)). A true flag supplies a witness, and
//! either side needs only one true flag. This avoids instantiating each
//! quantified invariant on every other invariant's Skolem constant.
//!
//! Leave the flag equations intact. Several failing checks can require
//! different witnesses. The solver must still see every such flag and be
//! able to exclude or probe individual failures independently.

use std::collections::HashMap;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieExpr, BoogieSort};

use crate::wp::VcPlan;

/// Recognize only flags whose truth entails failure of the universal.
fn universal_failure(def: &BoogieExpr) -> Option<(&str, &BoogieExpr)> {
    let BoogieExpr::Binary(BBinOp::And, _, negated) = def else {
        return None;
    };
    let BoogieExpr::Unary(BUnOp::Not, universal) = negated.as_ref() else {
        return None;
    };
    let BoogieExpr::Quant {
        is_forall: true,
        vars,
        body,
        ..
    } = universal.as_ref()
    else {
        return None;
    };
    let [(name, BoogieSort::Int)] = vars.as_slice() else {
        return None;
    };
    Some((name, body))
}

/// Accept exactly a disjunction of flags, including a narrowed subset.
/// Avoid recursing down the left spine of very large disjunctions.
fn flags(mut goal: &BoogieExpr) -> Option<Vec<&str>> {
    let mut names = Vec::new();
    while let BoogieExpr::Binary(BBinOp::Or, a, b) = goal {
        let BoogieExpr::Var(name) = b.as_ref() else {
            return None;
        };
        names.push(name.as_str());
        goal = a;
    }
    let BoogieExpr::Var(name) = goal else {
        return None;
    };
    names.push(name);
    names.reverse();
    Some(names)
}

pub struct SharedGoal<'a> {
    pub names: Vec<&'a str>,
    pub targets: HashMap<&'a str, (&'a str, &'a BoogieExpr)>,
}

pub fn shared_goal(plan: &VcPlan) -> Option<SharedGoal<'_>> {
    if !plan.track_ids.is_empty() || plan.assertions.len() < 2 {
        return None;
    }
    let targets: HashMap<_, _> = plan
        .bool_defs
        .iter()
        .filter_map(|(flag, def)| Some((flag.as_str(), universal_failure(def)?)))
        .collect();
    if targets.len() < 2 {
        return None;
    }
    let names = flags(&plan.goal_formula)?;
    names
        .iter()
        .filter(|name| targets.contains_key(**name))
        .nth(1)?;

    Some(SharedGoal { names, targets })
}
