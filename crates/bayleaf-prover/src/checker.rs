//! Independent, auditable proof-checking kernel for [`ProofCert`].

use std::collections::BTreeMap;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_core::{FastHashMap as HashMap, FastHashSet as HashSet};
use bayleaf_vc::{PrunedDecls, VcPlan};

use crate::cert::{FactId, ProofCert, ProofError, ProofStep, Refutation, RefutationEnd};

const MAX_SPLIT_DEPTH: usize = 16;
const MAX_EVAL_DEPTH: usize = 64;

struct Env<'a> {
    all_decls: &'a [BoogieDecl],
    plan: &'a VcPlan,
    pruned_set: HashSet<usize>,
    int_vars: HashSet<&'a str>,
    int_fns: HashSet<&'a str>,
    facts: Vec<BoogieExpr>,
}

impl<'a> Env<'a> {
    fn new(all_decls: &'a [BoogieDecl], plan: &'a VcPlan, pruned: &PrunedDecls<'a>) -> Self {
        let pruned_set: HashSet<usize> = pruned.indices.iter().copied().collect();
        let mut int_vars = HashSet::default();
        let mut int_fns = HashSet::default();
        for (name, sort) in &plan.dsa_vars {
            if *sort == BoogieSort::Int {
                int_vars.insert(name.as_str());
            }
        }
        for &idx in &pruned.indices {
            if let Some(decl) = all_decls.get(idx) {
                match decl {
                    BoogieDecl::Const { name, sort, .. } if *sort == BoogieSort::Int => {
                        int_vars.insert(name.as_str());
                    }
                    BoogieDecl::Function { name, ret, .. } if *ret == BoogieSort::Int => {
                        int_fns.insert(name.as_str());
                    }
                    _ => {}
                }
            }
        }
        Self {
            all_decls,
            plan,
            pruned_set,
            int_vars,
            int_fns,
            facts: Vec::new(),
        }
    }

    fn fact(&self, id: FactId) -> Result<&BoogieExpr, ProofError> {
        self.facts
            .get(id.0)
            .ok_or(ProofError::FactOutOfBounds(id.0))
    }

    /// The two sides of fact `id`, which must be an `==` or `<=>`.
    fn equality(
        &self,
        id: FactId,
        rule: &'static str,
    ) -> Result<(&BoogieExpr, &BoogieExpr), ProofError> {
        as_eq_or_equiv(self.fact(id)?).ok_or(ProofError::RuleMismatch(rule))
    }

    /// The two operands of fact `id`, which must be an `op` application.
    fn binary(
        &self,
        id: FactId,
        op: BBinOp,
        rule: &'static str,
    ) -> Result<(&BoogieExpr, &BoogieExpr), ProofError> {
        as_bin(self.fact(id)?, op).ok_or(ProofError::RuleMismatch(rule))
    }

    fn decl_in_pruned(&self, idx: usize) -> Result<&'a BoogieDecl, ProofError> {
        if !self.pruned_set.contains(&idx) {
            return Err(ProofError::DeclNotInPruned(idx));
        }
        self.all_decls
            .get(idx)
            .ok_or(ProofError::DeclNotInPruned(idx))
    }

    fn is_provably_int(&self, expr: &BoogieExpr) -> bool {
        match expr {
            BoogieExpr::IntLit(_) => true,
            BoogieExpr::Var(name) => self.int_vars.contains(name.as_str()),
            BoogieExpr::App(name, args) => {
                (args.is_empty() && self.int_vars.contains(name.as_str()))
                    || self.int_fns.contains(name.as_str())
            }
            BoogieExpr::Unary(BUnOp::Neg, inner) => self.is_provably_int(inner),
            BoogieExpr::Binary(BBinOp::Add | BBinOp::Sub | BBinOp::Mul, l, r) => {
                self.is_provably_int(l) && self.is_provably_int(r)
            }
            _ => false,
        }
    }
}

/// Independently verify that `cert` is a sound refutation of `plan.goal_formula`
/// using only declarations in `pruned.indices` and definitions in `plan.bool_defs`.
///
/// # Errors
/// Returns a [`ProofError`] on the first invalid step, missing declaration,
/// sort mismatch, arithmetic overflow, or incomplete refutation branch.
pub fn verify_proof(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    cert: &ProofCert,
) -> Result<(), ProofError> {
    let mut env = Env::new(all_decls, plan, pruned);
    check_refutation(&mut env, &cert.root, 0)
}

fn check_refutation(env: &mut Env<'_>, refut: &Refutation, depth: usize) -> Result<(), ProofError> {
    if depth > MAX_SPLIT_DEPTH {
        return Err(ProofError::SplitDepthExceeded);
    }
    let saved_len = env.facts.len();
    let res = (|| {
        for step in &refut.steps {
            let derived = check_step(env, step)?;
            env.facts.push(derived);
        }
        check_end(env, &refut.end, depth)
    })();
    env.facts.truncate(saved_len);
    res
}

#[allow(clippy::too_many_lines)]
fn check_step(env: &Env<'_>, step: &ProofStep) -> Result<BoogieExpr, ProofError> {
    match step {
        ProofStep::Goal => Ok(env.plan.goal_formula.clone()),
        ProofStep::BoolDef { def_idx } => {
            let (name, expr) = env
                .plan
                .bool_defs
                .get(*def_idx)
                .ok_or(ProofError::InvalidBoolDefIndex(*def_idx))?;
            Ok(BoogieExpr::bin(
                BBinOp::Eq,
                BoogieExpr::Var(name.clone()),
                expr.clone(),
            ))
        }
        ProofStep::ExpandBoolDef { pos, def } => {
            let p = env.fact(*pos)?;
            let d = env.fact(*def)?;
            let (lhs, rhs) = as_eq_or_equiv(d).ok_or(ProofError::RuleMismatch("ExpandBoolDef"))?;
            if p == lhs {
                Ok(rhs.clone())
            } else {
                Err(ProofError::RuleMismatch("ExpandBoolDef"))
            }
        }
        ProofStep::ExpandBoolDefNeg { neg, def } => {
            let n = env.fact(*neg)?;
            let d = env.fact(*def)?;
            let inner = as_not(n).ok_or(ProofError::RuleMismatch("ExpandBoolDefNeg"))?;
            let (lhs, rhs) =
                as_eq_or_equiv(d).ok_or(ProofError::RuleMismatch("ExpandBoolDefNeg"))?;
            if inner == lhs {
                Ok(BoogieExpr::not(rhs.clone()))
            } else {
                Err(ProofError::RuleMismatch("ExpandBoolDefNeg"))
            }
        }
        ProofStep::AndElimLeft(id) => {
            let (l, _) = env.binary(*id, BBinOp::And, "AndElimLeft")?;
            Ok(l.clone())
        }
        ProofStep::AndElimRight(id) => {
            let (_, r) = env.binary(*id, BBinOp::And, "AndElimRight")?;
            Ok(r.clone())
        }
        ProofStep::NotNotElim(id) => {
            let inner = as_not(env.fact(*id)?).ok_or(ProofError::RuleMismatch("NotNotElim"))?;
            as_not(inner)
                .cloned()
                .ok_or(ProofError::RuleMismatch("NotNotElim"))
        }
        ProofStep::DeMorganNotOrLeft(id) => {
            let inner =
                as_not(env.fact(*id)?).ok_or(ProofError::RuleMismatch("DeMorganNotOrLeft"))?;
            let (l, _) =
                as_bin(inner, BBinOp::Or).ok_or(ProofError::RuleMismatch("DeMorganNotOrLeft"))?;
            Ok(BoogieExpr::not(l.clone()))
        }
        ProofStep::DeMorganNotOrRight(id) => {
            let inner =
                as_not(env.fact(*id)?).ok_or(ProofError::RuleMismatch("DeMorganNotOrRight"))?;
            let (_, r) =
                as_bin(inner, BBinOp::Or).ok_or(ProofError::RuleMismatch("DeMorganNotOrRight"))?;
            Ok(BoogieExpr::not(r.clone()))
        }
        ProofStep::DeMorganNotImpliesLeft(id) => {
            let inner =
                as_not(env.fact(*id)?).ok_or(ProofError::RuleMismatch("DeMorganNotImpliesLeft"))?;
            let (l, _) = as_bin(inner, BBinOp::Implies)
                .ok_or(ProofError::RuleMismatch("DeMorganNotImpliesLeft"))?;
            Ok(l.clone())
        }
        ProofStep::DeMorganNotImpliesRight(id) => {
            let inner = as_not(env.fact(*id)?)
                .ok_or(ProofError::RuleMismatch("DeMorganNotImpliesRight"))?;
            let (_, r) = as_bin(inner, BBinOp::Implies)
                .ok_or(ProofError::RuleMismatch("DeMorganNotImpliesRight"))?;
            Ok(BoogieExpr::not(r.clone()))
        }
        ProofStep::ImpliesElim { imp, lhs } => {
            let (a, b) = env.binary(*imp, BBinOp::Implies, "ImpliesElim")?;
            if env.fact(*lhs)? == a {
                Ok(b.clone())
            } else {
                Err(ProofError::RuleMismatch("ImpliesElim"))
            }
        }
        ProofStep::OrUnitLeft { disj, not_rhs } => {
            let (a, b) = env.binary(*disj, BBinOp::Or, "OrUnitLeft")?;
            if matches_negation(env.fact(*not_rhs)?, b) {
                Ok(a.clone())
            } else {
                Err(ProofError::RuleMismatch("OrUnitLeft"))
            }
        }
        ProofStep::OrUnitRight { disj, not_lhs } => {
            let (a, b) = env.binary(*disj, BBinOp::Or, "OrUnitRight")?;
            if matches_negation(env.fact(*not_lhs)?, a) {
                Ok(b.clone())
            } else {
                Err(ProofError::RuleMismatch("OrUnitRight"))
            }
        }
        ProofStep::EquivElim { eq, lhs } => {
            let (a, b) = env.equality(*eq, "EquivElim")?;
            if env.fact(*lhs)? == a {
                Ok(b.clone())
            } else {
                Err(ProofError::RuleMismatch("EquivElim"))
            }
        }
        ProofStep::EquivElimRev { eq, rhs } => {
            let (a, b) = env.equality(*eq, "EquivElimRev")?;
            if env.fact(*rhs)? == b {
                Ok(a.clone())
            } else {
                Err(ProofError::RuleMismatch("EquivElimRev"))
            }
        }
        ProofStep::EquivElimNeg { eq, not_lhs } => {
            let (a, b) = env.equality(*eq, "EquivElimNeg")?;
            if matches_negation(env.fact(*not_lhs)?, a) {
                Ok(BoogieExpr::not(b.clone()))
            } else {
                Err(ProofError::RuleMismatch("EquivElimNeg"))
            }
        }
        ProofStep::EquivElimNegRev { eq, not_rhs } => {
            let (a, b) = env.equality(*eq, "EquivElimNegRev")?;
            if matches_negation(env.fact(*not_rhs)?, b) {
                Ok(BoogieExpr::not(a.clone()))
            } else {
                Err(ProofError::RuleMismatch("EquivElimNegRev"))
            }
        }
        ProofStep::NotEquivElim { neq, lhs } => {
            let (a, b) = as_neq(env.fact(*neq)?).ok_or(ProofError::RuleMismatch("NotEquivElim"))?;
            if env.fact(*lhs)? == a {
                Ok(BoogieExpr::not(b.clone()))
            } else {
                Err(ProofError::RuleMismatch("NotEquivElim"))
            }
        }
        ProofStep::NotEquivElimRev { neq, rhs } => {
            let (a, b) =
                as_neq(env.fact(*neq)?).ok_or(ProofError::RuleMismatch("NotEquivElimRev"))?;
            if env.fact(*rhs)? == b {
                Ok(BoogieExpr::not(a.clone()))
            } else {
                Err(ProofError::RuleMismatch("NotEquivElimRev"))
            }
        }
        ProofStep::NotEquivElimNeg { neq, not_lhs } => {
            let (a, b) =
                as_neq(env.fact(*neq)?).ok_or(ProofError::RuleMismatch("NotEquivElimNeg"))?;
            if matches_negation(env.fact(*not_lhs)?, a) {
                Ok(b.clone())
            } else {
                Err(ProofError::RuleMismatch("NotEquivElimNeg"))
            }
        }
        ProofStep::NotEquivElimNegRev { neq, not_rhs } => {
            let (a, b) =
                as_neq(env.fact(*neq)?).ok_or(ProofError::RuleMismatch("NotEquivElimNegRev"))?;
            if matches_negation(env.fact(*not_rhs)?, b) {
                Ok(a.clone())
            } else {
                Err(ProofError::RuleMismatch("NotEquivElimNegRev"))
            }
        }
        ProofStep::TrueIntro => Ok(BoogieExpr::BoolLit(true)),
        ProofStep::NotFalseIntro => Ok(BoogieExpr::not(BoogieExpr::BoolLit(false))),
        ProofStep::AndIntro { left, right } => {
            let l = env.fact(*left)?.clone();
            let r = env.fact(*right)?.clone();
            Ok(BoogieExpr::and(l, r))
        }
        ProofStep::NotAndUnitLeft { neg_and, rhs } => {
            let inner =
                as_not(env.fact(*neg_and)?).ok_or(ProofError::RuleMismatch("NotAndUnitLeft"))?;
            let (a, b) =
                as_bin(inner, BBinOp::And).ok_or(ProofError::RuleMismatch("NotAndUnitLeft"))?;
            if env.fact(*rhs)? == b {
                Ok(BoogieExpr::not(a.clone()))
            } else {
                Err(ProofError::RuleMismatch("NotAndUnitLeft"))
            }
        }
        ProofStep::NotAndUnitRight { neg_and, lhs } => {
            let inner =
                as_not(env.fact(*neg_and)?).ok_or(ProofError::RuleMismatch("NotAndUnitRight"))?;
            let (a, b) =
                as_bin(inner, BBinOp::And).ok_or(ProofError::RuleMismatch("NotAndUnitRight"))?;
            if env.fact(*lhs)? == a {
                Ok(BoogieExpr::not(b.clone()))
            } else {
                Err(ProofError::RuleMismatch("NotAndUnitRight"))
            }
        }
        ProofStep::DefineFunExpand { decl_idx, args } => {
            let decl = env.decl_in_pruned(*decl_idx)?;
            let BoogieDecl::Function {
                name,
                params,
                body: Some(body),
                ..
            } = decl
            else {
                return Err(ProofError::InvalidDeclKind(*decl_idx));
            };
            if params.len() != args.len() {
                return Err(ProofError::InvalidSubstitution("define-fun arity mismatch"));
            }
            let subst_map: HashMap<&str, &BoogieExpr> = params
                .iter()
                .zip(args.iter())
                .map(|((p, _), a)| (p.as_str(), a))
                .collect();
            let rhs = apply_subst(body, &subst_map)?;
            let lhs = if args.is_empty() {
                BoogieExpr::Var(name.clone())
            } else {
                BoogieExpr::App(name.clone(), args.clone())
            };
            Ok(BoogieExpr::bin(BBinOp::Eq, lhs, rhs))
        }
        ProofStep::UniqueDistinct {
            left_decl,
            right_decl,
        } => {
            if left_decl == right_decl {
                return Err(ProofError::NonUniqueConst(*left_decl, *right_decl));
            }
            let d1 = env.decl_in_pruned(*left_decl)?;
            let d2 = env.decl_in_pruned(*right_decl)?;
            let (
                BoogieDecl::Const {
                    name: n1,
                    sort: s1,
                    unique: u1,
                    ..
                },
                BoogieDecl::Const {
                    name: n2,
                    sort: s2,
                    unique: u2,
                    ..
                },
            ) = (d1, d2)
            else {
                return Err(ProofError::NonUniqueConst(*left_decl, *right_decl));
            };
            if !*u1 || !*u2 || n1 == n2 {
                return Err(ProofError::NonUniqueConst(*left_decl, *right_decl));
            }
            if s1 != s2 {
                return Err(ProofError::SortMismatch("UniqueDistinct"));
            }
            Ok(BoogieExpr::bin(
                BBinOp::Neq,
                BoogieExpr::Var(n1.clone()),
                BoogieExpr::Var(n2.clone()),
            ))
        }
        ProofStep::AxiomInst { decl_idx, subst } => check_axiom_inst(env, *decl_idx, subst),
        ProofStep::Refl(term) => Ok(BoogieExpr::bin(BBinOp::Eq, term.clone(), term.clone())),
        ProofStep::Sym(id) => {
            let (a, b) = env.equality(*id, "Sym")?;
            Ok(BoogieExpr::bin(BBinOp::Eq, b.clone(), a.clone()))
        }
        ProofStep::Trans { left, right } => {
            let (a, b1) = env.equality(*left, "Trans")?;
            let (b2, c) = env.equality(*right, "Trans")?;
            if b1 == b2 {
                Ok(BoogieExpr::bin(BBinOp::Eq, a.clone(), c.clone()))
            } else {
                Err(ProofError::RuleMismatch("Trans"))
            }
        }
        ProofStep::Congruence { func, eqs } => {
            let mut ls = Vec::with_capacity(eqs.len());
            let mut rs = Vec::with_capacity(eqs.len());
            for &id in eqs {
                let (l, r) = env.equality(id, "Congruence")?;
                ls.push(l.clone());
                rs.push(r.clone());
            }
            Ok(BoogieExpr::bin(
                BBinOp::Eq,
                BoogieExpr::App(func.clone(), ls),
                BoogieExpr::App(func.clone(), rs),
            ))
        }
        ProofStep::SelectCongruence { arr_eq, idx_eq } => {
            let (a1, a2) = env.equality(*arr_eq, "SelectCongruence")?;
            let (i1, i2) = env.equality(*idx_eq, "SelectCongruence")?;
            Ok(BoogieExpr::bin(
                BBinOp::Eq,
                BoogieExpr::Select(Box::new(a1.clone()), Box::new(i1.clone())),
                BoogieExpr::Select(Box::new(a2.clone()), Box::new(i2.clone())),
            ))
        }
        ProofStep::StoreCongruence {
            arr_eq,
            idx_eq,
            val_eq,
        } => {
            let (a1, a2) = env.equality(*arr_eq, "StoreCongruence")?;
            let (i1, i2) = env.equality(*idx_eq, "StoreCongruence")?;
            let (v1, v2) = env.equality(*val_eq, "StoreCongruence")?;
            Ok(BoogieExpr::bin(
                BBinOp::Eq,
                BoogieExpr::Store(
                    Box::new(a1.clone()),
                    Box::new(i1.clone()),
                    Box::new(v1.clone()),
                ),
                BoogieExpr::Store(
                    Box::new(a2.clone()),
                    Box::new(i2.clone()),
                    Box::new(v2.clone()),
                ),
            ))
        }
        ProofStep::SubstFact { fact, eq } => {
            let target = env.fact(*fact)?;
            let (lhs, rhs) = env.equality(*eq, "SubstFact")?;
            Ok(replace_subterm(target, lhs, rhs))
        }
        ProofStep::SelectStoreSame { arr, idx, val } => {
            let lhs = BoogieExpr::Select(
                Box::new(BoogieExpr::Store(
                    Box::new(arr.clone()),
                    Box::new(idx.clone()),
                    Box::new(val.clone()),
                )),
                Box::new(idx.clone()),
            );
            Ok(BoogieExpr::bin(BBinOp::Eq, lhs, val.clone()))
        }
        ProofStep::SelectStoreDiff { arr, val, neq } => {
            let (i, j) =
                as_neq(env.fact(*neq)?).ok_or(ProofError::RuleMismatch("SelectStoreDiff"))?;
            let lhs = BoogieExpr::Select(
                Box::new(BoogieExpr::Store(
                    Box::new(arr.clone()),
                    Box::new(i.clone()),
                    Box::new(val.clone()),
                )),
                Box::new(j.clone()),
            );
            let rhs = BoogieExpr::Select(Box::new(arr.clone()), Box::new(j.clone()));
            Ok(BoogieExpr::bin(BBinOp::Eq, lhs, rhs))
        }
        ProofStep::SelectConstArray {
            idx_sort,
            val_sort,
            val,
            idx,
        } => {
            let lhs = BoogieExpr::Select(
                Box::new(BoogieExpr::ConstArray(
                    idx_sort.clone(),
                    val_sort.clone(),
                    Box::new(val.clone()),
                )),
                Box::new(idx.clone()),
            );
            Ok(BoogieExpr::bin(BBinOp::Eq, lhs, val.clone()))
        }
        ProofStep::BoolEval(expr) => {
            let val = eval_ground_bool(expr, 0).ok_or(ProofError::NotGround)?;
            Ok(BoogieExpr::bin(
                BBinOp::Eq,
                expr.clone(),
                BoogieExpr::BoolLit(val),
            ))
        }
        ProofStep::IteTrue {
            cond,
            then_br,
            else_br,
        } => {
            let c = env.fact(*cond)?;
            Ok(BoogieExpr::bin(
                BBinOp::Eq,
                BoogieExpr::Ite(
                    Box::new(c.clone()),
                    Box::new(then_br.clone()),
                    Box::new(else_br.clone()),
                ),
                then_br.clone(),
            ))
        }
        ProofStep::IteFalse {
            not_cond,
            then_br,
            else_br,
        } => {
            let c = as_not(env.fact(*not_cond)?).ok_or(ProofError::RuleMismatch("IteFalse"))?;
            Ok(BoogieExpr::bin(
                BBinOp::Eq,
                BoogieExpr::Ite(
                    Box::new(c.clone()),
                    Box::new(then_br.clone()),
                    Box::new(else_br.clone()),
                ),
                else_br.clone(),
            ))
        }
    }
}

fn check_axiom_inst(
    env: &Env<'_>,
    decl_idx: usize,
    subst: &[(String, BoogieExpr)],
) -> Result<BoogieExpr, ProofError> {
    let decl = env.decl_in_pruned(decl_idx)?;
    let (BoogieDecl::Axiom { expr, .. }
    | BoogieDecl::Definition { expr, .. }
    | BoogieDecl::GatedAxiom { expr, .. }) = decl
    else {
        return Err(ProofError::InvalidDeclKind(decl_idx));
    };
    if subst.is_empty() {
        return Ok(expr.clone());
    }
    let BoogieExpr::Quant {
        is_forall: true,
        vars,
        body,
        ..
    } = expr
    else {
        return Err(ProofError::InvalidSubstitution(
            "axiom is not a universal quantifier",
        ));
    };
    if vars.len() != subst.len() {
        return Err(ProofError::InvalidSubstitution("quantifier arity mismatch"));
    }
    let mut map: HashMap<&str, &BoogieExpr> = HashMap::default();
    map.reserve(subst.len());
    for (vname, _) in vars {
        let Some((_, val)) = subst.iter().find(|(k, _)| k == vname) else {
            return Err(ProofError::InvalidSubstitution("missing bound var"));
        };
        if map.insert(vname.as_str(), val).is_some() {
            return Err(ProofError::InvalidSubstitution("duplicate bound var"));
        }
    }
    apply_subst(body, &map)
}

fn check_end(env: &mut Env<'_>, end: &RefutationEnd, depth: usize) -> Result<(), ProofError> {
    match end {
        RefutationEnd::FalseFact(id) => {
            if matches!(env.fact(*id)?, BoogieExpr::BoolLit(false)) {
                Ok(())
            } else {
                Err(ProofError::RuleMismatch("FalseFact"))
            }
        }
        RefutationEnd::NotTrueFact(id) => {
            if matches!(as_not(env.fact(*id)?), Some(BoogieExpr::BoolLit(true))) {
                Ok(())
            } else {
                Err(ProofError::RuleMismatch("NotTrueFact"))
            }
        }
        RefutationEnd::Contradiction { pos, neg } => {
            let p = env.fact(*pos)?;
            let n = env.fact(*neg)?;
            if matches_negation(n, p) {
                Ok(())
            } else {
                Err(ProofError::RuleMismatch("Contradiction"))
            }
        }
        RefutationEnd::NotEqRefl(id) => {
            let inner = as_not(env.fact(*id)?).ok_or(ProofError::RuleMismatch("NotEqRefl"))?;
            let (a, b) = as_eq_or_equiv(inner).ok_or(ProofError::RuleMismatch("NotEqRefl"))?;
            if a == b {
                Ok(())
            } else {
                Err(ProofError::RuleMismatch("NotEqRefl"))
            }
        }
        RefutationEnd::DistinctRefl(id) => {
            let (a, b) = env.binary(*id, BBinOp::Neq, "DistinctRefl")?;
            if a == b {
                Ok(())
            } else {
                Err(ProofError::RuleMismatch("DistinctRefl"))
            }
        }
        RefutationEnd::FarkasLia { terms } => check_farkas_lia(env, terms),
        RefutationEnd::OrSplit { disj, left, right } => {
            let (a, b) = env.binary(*disj, BBinOp::Or, "OrSplit")?;
            let (a, b) = (a.clone(), b.clone());
            check_branch(env, a, left, depth)?;
            check_branch(env, b, right, depth)
        }
        RefutationEnd::ImpliesSplit { imp, not_lhs, rhs } => {
            let (a, b) = env.binary(*imp, BBinOp::Implies, "ImpliesSplit")?;
            let (na, b) = (BoogieExpr::not(a.clone()), b.clone());
            check_branch(env, na, not_lhs, depth)?;
            check_branch(env, b, rhs, depth)
        }
        RefutationEnd::BoolSplit { cond, pos, neg } => {
            check_branch(env, cond.clone(), pos, depth)?;
            check_branch(env, BoogieExpr::not(cond.clone()), neg, depth)
        }
    }
}

/// Check one side of a case split with `assumption` added to the branch facts.
fn check_branch(
    env: &mut Env<'_>,
    assumption: BoogieExpr,
    refut: &Refutation,
    depth: usize,
) -> Result<(), ProofError> {
    env.facts.push(assumption);
    let res = check_refutation(env, refut, depth + 1);
    env.facts.pop();
    res
}

/// Linear form `sum(coeffs[t] * t) + constant <= 0` using checked `i128` arithmetic.
#[derive(Debug, Default)]
struct LinForm {
    coeffs: BTreeMap<String, i128>,
    constant: i128,
}

impl LinForm {
    /// The single uninterpreted term `expr` with coefficient one.
    fn atom(expr: &BoogieExpr) -> Self {
        Self {
            coeffs: BTreeMap::from([(format!("{expr:?}"), 1)]),
            constant: 0,
        }
    }

    fn add_scaled(&mut self, other: &Self, scale: i128) -> Result<(), ProofError> {
        let sc = other
            .constant
            .checked_mul(scale)
            .ok_or(ProofError::ArithmeticOverflow)?;
        self.constant = self
            .constant
            .checked_add(sc)
            .ok_or(ProofError::ArithmeticOverflow)?;
        for (k, &v) in &other.coeffs {
            let sv = v.checked_mul(scale).ok_or(ProofError::ArithmeticOverflow)?;
            let next = self
                .coeffs
                .get(k)
                .copied()
                .unwrap_or(0)
                .checked_add(sv)
                .ok_or(ProofError::ArithmeticOverflow)?;
            if next == 0 {
                self.coeffs.remove(k);
            } else {
                self.coeffs.insert(k.clone(), next);
            }
        }
        Ok(())
    }

    fn sub_form(&mut self, other: &Self) -> Result<(), ProofError> {
        self.add_scaled(other, -1)
    }

    fn add_const(&mut self, c: i128) -> Result<(), ProofError> {
        self.constant = self
            .constant
            .checked_add(c)
            .ok_or(ProofError::ArithmeticOverflow)?;
        Ok(())
    }
}

fn check_farkas_lia(env: &Env<'_>, terms: &[(FactId, i128)]) -> Result<(), ProofError> {
    if terms.is_empty() {
        return Err(ProofError::InvalidFarkasResidual);
    }
    let mut sum = LinForm::default();
    for &(fid, mult) in terms {
        let fact = env.fact(fid)?;
        if mult == 0 {
            return Err(ProofError::InvalidFarkasMultiplier(mult));
        }
        let lin = if let BoogieExpr::Binary(BBinOp::Eq, l, r) = fact {
            let mut form = expr_to_lin(l)?;
            form.sub_form(&expr_to_lin(r)?)?;
            form
        } else if mult > 0 {
            fact_to_le_zero(env, fact)?
        } else {
            return Err(ProofError::InvalidFarkasMultiplier(mult));
        };
        sum.add_scaled(&lin, mult)?;
    }
    if !sum.coeffs.is_empty() || sum.constant <= 0 {
        return Err(ProofError::InvalidFarkasResidual);
    }
    Ok(())
}

fn fact_to_le_zero(env: &Env<'_>, fact: &BoogieExpr) -> Result<LinForm, ProofError> {
    let mismatch = ProofError::RuleMismatch("FarkasLia");
    let (op, l, r) = match (as_not(fact), fact) {
        (Some(BoogieExpr::Binary(op, l, r)), _) => {
            let complement = match op {
                BBinOp::Le => BBinOp::Gt,
                BBinOp::Lt => BBinOp::Ge,
                BBinOp::Ge => BBinOp::Lt,
                BBinOp::Gt => BBinOp::Le,
                _ => return Err(mismatch),
            };
            (complement, l, r)
        }
        (None, BoogieExpr::Binary(op, l, r)) => (*op, l, r),
        _ => return Err(mismatch),
    };
    // `lo <= hi`, or `lo < hi` which tightens to `lo + 1 <= hi` over Int only.
    let (lo, hi, strict) = match op {
        BBinOp::Le => (l, r, None),
        BBinOp::Ge => (r, l, None),
        BBinOp::Lt => (l, r, Some("FarkasLia strict < requires Int")),
        BBinOp::Gt => (r, l, Some("FarkasLia strict > requires Int")),
        _ => return Err(mismatch),
    };
    if let Some(message) = strict
        && (!env.is_provably_int(l) || !env.is_provably_int(r))
    {
        return Err(ProofError::SortMismatch(message));
    }
    let mut form = expr_to_lin(lo)?;
    form.sub_form(&expr_to_lin(hi)?)?;
    if strict.is_some() {
        form.add_const(1)?;
    }
    Ok(form)
}

fn expr_to_lin(expr: &BoogieExpr) -> Result<LinForm, ProofError> {
    match expr {
        BoogieExpr::IntLit(s) => {
            let v = s
                .parse::<i128>()
                .map_err(|_| ProofError::ArithmeticOverflow)?;
            Ok(LinForm {
                coeffs: BTreeMap::new(),
                constant: v,
            })
        }
        BoogieExpr::Unary(BUnOp::Neg, inner) => {
            let mut f = expr_to_lin(inner)?;
            f.constant = f
                .constant
                .checked_neg()
                .ok_or(ProofError::ArithmeticOverflow)?;
            for v in f.coeffs.values_mut() {
                *v = v.checked_neg().ok_or(ProofError::ArithmeticOverflow)?;
            }
            Ok(f)
        }
        BoogieExpr::Binary(BBinOp::Add, l, r) => {
            let mut fl = expr_to_lin(l)?;
            fl.add_scaled(&expr_to_lin(r)?, 1)?;
            Ok(fl)
        }
        BoogieExpr::Binary(BBinOp::Sub, l, r) => {
            let mut fl = expr_to_lin(l)?;
            fl.sub_form(&expr_to_lin(r)?)?;
            Ok(fl)
        }
        BoogieExpr::Binary(BBinOp::Mul, l, r) => {
            for (literal, factor) in [(l, r), (r, l)] {
                if let Some(k) = as_int_const(literal) {
                    let mut out = LinForm::default();
                    out.add_scaled(&expr_to_lin(factor)?, k)?;
                    return Ok(out);
                }
            }
            Ok(LinForm::atom(expr))
        }
        BoogieExpr::Var(_) | BoogieExpr::App(_, _) | BoogieExpr::Select(_, _) => {
            Ok(LinForm::atom(expr))
        }
        _ => Err(ProofError::RuleMismatch("FarkasLia non-linear term")),
    }
}

fn as_int_const(expr: &BoogieExpr) -> Option<i128> {
    match expr {
        BoogieExpr::IntLit(s) => s.parse::<i128>().ok(),
        BoogieExpr::Unary(BUnOp::Neg, inner) => as_int_const(inner)?.checked_neg(),
        _ => None,
    }
}

fn as_not(expr: &BoogieExpr) -> Option<&BoogieExpr> {
    match expr {
        BoogieExpr::Unary(BUnOp::Not, inner) => Some(inner),
        _ => None,
    }
}

fn as_bin(expr: &BoogieExpr, expected: BBinOp) -> Option<(&BoogieExpr, &BoogieExpr)> {
    match expr {
        BoogieExpr::Binary(op, l, r) if *op == expected => Some((l, r)),
        _ => None,
    }
}

fn as_eq_or_equiv(expr: &BoogieExpr) -> Option<(&BoogieExpr, &BoogieExpr)> {
    match expr {
        BoogieExpr::Binary(BBinOp::Eq | BBinOp::Equiv, l, r) => Some((l, r)),
        _ => None,
    }
}

fn as_neq(expr: &BoogieExpr) -> Option<(&BoogieExpr, &BoogieExpr)> {
    if let BoogieExpr::Binary(BBinOp::Neq, l, r) = expr {
        return Some((l, r));
    }
    if let Some(inner) = as_not(expr) {
        return as_eq_or_equiv(inner);
    }
    None
}

fn matches_negation(neg_fact: &BoogieExpr, target: &BoogieExpr) -> bool {
    as_not(neg_fact) == Some(target) || as_not(target) == Some(neg_fact)
}

#[allow(clippy::too_many_lines)]
fn apply_subst(
    expr: &BoogieExpr,
    subst: &HashMap<&str, &BoogieExpr>,
) -> Result<BoogieExpr, ProofError> {
    Ok(match expr {
        BoogieExpr::Var(name) => subst
            .get(name.as_str())
            .map_or_else(|| expr.clone(), |v| (*v).clone()),
        BoogieExpr::App(name, args) => {
            if args.is_empty()
                && let Some(v) = subst.get(name.as_str())
            {
                return Ok((*v).clone());
            }
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(apply_subst(a, subst)?);
            }
            BoogieExpr::App(name.clone(), new_args)
        }
        BoogieExpr::Unary(op, inner) => {
            BoogieExpr::Unary(*op, Box::new(apply_subst(inner, subst)?))
        }
        BoogieExpr::Binary(op, l, r) => BoogieExpr::Binary(
            *op,
            Box::new(apply_subst(l, subst)?),
            Box::new(apply_subst(r, subst)?),
        ),
        BoogieExpr::Ite(c, t, e) => BoogieExpr::Ite(
            Box::new(apply_subst(c, subst)?),
            Box::new(apply_subst(t, subst)?),
            Box::new(apply_subst(e, subst)?),
        ),
        BoogieExpr::Select(a, i) => BoogieExpr::Select(
            Box::new(apply_subst(a, subst)?),
            Box::new(apply_subst(i, subst)?),
        ),
        BoogieExpr::Store(a, i, v) => BoogieExpr::Store(
            Box::new(apply_subst(a, subst)?),
            Box::new(apply_subst(i, subst)?),
            Box::new(apply_subst(v, subst)?),
        ),
        BoogieExpr::ConstArray(ks, vs, v) => {
            BoogieExpr::ConstArray(ks.clone(), vs.clone(), Box::new(apply_subst(v, subst)?))
        }
        BoogieExpr::BvZeroExtend(k, inner) => {
            BoogieExpr::BvZeroExtend(*k, Box::new(apply_subst(inner, subst)?))
        }
        BoogieExpr::BvExtract(hi, lo, inner) => {
            BoogieExpr::BvExtract(*hi, *lo, Box::new(apply_subst(inner, subst)?))
        }
        BoogieExpr::BvToInt(inner) => BoogieExpr::BvToInt(Box::new(apply_subst(inner, subst)?)),
        BoogieExpr::IntToBv(w, inner) => {
            BoogieExpr::IntToBv(*w, Box::new(apply_subst(inner, subst)?))
        }
        BoogieExpr::Let(binds, body) => {
            let mut inner_subst = subst.clone();
            let mut new_binds = Vec::with_capacity(binds.len());
            for (n, v) in binds {
                new_binds.push((n.clone(), apply_subst(v, subst)?));
                inner_subst.remove(n.as_str());
            }
            for &val in inner_subst.values() {
                if expr_contains_any_var(val, binds.iter().map(|(n, _)| n.as_str())) {
                    return Err(ProofError::InvalidSubstitution("variable capture in let"));
                }
            }
            BoogieExpr::Let(new_binds, Box::new(apply_subst(body, &inner_subst)?))
        }
        BoogieExpr::Quant {
            is_forall,
            vars,
            triggers,
            weight,
            body,
        } => {
            let mut inner_subst = subst.clone();
            for (n, _) in vars {
                inner_subst.remove(n.as_str());
            }
            for &val in inner_subst.values() {
                if expr_contains_any_var(val, vars.iter().map(|(n, _)| n.as_str())) {
                    return Err(ProofError::InvalidSubstitution(
                        "variable capture in quantifier",
                    ));
                }
            }
            let mut new_triggers = Vec::with_capacity(triggers.len());
            for tg in triggers {
                let mut new_tg = Vec::with_capacity(tg.len());
                for t in tg {
                    new_tg.push(apply_subst(t, &inner_subst)?);
                }
                new_triggers.push(new_tg);
            }
            BoogieExpr::Quant {
                is_forall: *is_forall,
                vars: vars.clone(),
                triggers: new_triggers,
                weight: *weight,
                body: Box::new(apply_subst(body, &inner_subst)?),
            }
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _) => expr.clone(),
    })
}

fn expr_contains_any_var<'a>(
    expr: &BoogieExpr,
    mut names: impl Iterator<Item = &'a str> + Clone,
) -> bool {
    match expr {
        BoogieExpr::Var(n) => names.any(|k| k == n.as_str()),
        BoogieExpr::App(name, args) => {
            (args.is_empty() && names.clone().any(|k| k == name.as_str()))
                || args.iter().any(|a| expr_contains_any_var(a, names.clone()))
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => expr_contains_any_var(e, names),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            expr_contains_any_var(l, names.clone()) || expr_contains_any_var(r, names)
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            expr_contains_any_var(c, names.clone())
                || expr_contains_any_var(t, names.clone())
                || expr_contains_any_var(e, names)
        }
        BoogieExpr::Let(binds, body) => {
            binds
                .iter()
                .any(|(_, v)| expr_contains_any_var(v, names.clone()))
                || expr_contains_any_var(body, names)
        }
        BoogieExpr::Quant { triggers, body, .. } => {
            triggers
                .iter()
                .flatten()
                .any(|t| expr_contains_any_var(t, names.clone()))
                || expr_contains_any_var(body, names)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _) => false,
    }
}

fn replace_subterm(expr: &BoogieExpr, lhs: &BoogieExpr, rhs: &BoogieExpr) -> BoogieExpr {
    if expr == lhs {
        return rhs.clone();
    }
    match expr {
        BoogieExpr::Unary(op, inner) => {
            BoogieExpr::Unary(*op, Box::new(replace_subterm(inner, lhs, rhs)))
        }
        BoogieExpr::Binary(op, l, r) => BoogieExpr::Binary(
            *op,
            Box::new(replace_subterm(l, lhs, rhs)),
            Box::new(replace_subterm(r, lhs, rhs)),
        ),
        BoogieExpr::App(name, args) => BoogieExpr::App(
            name.clone(),
            args.iter().map(|a| replace_subterm(a, lhs, rhs)).collect(),
        ),
        BoogieExpr::Ite(c, t, e) => BoogieExpr::Ite(
            Box::new(replace_subterm(c, lhs, rhs)),
            Box::new(replace_subterm(t, lhs, rhs)),
            Box::new(replace_subterm(e, lhs, rhs)),
        ),
        BoogieExpr::Select(a, i) => BoogieExpr::Select(
            Box::new(replace_subterm(a, lhs, rhs)),
            Box::new(replace_subterm(i, lhs, rhs)),
        ),
        BoogieExpr::Store(a, i, v) => BoogieExpr::Store(
            Box::new(replace_subterm(a, lhs, rhs)),
            Box::new(replace_subterm(i, lhs, rhs)),
            Box::new(replace_subterm(v, lhs, rhs)),
        ),
        BoogieExpr::ConstArray(ks, vs, v) => BoogieExpr::ConstArray(
            ks.clone(),
            vs.clone(),
            Box::new(replace_subterm(v, lhs, rhs)),
        ),
        BoogieExpr::BvZeroExtend(k, e) => {
            BoogieExpr::BvZeroExtend(*k, Box::new(replace_subterm(e, lhs, rhs)))
        }
        BoogieExpr::BvExtract(hi, lo, e) => {
            BoogieExpr::BvExtract(*hi, *lo, Box::new(replace_subterm(e, lhs, rhs)))
        }
        BoogieExpr::BvToInt(e) => BoogieExpr::BvToInt(Box::new(replace_subterm(e, lhs, rhs))),
        BoogieExpr::IntToBv(w, e) => {
            BoogieExpr::IntToBv(*w, Box::new(replace_subterm(e, lhs, rhs)))
        }
        BoogieExpr::Let(_, _)
        | BoogieExpr::Quant { .. }
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => expr.clone(),
    }
}

fn eval_ground_bool(expr: &BoogieExpr, depth: usize) -> Option<bool> {
    if depth > MAX_EVAL_DEPTH {
        return None;
    }
    let d = depth + 1;
    match expr {
        BoogieExpr::BoolLit(b) => Some(*b),
        BoogieExpr::Unary(BUnOp::Not, inner) => Some(!eval_ground_bool(inner, d)?),
        BoogieExpr::Binary(op, l, r) => match op {
            BBinOp::And => Some(eval_ground_bool(l, d)? && eval_ground_bool(r, d)?),
            BBinOp::Or => Some(eval_ground_bool(l, d)? || eval_ground_bool(r, d)?),
            BBinOp::Implies => Some(!eval_ground_bool(l, d)? || eval_ground_bool(r, d)?),
            BBinOp::Equiv => Some(eval_ground_bool(l, d)? == eval_ground_bool(r, d)?),
            BBinOp::Eq => {
                if let (Some(lb), Some(rb)) = (eval_ground_bool(l, d), eval_ground_bool(r, d)) {
                    Some(lb == rb)
                } else if let (Some((lv, lw)), Some((rv, rw))) =
                    (eval_ground_bv(l, d), eval_ground_bv(r, d))
                {
                    (lw == rw).then_some(lv == rv)
                } else {
                    Some(eval_ground_int(l, d)? == eval_ground_int(r, d)?)
                }
            }
            BBinOp::Neq => {
                if let (Some(lb), Some(rb)) = (eval_ground_bool(l, d), eval_ground_bool(r, d)) {
                    Some(lb != rb)
                } else if let (Some((lv, lw)), Some((rv, rw))) =
                    (eval_ground_bv(l, d), eval_ground_bv(r, d))
                {
                    (lw == rw).then_some(lv != rv)
                } else {
                    Some(eval_ground_int(l, d)? != eval_ground_int(r, d)?)
                }
            }
            BBinOp::Lt => Some(eval_ground_int(l, d)? < eval_ground_int(r, d)?),
            BBinOp::Le => Some(eval_ground_int(l, d)? <= eval_ground_int(r, d)?),
            BBinOp::Gt => Some(eval_ground_int(l, d)? > eval_ground_int(r, d)?),
            BBinOp::Ge => Some(eval_ground_int(l, d)? >= eval_ground_int(r, d)?),
            BBinOp::BvULt => {
                let ((lv, lw), (rv, rw)) = (eval_ground_bv(l, d)?, eval_ground_bv(r, d)?);
                (lw == rw).then_some(lv < rv)
            }
            BBinOp::BvULe => {
                let ((lv, lw), (rv, rw)) = (eval_ground_bv(l, d)?, eval_ground_bv(r, d)?);
                (lw == rw).then_some(lv <= rv)
            }
            BBinOp::BvUGt => {
                let ((lv, lw), (rv, rw)) = (eval_ground_bv(l, d)?, eval_ground_bv(r, d)?);
                (lw == rw).then_some(lv > rv)
            }
            BBinOp::BvUGe => {
                let ((lv, lw), (rv, rw)) = (eval_ground_bv(l, d)?, eval_ground_bv(r, d)?);
                (lw == rw).then_some(lv >= rv)
            }
            _ => None,
        },
        _ => None,
    }
}

fn bv_mask(width: u32) -> Option<u128> {
    if width == 0 || width > 128 {
        return None;
    }
    if width == 128 {
        Some(u128::MAX)
    } else {
        Some((1_u128 << width) - 1)
    }
}

fn eval_ground_bv(expr: &BoogieExpr, depth: usize) -> Option<(u128, u32)> {
    if depth > MAX_EVAL_DEPTH {
        return None;
    }
    let d = depth + 1;
    match expr {
        BoogieExpr::BvLit(val, width) => {
            let mask = bv_mask(*width)?;
            let parsed = val.parse::<u128>().ok()?;
            Some((parsed & mask, *width))
        }
        BoogieExpr::IntToBv(width, inner) => {
            let mask = bv_mask(*width)?;
            let iv = eval_ground_int(inner, d)?;
            let bits = u128::try_from(iv).ok()?;
            Some((bits & mask, *width))
        }
        BoogieExpr::Binary(op, l, r) => {
            let ((lv, lw), (rv, rw)) = (eval_ground_bv(l, d)?, eval_ground_bv(r, d)?);
            if lw != rw {
                return None;
            }
            let mask = bv_mask(lw)?;
            let val = match op {
                BBinOp::BvAdd => lv.wrapping_add(rv) & mask,
                BBinOp::BvSub => lv.wrapping_sub(rv) & mask,
                _ => return None,
            };
            Some((val, lw))
        }
        _ => None,
    }
}

fn eval_ground_int(expr: &BoogieExpr, depth: usize) -> Option<i128> {
    if depth > MAX_EVAL_DEPTH {
        return None;
    }
    let d = depth + 1;
    match expr {
        BoogieExpr::IntLit(s) => s.parse::<i128>().ok(),
        BoogieExpr::BvToInt(inner) => {
            let (val, _) = eval_ground_bv(inner, d)?;
            i128::try_from(val).ok()
        }
        BoogieExpr::Unary(BUnOp::Neg, inner) => eval_ground_int(inner, d)?.checked_neg(),
        BoogieExpr::Binary(op, l, r) => {
            let lv = eval_ground_int(l, d)?;
            let rv = eval_ground_int(r, d)?;
            match op {
                BBinOp::Add => lv.checked_add(rv),
                BBinOp::Sub => lv.checked_sub(rv),
                BBinOp::Mul => lv.checked_mul(rv),
                _ => None,
            }
        }
        _ => None,
    }
}
