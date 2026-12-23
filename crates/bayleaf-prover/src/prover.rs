//! Budgeted pure-Rust refutation prover producing checkable [`ProofCert`]s.

use std::collections::{BTreeMap, HashMap, HashSet};

use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_vc::{PrunedDecls, VcPlan};

use crate::cert::{FactId, ProofCert, ProofStep, Refutation, RefutationEnd};

const MAX_STEPS_PER_VC: usize = 256;
const MAX_SPLITS_PER_VC: usize = 2;
const MAX_SPLIT_DEPTH: usize = 2;
const MAX_INST_PER_AXIOM: usize = 8;
const MAX_EVAL_DEPTH: usize = 64;
const MAX_APPS_PER_FN: usize = 16;

struct Fnv(u64);

impl Fnv {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;

    const fn new() -> Self {
        Self(Self::OFFSET)
    }

    fn write_u8(&mut self, b: u8) {
        self.0 ^= u64::from(b);
        self.0 = self.0.wrapping_mul(Self::PRIME);
    }

    fn write_u64(&mut self, v: u64) {
        for b in v.to_le_bytes() {
            self.write_u8(b);
        }
    }

    fn write_usize(&mut self, v: usize) {
        for b in v.to_le_bytes() {
            self.write_u8(b);
        }
    }

    fn write_str(&mut self, s: &str) {
        self.write_usize(s.len());
        for &b in s.as_bytes() {
            self.write_u8(b);
        }
    }

    fn feed_sort(&mut self, sort: &BoogieSort) {
        match sort {
            BoogieSort::Bool => self.write_u8(1),
            BoogieSort::Int => self.write_u8(2),
            BoogieSort::Char => self.write_u8(3),
            BoogieSort::Real => self.write_u8(4),
            BoogieSort::BitVec(w) => {
                self.write_u8(5);
                self.write_u64(u64::from(*w));
            }
            BoogieSort::Box => self.write_u8(6),
            BoogieSort::LayerType => self.write_u8(7),
            BoogieSort::Seq => self.write_u8(8),
            BoogieSort::Set => self.write_u8(9),
            BoogieSort::MultiSet => self.write_u8(10),
            BoogieSort::Map => self.write_u8(11),
            BoogieSort::Datatype => self.write_u8(12),
            BoogieSort::Handle => self.write_u8(13),
            BoogieSort::Ref => self.write_u8(14),
            BoogieSort::Field => self.write_u8(15),
            BoogieSort::Heap => self.write_u8(16),
            BoogieSort::Named(n) => {
                self.write_u8(17);
                self.write_str(n);
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn feed_expr(&mut self, expr: &BoogieExpr, depth: usize) {
        if depth > MAX_EVAL_DEPTH {
            self.write_u8(0xff);
            return;
        }
        let d = depth + 1;
        match expr {
            BoogieExpr::BoolLit(b) => {
                self.write_u8(1);
                self.write_u8(u8::from(*b));
            }
            BoogieExpr::IntLit(s) => {
                self.write_u8(2);
                self.write_str(s);
            }
            BoogieExpr::RealLit(s) => {
                self.write_u8(3);
                self.write_str(s);
            }
            BoogieExpr::BvLit(v, w) => {
                self.write_u8(4);
                self.write_str(v);
                self.write_u64(u64::from(*w));
            }
            BoogieExpr::Var(n) => {
                self.write_u8(5);
                self.write_str(n);
            }
            BoogieExpr::Unary(op, inner) => {
                self.write_u8(6);
                self.write_u8(unop_tag(*op));
                self.feed_expr(inner, d);
            }
            BoogieExpr::Binary(op, l, r) => {
                self.write_u8(7);
                self.write_u8(binop_tag(*op));
                self.feed_expr(l, d);
                self.feed_expr(r, d);
            }
            BoogieExpr::App(n, args) => {
                self.write_u8(8);
                self.write_str(n);
                self.write_usize(args.len());
                for a in args {
                    self.feed_expr(a, d);
                }
            }
            BoogieExpr::Ite(c, t, e) => {
                self.write_u8(9);
                self.feed_expr(c, d);
                self.feed_expr(t, d);
                self.feed_expr(e, d);
            }
            BoogieExpr::Select(a, i) => {
                self.write_u8(10);
                self.feed_expr(a, d);
                self.feed_expr(i, d);
            }
            BoogieExpr::Store(a, i, v) => {
                self.write_u8(11);
                self.feed_expr(a, d);
                self.feed_expr(i, d);
                self.feed_expr(v, d);
            }
            BoogieExpr::ConstArray(ks, vs, v) => {
                self.write_u8(12);
                self.feed_sort(ks);
                self.feed_sort(vs);
                self.feed_expr(v, d);
            }
            BoogieExpr::BvZeroExtend(k, e) => {
                self.write_u8(13);
                self.write_u64(u64::from(*k));
                self.feed_expr(e, d);
            }
            BoogieExpr::BvExtract(hi, lo, e) => {
                self.write_u8(14);
                self.write_u64(u64::from(*hi));
                self.write_u64(u64::from(*lo));
                self.feed_expr(e, d);
            }
            BoogieExpr::BvToInt(e) => {
                self.write_u8(15);
                self.feed_expr(e, d);
            }
            BoogieExpr::IntToBv(w, e) => {
                self.write_u8(16);
                self.write_u64(u64::from(*w));
                self.feed_expr(e, d);
            }
            BoogieExpr::Let(binds, body) => {
                self.write_u8(17);
                self.write_usize(binds.len());
                for (n, v) in binds {
                    self.write_str(n);
                    self.feed_expr(v, d);
                }
                self.feed_expr(body, d);
            }
            BoogieExpr::Quant {
                is_forall,
                vars,
                triggers,
                weight,
                body,
            } => {
                self.write_u8(18);
                self.write_u8(u8::from(*is_forall));
                self.write_usize(vars.len());
                for (n, s) in vars {
                    self.write_str(n);
                    self.feed_sort(s);
                }
                self.write_usize(triggers.len());
                for tg in triggers {
                    self.write_usize(tg.len());
                    for t in tg {
                        self.feed_expr(t, d);
                    }
                }
                for b in weight.unwrap_or(0).to_le_bytes() {
                    self.write_u8(b);
                }
                self.feed_expr(body, d);
            }
        }
    }
}

const fn unop_tag(op: BUnOp) -> u8 {
    match op {
        BUnOp::Not => 1,
        BUnOp::Neg => 2,
        BUnOp::BvNot => 3,
        BUnOp::BvNeg => 4,
    }
}

const fn binop_tag(op: BBinOp) -> u8 {
    match op {
        BBinOp::Eq => 1,
        BBinOp::Neq => 2,
        BBinOp::Lt => 3,
        BBinOp::Le => 4,
        BBinOp::Gt => 5,
        BBinOp::Ge => 6,
        BBinOp::Add => 7,
        BBinOp::Sub => 8,
        BBinOp::Mul => 9,
        BBinOp::Div => 10,
        BBinOp::Mod => 11,
        BBinOp::RealDiv => 12,
        BBinOp::And => 13,
        BBinOp::Or => 14,
        BBinOp::Implies => 15,
        BBinOp::Equiv => 16,
        BBinOp::BvAnd => 17,
        BBinOp::BvOr => 18,
        BBinOp::BvXor => 19,
        BBinOp::BvAdd => 20,
        BBinOp::BvSub => 21,
        BBinOp::BvMul => 22,
        BBinOp::BvUDiv => 23,
        BBinOp::BvURem => 24,
        BBinOp::BvShl => 25,
        BBinOp::BvLShr => 26,
        BBinOp::BvULt => 27,
        BBinOp::BvULe => 28,
        BBinOp::BvUGt => 29,
        BBinOp::BvUGe => 30,
    }
}

fn hash_expr(expr: &BoogieExpr) -> u64 {
    let mut h = Fnv::new();
    h.feed_expr(expr, 0);
    h.0
}

fn hash_not(expr: &BoogieExpr) -> u64 {
    let mut h = Fnv::new();
    h.write_u8(6);
    h.write_u8(unop_tag(BUnOp::Not));
    h.feed_expr(expr, 1);
    h.0
}

fn hash_bin(op: BBinOp, l: &BoogieExpr, r: &BoogieExpr) -> u64 {
    let mut h = Fnv::new();
    h.write_u8(7);
    h.write_u8(binop_tag(op));
    h.feed_expr(l, 1);
    h.feed_expr(r, 1);
    h.0
}

fn hash_not_bin(op: BBinOp, l: &BoogieExpr, r: &BoogieExpr) -> u64 {
    let mut h = Fnv::new();
    h.write_u8(6);
    h.write_u8(unop_tag(BUnOp::Not));
    h.write_u8(7);
    h.write_u8(binop_tag(op));
    h.feed_expr(l, 2);
    h.feed_expr(r, 2);
    h.0
}

fn is_decomposed_prop(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::Binary(BBinOp::And, _, _) => true,
        BoogieExpr::Unary(BUnOp::Not, inner) => matches!(
            inner.as_ref(),
            BoogieExpr::Unary(BUnOp::Not, _)
                | BoogieExpr::Binary(BBinOp::Or | BBinOp::Implies, _, _)
        ),
        _ => false,
    }
}

fn expr_size_exceeds(expr: &BoogieExpr, limit: usize) -> bool {
    let mut seen = 0_usize;
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        seen += 1;
        if seen > limit {
            return true;
        }
        match cur {
            BoogieExpr::Unary(_, e)
            | BoogieExpr::BvZeroExtend(_, e)
            | BoogieExpr::BvExtract(_, _, e)
            | BoogieExpr::BvToInt(e)
            | BoogieExpr::IntToBv(_, e)
            | BoogieExpr::ConstArray(_, _, e) => stack.push(e),
            BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
                stack.push(l);
                stack.push(r);
            }
            BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
                stack.push(c);
                stack.push(t);
                stack.push(e);
            }
            BoogieExpr::App(_, args) => stack.extend(args.iter()),
            BoogieExpr::Let(binds, body) => {
                stack.extend(binds.iter().map(|(_, v)| v));
                stack.push(body);
            }
            BoogieExpr::Quant { body, .. } => stack.push(body),
            BoogieExpr::BoolLit(_)
            | BoogieExpr::IntLit(_)
            | BoogieExpr::RealLit(_)
            | BoogieExpr::BvLit(_, _)
            | BoogieExpr::Var(_) => {}
        }
    }
    false
}

fn lookup_exact(
    fact_ids: &HashMap<u64, FactId>,
    facts: &[BoogieExpr],
    expr: &BoogieExpr,
) -> Option<FactId> {
    let id = *fact_ids.get(&hash_expr(expr))?;
    (facts[id.0] == *expr).then_some(id)
}

fn lookup_not_exact(
    fact_ids: &HashMap<u64, FactId>,
    facts: &[BoogieExpr],
    inner: &BoogieExpr,
) -> Option<FactId> {
    let id = *fact_ids.get(&hash_not(inner))?;
    matches!(&facts[id.0], BoogieExpr::Unary(BUnOp::Not, x) if x.as_ref() == inner).then_some(id)
}

struct Index<'a> {
    all_decls: &'a [BoogieDecl],
    plan: &'a VcPlan,
    bool_def_idx: HashMap<&'a str, usize>,
    define_funs: HashMap<&'a str, (usize, usize)>, // name -> (decl_idx, arity)
    unique_consts: HashMap<&'a str, (usize, &'a BoogieSort)>,
    simple_axioms: Vec<SimpleAxiom<'a>>,
    axiom_trigger_fns: HashSet<&'a str>,
    int_vars: HashSet<&'a str>,
    int_fns: HashSet<&'a str>,
}

struct SimpleAxiom<'a> {
    decl_idx: usize,
    var_name: Option<&'a str>,
    trigger_fn: Option<&'a str>,
    trigger_arg_is_var: bool,
    trigger_nested_fn: Option<&'a str>,
}

impl<'a> Index<'a> {
    fn build(all_decls: &'a [BoogieDecl], plan: &'a VcPlan, pruned: &PrunedDecls<'a>) -> Self {
        let mut bool_def_idx = HashMap::with_capacity(plan.bool_defs.len());
        for (i, (name, _)) in plan.bool_defs.iter().enumerate() {
            bool_def_idx.insert(name.as_str(), i);
        }
        let mut define_funs = HashMap::new();
        let mut unique_consts = HashMap::new();
        let mut simple_axioms = Vec::new();
        let mut axiom_trigger_fns = HashSet::new();
        let mut int_vars = HashSet::new();
        let mut int_fns = HashSet::new();

        for (name, sort) in &plan.dsa_vars {
            if *sort == BoogieSort::Int {
                int_vars.insert(name.as_str());
            }
        }

        for &idx in &pruned.indices {
            let Some(decl) = all_decls.get(idx) else {
                continue;
            };
            match decl {
                BoogieDecl::Const {
                    name, sort, unique, ..
                } => {
                    if *sort == BoogieSort::Int {
                        int_vars.insert(name.as_str());
                    }
                    if *unique {
                        unique_consts.insert(name.as_str(), (idx, sort));
                    }
                }
                BoogieDecl::Function {
                    name,
                    params,
                    ret,
                    body,
                    ..
                } => {
                    if *ret == BoogieSort::Int {
                        int_fns.insert(name.as_str());
                    }
                    if body.is_some() {
                        define_funs.insert(name.as_str(), (idx, params.len()));
                    }
                }
                BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. } => {
                    if let Some(ax) = classify_axiom(idx, expr) {
                        if let Some(tfn) = ax.trigger_fn {
                            axiom_trigger_fns.insert(tfn);
                        }
                        simple_axioms.push(ax);
                    }
                }
                BoogieDecl::Sort(_) => {}
            }
        }

        Self {
            all_decls,
            plan,
            bool_def_idx,
            define_funs,
            unique_consts,
            simple_axioms,
            axiom_trigger_fns,
            int_vars,
            int_fns,
        }
    }

    fn is_provably_int(&self, expr: &BoogieExpr) -> bool {
        match expr {
            BoogieExpr::IntLit(_) => true,
            BoogieExpr::Var(n) => self.int_vars.contains(n.as_str()),
            BoogieExpr::App(n, args) => {
                (args.is_empty() && self.int_vars.contains(n.as_str()))
                    || self.int_fns.contains(n.as_str())
            }
            BoogieExpr::Unary(BUnOp::Neg, inner) => self.is_provably_int(inner),
            BoogieExpr::Binary(BBinOp::Add | BBinOp::Sub | BBinOp::Mul, l, r) => {
                self.is_provably_int(l) && self.is_provably_int(r)
            }
            _ => false,
        }
    }
}

fn classify_axiom(decl_idx: usize, expr: &BoogieExpr) -> Option<SimpleAxiom<'_>> {
    match expr {
        BoogieExpr::Quant {
            is_forall: true,
            vars,
            triggers,
            ..
        } if vars.len() == 1 => {
            let vname = vars[0].0.as_str();
            let first_pat = triggers
                .first()
                .and_then(|tg| (tg.len() == 1).then(|| &tg[0]))?;
            let BoogieExpr::App(fn_name, args) = first_pat else {
                return None;
            };
            if args.len() != 1 {
                return None;
            }
            match &args[0] {
                BoogieExpr::Var(vn) if vn == vname => Some(SimpleAxiom {
                    decl_idx,
                    var_name: Some(vname),
                    trigger_fn: Some(fn_name.as_str()),
                    trigger_arg_is_var: true,
                    trigger_nested_fn: None,
                }),
                BoogieExpr::App(inner_fn, inner_args)
                    if inner_args.len() == 1
                        && matches!(&inner_args[0], BoogieExpr::Var(vn) if vn == vname) =>
                {
                    Some(SimpleAxiom {
                        decl_idx,
                        var_name: Some(vname),
                        trigger_fn: Some(fn_name.as_str()),
                        trigger_arg_is_var: false,
                        trigger_nested_fn: Some(inner_fn.as_str()),
                    })
                }
                _ => None,
            }
        }
        BoogieExpr::Binary(
            BBinOp::Eq | BBinOp::Le | BBinOp::Lt | BBinOp::Ge | BBinOp::Gt,
            _,
            _,
        ) => Some(SimpleAxiom {
            decl_idx,
            var_name: None,
            trigger_fn: None,
            trigger_arg_is_var: false,
            trigger_nested_fn: None,
        }),
        _ => None,
    }
}

struct Budget {
    steps_used: usize,
    splits_used: usize,
}

impl Budget {
    const fn new() -> Self {
        Self {
            steps_used: 0,
            splits_used: 0,
        }
    }

    fn take_step(&mut self) -> bool {
        if self.steps_used >= MAX_STEPS_PER_VC {
            return false;
        }
        self.steps_used += 1;
        true
    }

    fn take_split(&mut self) -> bool {
        if self.splits_used >= MAX_SPLITS_PER_VC {
            return false;
        }
        self.splits_used += 1;
        true
    }
}

/// Attempt to build an explicit refutation certificate for `plan.goal_formula`.
#[must_use]
pub fn prove_plan(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
) -> Option<ProofCert> {
    if plan.bool_defs.len() > 256 || expr_size_exceeds(&plan.goal_formula, 1_024) {
        return None;
    }
    let idx = Index::build(all_decls, plan, pruned);
    let mut budget = Budget::new();
    let mut base_facts: Vec<BoogieExpr> = Vec::new();
    let mut base_fact_ids: HashMap<u64, FactId> = HashMap::new();
    let mut init_steps: Vec<ProofStep> = Vec::new();

    if !budget.take_step() {
        return None;
    }
    let goal_id = push_fact_raw(
        &mut base_facts,
        &mut base_fact_ids,
        &mut init_steps,
        ProofStep::Goal,
        plan.goal_formula.clone(),
    );
    let _ = goal_id;

    let sub = solve_branch(&idx, &mut budget, &base_facts, &base_fact_ids, 0)?;
    let mut steps = init_steps;
    steps.extend(sub.steps);
    Some(ProofCert {
        root: Refutation {
            steps,
            end: sub.end,
        },
    })
}

fn push_fact_raw(
    facts: &mut Vec<BoogieExpr>,
    ids: &mut HashMap<u64, FactId>,
    steps: &mut Vec<ProofStep>,
    step: ProofStep,
    expr: BoogieExpr,
) -> FactId {
    let id = FactId(facts.len());
    ids.entry(hash_expr(&expr)).or_insert(id);
    facts.push(expr);
    steps.push(step);
    id
}

struct BranchState {
    facts: Vec<BoogieExpr>,
    fact_ids: HashMap<u64, FactId>,
    steps: Vec<ProofStep>,
    bool_def_fact: HashMap<usize, FactId>,
    expanded_defs: HashSet<u64>,
    instantiated: HashSet<(usize, u64)>,
    emitted_unique: HashSet<(usize, usize)>,
    mentioned_unique: Vec<(usize, BoogieSort, String)>,
    seen_unique_names: HashSet<String>,
    emitted_array: HashSet<u64>,
    emitted_eval: HashSet<u64>,
}

impl BranchState {
    fn from_outer(outer_facts: &[BoogieExpr], outer_ids: &HashMap<u64, FactId>) -> Box<Self> {
        Box::new(Self {
            facts: outer_facts.to_vec(),
            fact_ids: outer_ids.clone(),
            steps: Vec::new(),
            bool_def_fact: HashMap::new(),
            expanded_defs: HashSet::new(),
            instantiated: HashSet::new(),
            emitted_unique: HashSet::new(),
            mentioned_unique: Vec::new(),
            seen_unique_names: HashSet::new(),
            emitted_array: HashSet::new(),
            emitted_eval: HashSet::new(),
        })
    }

    fn add(
        &mut self,
        budget: &mut Budget,
        step: ProofStep,
        expr: BoogieExpr,
    ) -> Option<(FactId, bool)> {
        if is_decomposed_prop(&expr) {
            if !budget.take_step() {
                return None;
            }
            let id = FactId(self.facts.len());
            self.facts.push(expr);
            self.steps.push(step);
            return Some((id, true));
        }
        let key = hash_expr(&expr);
        if let Some(&existing) = self.fact_ids.get(&key)
            && self.facts[existing.0] == expr
        {
            return Some((existing, false));
        }
        if !budget.take_step() {
            return None;
        }
        let id = FactId(self.facts.len());
        self.fact_ids.entry(key).or_insert(id);
        self.facts.push(expr);
        self.steps.push(step);
        Some((id, true))
    }
}

fn solve_branch(
    idx: &Index<'_>,
    budget: &mut Budget,
    outer_facts: &[BoogieExpr],
    outer_ids: &HashMap<u64, FactId>,
    depth: usize,
) -> Option<Refutation> {
    if depth > MAX_SPLIT_DEPTH {
        return None;
    }
    let mut state = BranchState::from_outer(outer_facts, outer_ids);

    // Bounded saturation loop.
    let mut cursor = 0_usize;
    let mut theory_cursor = 0_usize;
    let mut rounds = 0_usize;
    while rounds < 3 {
        rounds += 1;
        let mut progressed = false;

        match step_prop_closure(idx, budget, &mut state, &mut cursor) {
            StepOutcome::Refuted(end) => {
                return Some(Refutation {
                    steps: state.steps,
                    end,
                });
            }
            StepOutcome::Continue(p) => progressed |= p,
            StepOutcome::Abort => return None,
        }
        let next_theory_cursor = state.facts.len();
        if theory_cursor < next_theory_cursor {
            progressed |= step_define_fun_expand(idx, budget, &mut state, theory_cursor)?;
            progressed |= step_unique_distinct(idx, budget, &mut state, theory_cursor)?;
            progressed |= step_array_rules(budget, &mut state, theory_cursor)?;
            progressed |= step_axiom_inst(idx, budget, &mut state, theory_cursor)?;
            theory_cursor = next_theory_cursor;
        }
        progressed |= step_eq_rewrites(idx, budget, &mut state)?;

        // 6. EUF equality-graph contradiction check (with explicit proof steps).
        if let Some(end) = try_euf_contradiction(
            &mut state.facts,
            &mut state.fact_ids,
            &mut state.steps,
            budget,
        ) {
            return Some(Refutation {
                steps: state.steps,
                end,
            });
        }

        // 7. LIA Farkas contradiction check.
        if let Some(terms) = find_farkas_contradiction(idx, &state.facts) {
            return Some(Refutation {
                steps: state.steps,
                end: RefutationEnd::FarkasLia { terms },
            });
        }

        if cursor >= state.facts.len() && !progressed {
            break;
        }
    }

    // 8. Bounded case split on top-level/pending disjunctions (e.g. multi-flag goal).
    if depth < MAX_SPLIT_DEPTH {
        let disj = state.facts.iter().enumerate().find_map(|(fi, f)| {
            if let BoogieExpr::Binary(BBinOp::Or, l, r) = f
                && lookup_exact(&state.fact_ids, &state.facts, l).is_none()
                && lookup_exact(&state.fact_ids, &state.facts, r).is_none()
            {
                Some((FactId(fi), (**l).clone(), (**r).clone()))
            } else {
                None
            }
        });
        if let Some((disj_id, lhs, rhs)) = disj {
            if !budget.take_split() {
                return None;
            }
            let left = solve_split_child(idx, budget, &state, lhs, depth + 1)?;
            let right = solve_split_child(idx, budget, &state, rhs, depth + 1)?;
            return Some(Refutation {
                steps: state.steps,
                end: RefutationEnd::OrSplit {
                    disj: disj_id,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            });
        }
    }

    None
}

fn solve_split_child(
    idx: &Index<'_>,
    budget: &mut Budget,
    parent: &BranchState,
    branch_fact: BoogieExpr,
    depth: usize,
) -> Option<Refutation> {
    let mut facts = parent.facts.clone();
    let mut ids = parent.fact_ids.clone();
    let id = FactId(facts.len());
    ids.entry(hash_expr(&branch_fact)).or_insert(id);
    facts.push(branch_fact);
    solve_branch(idx, budget, &facts, &ids, depth)
}

enum StepOutcome {
    Continue(bool),
    Refuted(RefutationEnd),
    Abort,
}

#[allow(clippy::too_many_lines)]
fn step_prop_closure(
    idx: &Index<'_>,
    budget: &mut Budget,
    state: &mut BranchState,
    cursor: &mut usize,
) -> StepOutcome {
    let mut progressed = false;
    while *cursor < state.facts.len() {
        let cur_id = FactId(*cursor);
        let cur = state.facts[*cursor].clone();
        *cursor += 1;

        if !is_decomposed_prop(&cur)
            && let Some(end) = check_immediate_end(&cur, cur_id, &state.fact_ids, &state.facts)
        {
            return StepOutcome::Refuted(end);
        }

        // Unfold positive / negative bool_defs.
        if let BoogieExpr::Var(ref name) = cur
            && let Some(&def_idx) = idx.bool_def_idx.get(name.as_str())
        {
            if expr_size_exceeds(&idx.plan.bool_defs[def_idx].1, 512) {
                return StepOutcome::Abort;
            }
            let Some(def_id) = ensure_bool_def(
                idx,
                def_idx,
                &mut state.bool_def_fact,
                budget,
                &mut state.facts,
                &mut state.fact_ids,
                &mut state.steps,
            ) else {
                return StepOutcome::Abort;
            };
            let rhs = idx.plan.bool_defs[def_idx].1.clone();
            let Some((_, added)) = state.add(
                budget,
                ProofStep::ExpandBoolDef {
                    pos: cur_id,
                    def: def_id,
                },
                rhs,
            ) else {
                return StepOutcome::Abort;
            };
            progressed |= added;
        } else if let BoogieExpr::Unary(BUnOp::Not, ref inner) = cur
            && let BoogieExpr::Var(ref name) = **inner
            && let Some(&def_idx) = idx.bool_def_idx.get(name.as_str())
        {
            if expr_size_exceeds(&idx.plan.bool_defs[def_idx].1, 512) {
                return StepOutcome::Abort;
            }
            let Some(def_id) = ensure_bool_def(
                idx,
                def_idx,
                &mut state.bool_def_fact,
                budget,
                &mut state.facts,
                &mut state.fact_ids,
                &mut state.steps,
            ) else {
                return StepOutcome::Abort;
            };
            let rhs = idx.plan.bool_defs[def_idx].1.clone();
            let Some((_, added)) = state.add(
                budget,
                ProofStep::ExpandBoolDefNeg {
                    neg: cur_id,
                    def: def_id,
                },
                BoogieExpr::not(rhs),
            ) else {
                return StepOutcome::Abort;
            };
            progressed |= added;
        }

        let Some(p) = apply_prop_rule(budget, state, cur_id, &cur) else {
            return StepOutcome::Abort;
        };
        progressed |= p;

        // Ground boolean evaluation of closed subexpressions.
        // Only emit when evaluating to `false` (emitting `cur == true` adds no
        // contradiction and would self-feed `Eq(Eq(..., true), true)`).
        if !matches!(cur, BoogieExpr::BoolLit(_))
            && !is_decomposed_prop(&cur)
            && !expr_size_exceeds(&cur, 32)
            && eval_if_ground_bool(&cur, 0) == Some(false)
        {
            let ekey = hash_expr(&cur);
            if state.emitted_eval.insert(ekey) {
                let eq_expr = BoogieExpr::bin(BBinOp::Eq, cur.clone(), BoogieExpr::BoolLit(false));
                let Some((eq_id, added)) = state.add(budget, ProofStep::BoolEval(cur), eq_expr)
                else {
                    return StepOutcome::Abort;
                };
                progressed |= added;
                let Some((_, a2)) = state.add(
                    budget,
                    ProofStep::SubstFact {
                        fact: cur_id,
                        eq: eq_id,
                    },
                    BoogieExpr::BoolLit(false),
                ) else {
                    return StepOutcome::Abort;
                };
                progressed |= a2;
                if let Some(fid) =
                    lookup_exact(&state.fact_ids, &state.facts, &BoogieExpr::BoolLit(false))
                {
                    return StepOutcome::Refuted(RefutationEnd::FalseFact(fid));
                }
            }
        }
    }
    StepOutcome::Continue(progressed)
}

#[allow(clippy::too_many_lines)]
fn apply_prop_rule(
    budget: &mut Budget,
    state: &mut BranchState,
    cur_id: FactId,
    cur: &BoogieExpr,
) -> Option<bool> {
    let mut progressed = false;
    match cur {
        BoogieExpr::Binary(BBinOp::And, l, r) => {
            progressed |= state
                .add(budget, ProofStep::AndElimLeft(cur_id), (**l).clone())?
                .1;
            progressed |= state
                .add(budget, ProofStep::AndElimRight(cur_id), (**r).clone())?
                .1;
        }
        BoogieExpr::Unary(BUnOp::Not, inner) => match inner.as_ref() {
            BoogieExpr::Unary(BUnOp::Not, inner2) => {
                progressed |= state
                    .add(budget, ProofStep::NotNotElim(cur_id), (**inner2).clone())?
                    .1;
            }
            BoogieExpr::Binary(BBinOp::Or, l, r) => {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::DeMorganNotOrLeft(cur_id),
                        BoogieExpr::not((**l).clone()),
                    )?
                    .1;
                progressed |= state
                    .add(
                        budget,
                        ProofStep::DeMorganNotOrRight(cur_id),
                        BoogieExpr::not((**r).clone()),
                    )?
                    .1;
            }
            BoogieExpr::Binary(BBinOp::Implies, l, r) => {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::DeMorganNotImpliesLeft(cur_id),
                        (**l).clone(),
                    )?
                    .1;
                progressed |= state
                    .add(
                        budget,
                        ProofStep::DeMorganNotImpliesRight(cur_id),
                        BoogieExpr::not((**r).clone()),
                    )?
                    .1;
            }
            _ => {}
        },
        BoogieExpr::Binary(BBinOp::Implies, l, r) => {
            if let Some(lid) = lookup_exact(&state.fact_ids, &state.facts, l) {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::ImpliesElim {
                            imp: cur_id,
                            lhs: lid,
                        },
                        (**r).clone(),
                    )?
                    .1;
            }
        }
        BoogieExpr::Binary(BBinOp::Or, l, r) => {
            if let Some(nl_id) = find_negation(&state.fact_ids, &state.facts, l) {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::OrUnitRight {
                            disj: cur_id,
                            not_lhs: nl_id,
                        },
                        (**r).clone(),
                    )?
                    .1;
            } else if let Some(nr_id) = find_negation(&state.fact_ids, &state.facts, r) {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::OrUnitLeft {
                            disj: cur_id,
                            not_rhs: nr_id,
                        },
                        (**l).clone(),
                    )?
                    .1;
            }
        }
        BoogieExpr::Binary(BBinOp::Eq | BBinOp::Equiv, l, r) => {
            if let Some(lid) = lookup_exact(&state.fact_ids, &state.facts, l) {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::EquivElim {
                            eq: cur_id,
                            lhs: lid,
                        },
                        (**r).clone(),
                    )?
                    .1;
            }
            if let Some(rid) = lookup_exact(&state.fact_ids, &state.facts, r) {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::EquivElimRev {
                            eq: cur_id,
                            rhs: rid,
                        },
                        (**l).clone(),
                    )?
                    .1;
            }
            if let Some(nl_id) = find_negation(&state.fact_ids, &state.facts, l) {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::EquivElimNeg {
                            eq: cur_id,
                            not_lhs: nl_id,
                        },
                        BoogieExpr::not((**r).clone()),
                    )?
                    .1;
            }
            if let Some(nr_id) = find_negation(&state.fact_ids, &state.facts, r) {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::EquivElimNegRev {
                            eq: cur_id,
                            not_rhs: nr_id,
                        },
                        BoogieExpr::not((**l).clone()),
                    )?
                    .1;
            }
        }
        _ => {}
    }
    Some(progressed)
}

fn step_define_fun_expand(
    idx: &Index<'_>,
    budget: &mut Budget,
    state: &mut BranchState,
    start: usize,
) -> Option<bool> {
    if idx.define_funs.is_empty() {
        return Some(false);
    }
    let mut progressed = false;
    let mut def_apps: Vec<(FactId, usize, Vec<BoogieExpr>)> = Vec::new();
    for (offset, f) in state.facts[start..].iter().enumerate() {
        if !is_decomposed_prop(f) {
            collect_define_fun_apps(f, FactId(start + offset), idx, &mut def_apps);
        }
    }
    for (fid, decl_idx, args) in def_apps {
        let BoogieDecl::Function {
            name,
            params,
            body: Some(body),
            ..
        } = &idx.all_decls[decl_idx]
        else {
            continue;
        };
        let lhs = if args.is_empty() {
            BoogieExpr::Var(name.clone())
        } else {
            BoogieExpr::App(name.clone(), args.clone())
        };
        let dkey = hash_expr(&lhs);
        if !state.expanded_defs.insert(dkey) {
            continue;
        }
        let subst: HashMap<&str, &BoogieExpr> = params
            .iter()
            .zip(args.iter())
            .map(|((p, _), a)| (p.as_str(), a))
            .collect();
        if let Some(rhs) = subst_simple(body, &subst) {
            let eq_expr = BoogieExpr::bin(BBinOp::Eq, lhs, rhs);
            let (eq_id, added) = state.add(
                budget,
                ProofStep::DefineFunExpand { decl_idx, args },
                eq_expr,
            )?;
            progressed |= added;
            let cur_fact = state.facts[fid.0].clone();
            if let Some((nl, nr)) = as_eq_parts(&state.facts[eq_id.0]) {
                let rewritten = replace_sub(&cur_fact, nl, nr);
                if rewritten != cur_fact {
                    progressed |= state
                        .add(
                            budget,
                            ProofStep::SubstFact {
                                fact: fid,
                                eq: eq_id,
                            },
                            rewritten,
                        )?
                        .1;
                }
            }
        }
    }
    Some(progressed)
}

fn step_unique_distinct(
    idx: &Index<'_>,
    budget: &mut Budget,
    state: &mut BranchState,
    start: usize,
) -> Option<bool> {
    if idx.unique_consts.is_empty() {
        return Some(false);
    }
    let mut progressed = false;
    let before = state.mentioned_unique.len();
    for f in &state.facts[start..] {
        if !is_decomposed_prop(f) {
            collect_unique_consts_owned(
                f,
                idx,
                &mut state.seen_unique_names,
                &mut state.mentioned_unique,
            );
        }
    }
    if state.mentioned_unique.len() == before {
        return Some(false);
    }
    state.mentioned_unique.sort_unstable_by_key(|(d, _, _)| *d);
    let len = state.mentioned_unique.len();
    for i in 0..len {
        for j in (i + 1)..len {
            let (d1, ref s1, ref n1) = state.mentioned_unique[i];
            let (d2, ref s2, ref n2) = state.mentioned_unique[j];
            if s1 == s2 && state.emitted_unique.insert((d1, d2)) {
                let neq = BoogieExpr::bin(
                    BBinOp::Neq,
                    BoogieExpr::Var(n1.clone()),
                    BoogieExpr::Var(n2.clone()),
                );
                progressed |= state
                    .add(
                        budget,
                        ProofStep::UniqueDistinct {
                            left_decl: d1,
                            right_decl: d2,
                        },
                        neq,
                    )?
                    .1;
            }
        }
    }
    Some(progressed)
}

fn rewrite_fact_with_eq(
    budget: &mut Budget,
    state: &mut BranchState,
    fid: FactId,
    eq_id: FactId,
) -> Option<bool> {
    let target = state.facts[fid.0].clone();
    if let Some((nl, nr)) = as_eq_parts(&state.facts[eq_id.0]) {
        let rw = replace_sub(&target, nl, nr);
        if rw != target {
            return Some(
                state
                    .add(
                        budget,
                        ProofStep::SubstFact {
                            fact: fid,
                            eq: eq_id,
                        },
                        rw,
                    )?
                    .1,
            );
        }
    }
    Some(false)
}

fn step_array_rules(budget: &mut Budget, state: &mut BranchState, start: usize) -> Option<bool> {
    let mut progressed = false;
    let mut array_selects: Vec<(FactId, BoogieExpr, BoogieExpr)> = Vec::new();
    for (offset, f) in state.facts[start..].iter().enumerate() {
        if !is_decomposed_prop(f) {
            collect_selects(f, FactId(start + offset), &mut array_selects);
        }
    }
    for (fid, arr, idx_expr) in array_selects {
        match arr {
            BoogieExpr::Store(inner_a, write_i, write_v) => {
                if *write_i == idx_expr {
                    let lhs = BoogieExpr::Select(
                        Box::new(BoogieExpr::Store(inner_a, write_i, write_v.clone())),
                        Box::new(idx_expr),
                    );
                    let key = hash_expr(&lhs);
                    if state.emitted_array.insert(key) {
                        let eq_e = BoogieExpr::bin(BBinOp::Eq, lhs.clone(), (*write_v).clone());
                        let BoogieExpr::Select(store_box, _) = lhs else {
                            continue;
                        };
                        let BoogieExpr::Store(a_box, i_box, v_box) = *store_box else {
                            continue;
                        };
                        let (eq_id, added) = state.add(
                            budget,
                            ProofStep::SelectStoreSame {
                                arr: *a_box,
                                idx: *i_box,
                                val: *v_box,
                            },
                            eq_e,
                        )?;
                        progressed |= added;
                        progressed |= rewrite_fact_with_eq(budget, state, fid, eq_id)?;
                    }
                } else if let Some(neq_id) =
                    find_neq_fact(&state.fact_ids, &state.facts, &write_i, &idx_expr)
                {
                    let (ni, nj) =
                        as_neq_parts(&state.facts[neq_id.0]).unwrap_or((&*write_i, &idx_expr));
                    if *ni == *write_i && *nj == idx_expr {
                        let lhs = BoogieExpr::Select(
                            Box::new(BoogieExpr::Store(inner_a.clone(), write_i, write_v.clone())),
                            Box::new(idx_expr.clone()),
                        );
                        let key = hash_expr(&lhs);
                        if state.emitted_array.insert(key) {
                            let rhs = BoogieExpr::Select(inner_a.clone(), Box::new(idx_expr));
                            let eq_e = BoogieExpr::bin(BBinOp::Eq, lhs, rhs);
                            let (eq_id, added) = state.add(
                                budget,
                                ProofStep::SelectStoreDiff {
                                    arr: *inner_a,
                                    val: *write_v,
                                    neq: neq_id,
                                },
                                eq_e,
                            )?;
                            progressed |= added;
                            progressed |= rewrite_fact_with_eq(budget, state, fid, eq_id)?;
                        }
                    }
                }
            }
            BoogieExpr::ConstArray(ks, vs, val) => {
                let lhs = BoogieExpr::Select(
                    Box::new(BoogieExpr::ConstArray(ks.clone(), vs.clone(), val.clone())),
                    Box::new(idx_expr.clone()),
                );
                let key = hash_expr(&lhs);
                if state.emitted_array.insert(key) {
                    let eq_e = BoogieExpr::bin(BBinOp::Eq, lhs, (*val).clone());
                    let (eq_id, added) = state.add(
                        budget,
                        ProofStep::SelectConstArray {
                            idx_sort: ks,
                            val_sort: vs,
                            val: *val,
                            idx: idx_expr,
                        },
                        eq_e,
                    )?;
                    progressed |= added;
                    progressed |= rewrite_fact_with_eq(budget, state, fid, eq_id)?;
                }
            }
            _ => {}
        }
    }
    Some(progressed)
}

fn step_axiom_inst(
    idx: &Index<'_>,
    budget: &mut Budget,
    state: &mut BranchState,
    start: usize,
) -> Option<bool> {
    if idx.simple_axioms.is_empty() {
        return Some(false);
    }
    let mut progressed = false;
    let mut all_apps: Vec<(String, Vec<BoogieExpr>)> = Vec::new();
    if !idx.axiom_trigger_fns.is_empty() {
        for f in &state.facts[start..] {
            if !is_decomposed_prop(f) {
                collect_apps_filtered(f, &idx.axiom_trigger_fns, &mut all_apps);
            }
        }
    }
    for ax in &idx.simple_axioms {
        if let Some(vname) = ax.var_name
            && let Some(tfn) = ax.trigger_fn
        {
            let mut count = 0_usize;
            for (name, args) in &all_apps {
                if count >= MAX_INST_PER_AXIOM {
                    break;
                }
                if name != tfn || args.len() != 1 {
                    continue;
                }
                let candidate = if ax.trigger_arg_is_var {
                    Some(&args[0])
                } else if let (Some(inner_fn), BoogieExpr::App(an, aargs)) =
                    (ax.trigger_nested_fn, &args[0])
                    && an == inner_fn
                    && aargs.len() == 1
                {
                    Some(&aargs[0])
                } else {
                    None
                };
                let Some(val) = candidate else {
                    continue;
                };
                let ikey = (ax.decl_idx, hash_expr(val));
                if !state.instantiated.insert(ikey) {
                    continue;
                }
                let (BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. }) =
                    &idx.all_decls[ax.decl_idx]
                else {
                    continue;
                };
                let BoogieExpr::Quant { body, .. } = expr else {
                    continue;
                };
                let mut map = HashMap::new();
                map.insert(vname, val);
                if let Some(inst) = subst_simple(body, &map) {
                    count += 1;
                    progressed |= state
                        .add(
                            budget,
                            ProofStep::AxiomInst {
                                decl_idx: ax.decl_idx,
                                subst: vec![(vname.to_owned(), val.clone())],
                            },
                            inst,
                        )?
                        .1;
                }
            }
        } else {
            let ikey = (ax.decl_idx, 0);
            if !state.instantiated.insert(ikey) {
                continue;
            }
            let (BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. }) =
                &idx.all_decls[ax.decl_idx]
            else {
                continue;
            };
            progressed |= state
                .add(
                    budget,
                    ProofStep::AxiomInst {
                        decl_idx: ax.decl_idx,
                        subst: Vec::new(),
                    },
                    expr.clone(),
                )?
                .1;
        }
    }
    Some(progressed)
}

fn step_eq_rewrites(idx: &Index<'_>, budget: &mut Budget, state: &mut BranchState) -> Option<bool> {
    if state.facts.len() > 128 {
        return Some(false);
    }
    let mut progressed = false;
    let mut eq_rewrites: Vec<(FactId, BoogieExpr, BoogieExpr)> = Vec::new();
    for (fi, f) in state.facts.iter().enumerate() {
        if eq_rewrites.len() >= 16 {
            break;
        }
        if is_decomposed_prop(f) {
            continue;
        }
        if let BoogieExpr::Binary(BBinOp::Eq, l, r) = f {
            match (l.as_ref(), r.as_ref()) {
                (BoogieExpr::App(name, _), _)
                    if matches!(
                        name.as_str(),
                        "LitInt" | "LitBool" | "LitReal" | "LitSet" | "LitSeq"
                    ) || name.starts_with("Unbox_")
                        || name.starts_with("Box_") =>
                {
                    if !expr_contains_sub(r, l) && expr_size(r) < expr_size(l) && expr_size(r) <= 64
                    {
                        eq_rewrites.push((FactId(fi), (**l).clone(), (**r).clone()));
                    }
                }
                (BoogieExpr::Var(v), _)
                    if !idx.bool_def_idx.contains_key(v.as_str())
                        && !matches!(r.as_ref(), BoogieExpr::Var(_))
                        && !expr_contains_sub(r, l)
                        && expr_size(r) <= 64 =>
                {
                    eq_rewrites.push((FactId(fi), (**l).clone(), (**r).clone()));
                }
                _ => {}
            }
        }
    }
    let cur_fact_count = state.facts.len();
    for (eq_id, lhs, rhs) in eq_rewrites {
        for fi in 0..cur_fact_count {
            if fi == eq_id.0 {
                continue;
            }
            let target = &state.facts[fi];
            if is_decomposed_prop(target) || !is_ineq_or_not_ineq(target) || expr_size(target) > 128
            {
                continue;
            }
            let rw = replace_sub(target, &lhs, &rhs);
            if rw != *target {
                progressed |= state
                    .add(
                        budget,
                        ProofStep::SubstFact {
                            fact: FactId(fi),
                            eq: eq_id,
                        },
                        rw,
                    )?
                    .1;
            }
        }
    }
    Some(progressed)
}

fn ensure_bool_def(
    idx: &Index<'_>,
    def_idx: usize,
    bool_def_fact: &mut HashMap<usize, FactId>,
    budget: &mut Budget,
    facts: &mut Vec<BoogieExpr>,
    fact_ids: &mut HashMap<u64, FactId>,
    steps: &mut Vec<ProofStep>,
) -> Option<FactId> {
    if let Some(&fid) = bool_def_fact.get(&def_idx) {
        return Some(fid);
    }
    if !budget.take_step() {
        return None;
    }
    let (name, expr) = &idx.plan.bool_defs[def_idx];
    let eq = BoogieExpr::bin(BBinOp::Eq, BoogieExpr::Var(name.clone()), expr.clone());
    let fid = push_fact_raw(facts, fact_ids, steps, ProofStep::BoolDef { def_idx }, eq);
    bool_def_fact.insert(def_idx, fid);
    Some(fid)
}

fn check_immediate_end(
    fact: &BoogieExpr,
    id: FactId,
    fact_ids: &HashMap<u64, FactId>,
    facts: &[BoogieExpr],
) -> Option<RefutationEnd> {
    if matches!(fact, BoogieExpr::BoolLit(false)) {
        return Some(RefutationEnd::FalseFact(id));
    }
    if let BoogieExpr::Unary(BUnOp::Not, inner) = fact {
        if matches!(inner.as_ref(), BoogieExpr::BoolLit(true)) {
            return Some(RefutationEnd::NotTrueFact(id));
        }
        if let BoogieExpr::Binary(BBinOp::Eq | BBinOp::Equiv, l, r) = inner.as_ref()
            && l == r
        {
            return Some(RefutationEnd::NotEqRefl(id));
        }
        if let Some(pos_id) = lookup_exact(fact_ids, facts, inner) {
            return Some(RefutationEnd::Contradiction {
                pos: pos_id,
                neg: id,
            });
        }
    } else if let BoogieExpr::Binary(BBinOp::Neq, l, r) = fact
        && l == r
    {
        return Some(RefutationEnd::DistinctRefl(id));
    } else if let Some(neg_id) = lookup_not_exact(fact_ids, facts, fact) {
        return Some(RefutationEnd::Contradiction {
            pos: id,
            neg: neg_id,
        });
    }
    None
}

fn find_negation(
    fact_ids: &HashMap<u64, FactId>,
    facts: &[BoogieExpr],
    expr: &BoogieExpr,
) -> Option<FactId> {
    if let Some(id) = lookup_not_exact(fact_ids, facts, expr) {
        return Some(id);
    }
    if let BoogieExpr::Unary(BUnOp::Not, inner) = expr {
        return lookup_exact(fact_ids, facts, inner);
    }
    None
}

fn find_neq_fact(
    fact_ids: &HashMap<u64, FactId>,
    facts: &[BoogieExpr],
    a: &BoogieExpr,
    b: &BoogieExpr,
) -> Option<FactId> {
    if let Some(&id) = fact_ids.get(&hash_bin(BBinOp::Neq, a, b))
        && matches!(&facts[id.0], BoogieExpr::Binary(BBinOp::Neq, l, r) if l.as_ref() == a && r.as_ref() == b)
    {
        return Some(id);
    }
    if let Some(&id) = fact_ids.get(&hash_not_bin(BBinOp::Eq, a, b))
        && matches!(&facts[id.0], BoogieExpr::Unary(BUnOp::Not, inner) if matches!(inner.as_ref(), BoogieExpr::Binary(BBinOp::Eq, l, r) if l.as_ref() == a && r.as_ref() == b))
    {
        return Some(id);
    }
    None
}

fn as_eq_parts(expr: &BoogieExpr) -> Option<(&BoogieExpr, &BoogieExpr)> {
    match expr {
        BoogieExpr::Binary(BBinOp::Eq | BBinOp::Equiv, l, r) => Some((l, r)),
        _ => None,
    }
}

fn as_neq_parts(expr: &BoogieExpr) -> Option<(&BoogieExpr, &BoogieExpr)> {
    match expr {
        BoogieExpr::Binary(BBinOp::Neq, l, r) => Some((l, r)),
        BoogieExpr::Unary(BUnOp::Not, inner) => as_eq_parts(inner),
        _ => None,
    }
}

/// Exact proof-replaying EUF contradiction checker (with one-step congruence closure).
#[allow(clippy::too_many_lines)]
fn try_euf_contradiction(
    facts: &mut Vec<BoogieExpr>,
    fact_ids: &mut HashMap<u64, FactId>,
    steps: &mut Vec<ProofStep>,
    budget: &mut Budget,
) -> Option<RefutationEnd> {
    let mut adj: HashMap<u64, Vec<(u64, BoogieExpr, FactId, bool)>> = HashMap::new();
    let mut neqs: Vec<(FactId, BoogieExpr, BoogieExpr, bool)> = Vec::new();

    for (fi, f) in facts.iter().enumerate() {
        if is_decomposed_prop(f) {
            continue;
        }
        match f {
            BoogieExpr::Binary(BBinOp::Eq, l, r) => {
                let lk = hash_expr(l);
                let rk = hash_expr(r);
                adj.entry(lk)
                    .or_default()
                    .push((rk, (**r).clone(), FactId(fi), false));
                adj.entry(rk)
                    .or_default()
                    .push((lk, (**l).clone(), FactId(fi), true));
            }
            BoogieExpr::Binary(BBinOp::Neq, l, r) => {
                neqs.push((FactId(fi), (**l).clone(), (**r).clone(), true));
            }
            BoogieExpr::Unary(BUnOp::Not, inner) => {
                if let BoogieExpr::Binary(BBinOp::Eq, l, r) = inner.as_ref() {
                    neqs.push((FactId(fi), (**l).clone(), (**r).clone(), false));
                }
            }
            _ => {}
        }
    }
    if neqs.is_empty() || adj.is_empty() {
        return None;
    }

    // Only collect apps after confirming both equalities and disequalities exist.
    let mut apps: Vec<(String, Vec<BoogieExpr>)> = Vec::new();
    for f in facts.iter() {
        if !is_decomposed_prop(f) {
            collect_apps(f, &mut apps);
        }
    }

    // Small fixed-point congruence closure adding derived equalities directly into facts/steps.
    let mut by_fn: HashMap<String, Vec<Vec<BoogieExpr>>> = HashMap::new();
    let mut seen_app_keys: HashSet<u64> = HashSet::new();
    for (name, args) in apps {
        if args.is_empty() {
            continue;
        }
        let app_key = {
            let mut h = Fnv::new();
            h.write_u8(8);
            h.write_str(&name);
            h.write_usize(args.len());
            for a in &args {
                h.feed_expr(a, 1);
            }
            h.0
        };
        if seen_app_keys.insert(app_key) {
            let list = by_fn.entry(name).or_default();
            if list.len() < MAX_APPS_PER_FN {
                list.push(args);
            }
        }
    }
    for (func, arg_lists) in &by_fn {
        for i in 0..arg_lists.len() {
            for j in (i + 1)..arg_lists.len() {
                let a = &arg_lists[i];
                let b = &arg_lists[j];
                if a.len() != b.len() {
                    continue;
                }
                let lhs_app = BoogieExpr::App(func.clone(), a.clone());
                let rhs_app = BoogieExpr::App(func.clone(), b.clone());
                let lk = hash_expr(&lhs_app);
                let rk = hash_expr(&rhs_app);
                if adj.contains_key(&lk)
                    && adj.contains_key(&rk)
                    && bfs_eq_path(&adj, lk, rk).is_some()
                {
                    continue;
                }
                let mut all_eq = true;
                let mut eq_fids = Vec::with_capacity(a.len());
                for (ea, eb) in a.iter().zip(b.iter()) {
                    let ek_a = hash_expr(ea);
                    let ek_b = hash_expr(eb);
                    if ek_a == ek_b && ea == eb {
                        let rid = emit_step(
                            facts,
                            fact_ids,
                            steps,
                            budget,
                            ProofStep::Refl(ea.clone()),
                            BoogieExpr::bin(BBinOp::Eq, ea.clone(), ea.clone()),
                        )?;
                        eq_fids.push(rid);
                    } else if adj.contains_key(&ek_a)
                        && adj.contains_key(&ek_b)
                        && let Some(path) = bfs_eq_path(&adj, ek_a, ek_b)
                    {
                        let Some(eid) = replay_eq_path(ea, path, facts, fact_ids, steps, budget)
                        else {
                            all_eq = false;
                            break;
                        };
                        eq_fids.push(eid);
                    } else {
                        all_eq = false;
                        break;
                    }
                }
                if all_eq {
                    let eq_expr = BoogieExpr::bin(BBinOp::Eq, lhs_app.clone(), rhs_app.clone());
                    let cid = emit_step(
                        facts,
                        fact_ids,
                        steps,
                        budget,
                        ProofStep::Congruence {
                            func: func.clone(),
                            eqs: eq_fids,
                        },
                        eq_expr,
                    )?;
                    adj.entry(lk).or_default().push((rk, rhs_app, cid, false));
                    adj.entry(rk).or_default().push((lk, lhs_app, cid, true));
                }
            }
        }
    }

    for (neq_id, lhs, rhs, is_distinct) in neqs {
        let lk = hash_expr(&lhs);
        let rk = hash_expr(&rhs);
        if lk == rk && lhs == rhs {
            if is_distinct {
                return Some(RefutationEnd::DistinctRefl(neq_id));
            }
            return Some(RefutationEnd::NotEqRefl(neq_id));
        }
        if !adj.contains_key(&lk) || !adj.contains_key(&rk) {
            continue;
        }
        if let Some(path) = bfs_eq_path(&adj, lk, rk) {
            let eq_id = replay_eq_path(&lhs, path, facts, fact_ids, steps, budget)?;
            if is_distinct {
                let neq_expr = facts[neq_id.0].clone();
                let target_rw = replace_sub(&neq_expr, &lhs, &rhs);
                let expected_rw = BoogieExpr::bin(BBinOp::Neq, rhs.clone(), rhs);
                if target_rw == expected_rw {
                    let rewritten = emit_step(
                        facts,
                        fact_ids,
                        steps,
                        budget,
                        ProofStep::SubstFact {
                            fact: neq_id,
                            eq: eq_id,
                        },
                        expected_rw,
                    )?;
                    return Some(RefutationEnd::DistinctRefl(rewritten));
                }
                continue;
            }
            return Some(RefutationEnd::Contradiction {
                pos: eq_id,
                neg: neq_id,
            });
        }
    }
    None
}

fn emit_step(
    facts: &mut Vec<BoogieExpr>,
    fact_ids: &mut HashMap<u64, FactId>,
    steps: &mut Vec<ProofStep>,
    budget: &mut Budget,
    step: ProofStep,
    expr: BoogieExpr,
) -> Option<FactId> {
    let key = hash_expr(&expr);
    if let Some(&existing) = fact_ids.get(&key)
        && facts[existing.0] == expr
    {
        return Some(existing);
    }
    if !budget.take_step() {
        return None;
    }
    let id = FactId(facts.len());
    fact_ids.entry(key).or_insert(id);
    facts.push(expr);
    steps.push(step);
    Some(id)
}

fn replay_eq_path(
    start_expr: &BoogieExpr,
    path: Vec<(BoogieExpr, FactId, bool)>,
    facts: &mut Vec<BoogieExpr>,
    fact_ids: &mut HashMap<u64, FactId>,
    steps: &mut Vec<ProofStep>,
    budget: &mut Budget,
) -> Option<FactId> {
    let mut cur_id: Option<FactId> = None;
    let mut cur_expr = start_expr.clone();
    for (next_expr, edge_fid, flip) in path {
        let step_eq = if flip {
            let sym_expr = BoogieExpr::bin(BBinOp::Eq, cur_expr.clone(), next_expr.clone());
            emit_step(
                facts,
                fact_ids,
                steps,
                budget,
                ProofStep::Sym(edge_fid),
                sym_expr,
            )?
        } else {
            edge_fid
        };
        cur_id = match cur_id {
            None => Some(step_eq),
            Some(prev) => {
                let trans_expr = BoogieExpr::bin(BBinOp::Eq, start_expr.clone(), next_expr.clone());
                Some(emit_step(
                    facts,
                    fact_ids,
                    steps,
                    budget,
                    ProofStep::Trans {
                        left: prev,
                        right: step_eq,
                    },
                    trans_expr,
                )?)
            }
        };
        cur_expr = next_expr;
    }
    cur_id
}

fn bfs_eq_path(
    adj: &HashMap<u64, Vec<(u64, BoogieExpr, FactId, bool)>>,
    start: u64,
    goal: u64,
) -> Option<Vec<(BoogieExpr, FactId, bool)>> {
    if start == goal {
        return Some(Vec::new());
    }
    let mut visited: HashSet<u64> = HashSet::new();
    let mut parent: HashMap<u64, (u64, BoogieExpr, FactId, bool)> = HashMap::new();
    let mut queue = std::collections::VecDeque::new();
    visited.insert(start);
    queue.push_back(start);
    while let Some(u) = queue.pop_front() {
        let Some(edges) = adj.get(&u) else {
            continue;
        };
        for (vk, vexpr, fid, flip) in edges {
            if visited.insert(*vk) {
                parent.insert(*vk, (u, vexpr.clone(), *fid, *flip));
                if *vk == goal {
                    let mut path = Vec::new();
                    let mut cur = goal;
                    while let Some((p, expr, efid, eflip)) = parent.get(&cur) {
                        path.push((expr.clone(), *efid, *eflip));
                        cur = *p;
                    }
                    path.reverse();
                    return Some(path);
                }
                queue.push_back(*vk);
            }
        }
    }
    None
}

/// Linear form `sum(coeffs[term_hash] * term) + constant <= 0`.
#[derive(Debug, Default)]
struct Lin {
    coeffs: BTreeMap<u64, i128>,
    constant: i128,
}

impl Lin {
    fn add_scaled(&mut self, other: &Self, scale: i128) -> Option<()> {
        self.constant = self
            .constant
            .checked_add(other.constant.checked_mul(scale)?)?;
        for (&k, &v) in &other.coeffs {
            let next = self
                .coeffs
                .get(&k)
                .copied()
                .unwrap_or(0)
                .checked_add(v.checked_mul(scale)?)?;
            if next == 0 {
                self.coeffs.remove(&k);
            } else {
                self.coeffs.insert(k, next);
            }
        }
        Some(())
    }
}

fn find_farkas_contradiction(idx: &Index<'_>, facts: &[BoogieExpr]) -> Option<Vec<(FactId, i128)>> {
    let mut ineqs: Vec<(FactId, Lin)> = Vec::new();
    for (fi, f) in facts.iter().enumerate() {
        if is_decomposed_prop(f) {
            continue;
        }
        if let Some(lin) = fact_to_lin(idx, f) {
            if lin.coeffs.is_empty() && lin.constant > 0 {
                return Some(vec![(FactId(fi), 1)]);
            }
            ineqs.push((FactId(fi), lin));
        }
    }
    // Pairwise opposing single-variable cancellation: a*x + c1 <= 0, -b*x + c2 <= 0.
    for i in 0..ineqs.len() {
        for j in (i + 1)..ineqs.len() {
            let (id1, ref l1) = ineqs[i];
            let (id2, ref l2) = ineqs[j];
            if l1.coeffs.len() == l2.coeffs.len() && !l1.coeffs.is_empty() {
                // Fast check for direct 1-to-1 opposite vectors (same scale ratio = 1).
                let mut exact_opp = true;
                for (k, &v1) in &l1.coeffs {
                    if l2.coeffs.get(k).copied() != v1.checked_neg() {
                        exact_opp = false;
                        break;
                    }
                }
                if exact_opp
                    && let Some(c) = l1.constant.checked_add(l2.constant)
                    && c > 0
                {
                    return Some(vec![(id1, 1), (id2, 1)]);
                }
            }
        }
    }
    // Difference-logic negative cycle detection (Bellman-Ford): x - y + c <= 0  <=>  x <= y - c.
    let mut nodes: HashMap<u64, usize> = HashMap::new();
    let mut edges: Vec<(usize, usize, i128, FactId)> = Vec::new();
    for (fid, lin) in &ineqs {
        if lin.coeffs.len() == 2 {
            let mut it = lin.coeffs.iter();
            if let (Some((&k1, &v1)), Some((&k2, &v2))) = (it.next(), it.next())
                && ((v1 == 1 && v2 == -1) || (v1 == -1 && v2 == 1))
            {
                let (from_k, to_k) = if v1 == 1 { (k2, k1) } else { (k1, k2) };
                let next_u = nodes.len();
                let u = *nodes.entry(from_k).or_insert(next_u);
                let next_v = nodes.len();
                let v = *nodes.entry(to_k).or_insert(next_v);
                // to_k - from_k + c <= 0  ==>  dist(to) <= dist(from) + (-c)
                if let Some(w) = lin.constant.checked_neg() {
                    edges.push((u, v, w, *fid));
                }
            }
        }
    }
    let n = nodes.len();
    if n >= 2 && edges.len() >= 2 && n <= 128 {
        let mut dist = vec![0_i128; n];
        let mut pred: Vec<Option<(usize, FactId)>> = vec![None; n];
        let mut last_relaxed = None;
        for _ in 0..n {
            last_relaxed = None;
            for &(u, v, w, fid) in &edges {
                if let Some(cand) = dist[u].checked_add(w)
                    && cand < dist[v]
                {
                    dist[v] = cand;
                    pred[v] = Some((u, fid));
                    last_relaxed = Some(v);
                }
            }
            if last_relaxed.is_none() {
                break;
            }
        }
        if let Some(mut x) = last_relaxed {
            for _ in 0..n {
                x = pred[x]?.0;
            }
            let start = x;
            let mut cycle = Vec::new();
            let mut cur = start;
            for _ in 0..=n {
                let (p, fid) = pred[cur]?;
                cycle.push((fid, 1_i128));
                cur = p;
                if cur == start {
                    return Some(cycle);
                }
            }
        }
    }
    None
}

fn fact_to_lin(idx: &Index<'_>, fact: &BoogieExpr) -> Option<Lin> {
    if let BoogieExpr::Unary(BUnOp::Not, inner) = fact {
        let BoogieExpr::Binary(op, l, r) = inner.as_ref() else {
            return None;
        };
        let f = match op {
            BBinOp::Le if idx.is_provably_int(l) && idx.is_provably_int(r) => {
                let mut out = expr_to_lin(r)?;
                out.add_scaled(&expr_to_lin(l)?, -1)?;
                out.constant = out.constant.checked_add(1)?;
                out
            }
            BBinOp::Lt => {
                let mut out = expr_to_lin(r)?;
                out.add_scaled(&expr_to_lin(l)?, -1)?;
                out
            }
            BBinOp::Ge if idx.is_provably_int(l) && idx.is_provably_int(r) => {
                let mut out = expr_to_lin(l)?;
                out.add_scaled(&expr_to_lin(r)?, -1)?;
                out.constant = out.constant.checked_add(1)?;
                out
            }
            BBinOp::Gt => {
                let mut out = expr_to_lin(l)?;
                out.add_scaled(&expr_to_lin(r)?, -1)?;
                out
            }
            _ => return None,
        };
        return Some(f);
    }
    let BoogieExpr::Binary(op, l, r) = fact else {
        return None;
    };
    match op {
        BBinOp::Le => {
            let mut out = expr_to_lin(l)?;
            out.add_scaled(&expr_to_lin(r)?, -1)?;
            Some(out)
        }
        BBinOp::Ge => {
            let mut out = expr_to_lin(r)?;
            out.add_scaled(&expr_to_lin(l)?, -1)?;
            Some(out)
        }
        BBinOp::Lt if idx.is_provably_int(l) && idx.is_provably_int(r) => {
            let mut out = expr_to_lin(l)?;
            out.add_scaled(&expr_to_lin(r)?, -1)?;
            out.constant = out.constant.checked_add(1)?;
            Some(out)
        }
        BBinOp::Gt if idx.is_provably_int(l) && idx.is_provably_int(r) => {
            let mut out = expr_to_lin(r)?;
            out.add_scaled(&expr_to_lin(l)?, -1)?;
            out.constant = out.constant.checked_add(1)?;
            Some(out)
        }
        _ => None,
    }
}

fn expr_to_lin(expr: &BoogieExpr) -> Option<Lin> {
    match expr {
        BoogieExpr::IntLit(s) => Some(Lin {
            coeffs: BTreeMap::new(),
            constant: s.parse::<i128>().ok()?,
        }),
        BoogieExpr::Unary(BUnOp::Neg, inner) => {
            let mut f = expr_to_lin(inner)?;
            f.constant = f.constant.checked_neg()?;
            for v in f.coeffs.values_mut() {
                *v = v.checked_neg()?;
            }
            Some(f)
        }
        BoogieExpr::Binary(BBinOp::Add, l, r) => {
            let mut fl = expr_to_lin(l)?;
            fl.add_scaled(&expr_to_lin(r)?, 1)?;
            Some(fl)
        }
        BoogieExpr::Binary(BBinOp::Sub, l, r) => {
            let mut fl = expr_to_lin(l)?;
            fl.add_scaled(&expr_to_lin(r)?, -1)?;
            Some(fl)
        }
        BoogieExpr::Binary(BBinOp::Mul, l, r) => {
            if let BoogieExpr::IntLit(s) = l.as_ref()
                && let Ok(k) = s.parse::<i128>()
            {
                let mut out = Lin::default();
                out.add_scaled(&expr_to_lin(r)?, k)?;
                return Some(out);
            }
            if let BoogieExpr::IntLit(s) = r.as_ref()
                && let Ok(k) = s.parse::<i128>()
            {
                let mut out = Lin::default();
                out.add_scaled(&expr_to_lin(l)?, k)?;
                return Some(out);
            }
            let mut coeffs = BTreeMap::new();
            coeffs.insert(hash_expr(expr), 1);
            Some(Lin {
                coeffs,
                constant: 0,
            })
        }
        BoogieExpr::Var(_) | BoogieExpr::App(_, _) | BoogieExpr::Select(_, _) => {
            let mut coeffs = BTreeMap::new();
            coeffs.insert(hash_expr(expr), 1);
            Some(Lin {
                coeffs,
                constant: 0,
            })
        }
        _ => None,
    }
}

fn eval_if_ground_bool(expr: &BoogieExpr, depth: usize) -> Option<bool> {
    if depth > MAX_EVAL_DEPTH {
        return None;
    }
    let d = depth + 1;
    match expr {
        BoogieExpr::BoolLit(b) => Some(*b),
        BoogieExpr::Unary(BUnOp::Not, inner) => Some(!eval_if_ground_bool(inner, d)?),
        BoogieExpr::Binary(op, l, r) => match op {
            BBinOp::And => Some(eval_if_ground_bool(l, d)? && eval_if_ground_bool(r, d)?),
            BBinOp::Or => Some(eval_if_ground_bool(l, d)? || eval_if_ground_bool(r, d)?),
            BBinOp::Implies => Some(!eval_if_ground_bool(l, d)? || eval_if_ground_bool(r, d)?),
            BBinOp::Equiv => Some(eval_if_ground_bool(l, d)? == eval_if_ground_bool(r, d)?),
            BBinOp::Eq => {
                if let (Some(lb), Some(rb)) = (eval_if_ground_bool(l, d), eval_if_ground_bool(r, d))
                {
                    Some(lb == rb)
                } else {
                    Some(eval_if_ground_int(l, d)? == eval_if_ground_int(r, d)?)
                }
            }
            BBinOp::Neq => {
                if let (Some(lb), Some(rb)) = (eval_if_ground_bool(l, d), eval_if_ground_bool(r, d))
                {
                    Some(lb != rb)
                } else {
                    Some(eval_if_ground_int(l, d)? != eval_if_ground_int(r, d)?)
                }
            }
            BBinOp::Lt => Some(eval_if_ground_int(l, d)? < eval_if_ground_int(r, d)?),
            BBinOp::Le => Some(eval_if_ground_int(l, d)? <= eval_if_ground_int(r, d)?),
            BBinOp::Gt => Some(eval_if_ground_int(l, d)? > eval_if_ground_int(r, d)?),
            BBinOp::Ge => Some(eval_if_ground_int(l, d)? >= eval_if_ground_int(r, d)?),
            _ => None,
        },
        _ => None,
    }
}

fn eval_if_ground_int(expr: &BoogieExpr, depth: usize) -> Option<i128> {
    if depth > MAX_EVAL_DEPTH {
        return None;
    }
    let d = depth + 1;
    match expr {
        BoogieExpr::IntLit(s) => s.parse::<i128>().ok(),
        BoogieExpr::Unary(BUnOp::Neg, inner) => eval_if_ground_int(inner, d)?.checked_neg(),
        BoogieExpr::Binary(op, l, r) => {
            let lv = eval_if_ground_int(l, d)?;
            let rv = eval_if_ground_int(r, d)?;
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

fn collect_define_fun_apps(
    expr: &BoogieExpr,
    fid: FactId,
    idx: &Index<'_>,
    out: &mut Vec<(FactId, usize, Vec<BoogieExpr>)>,
) {
    match expr {
        BoogieExpr::Var(n) => {
            if let Some(&(di, 0)) = idx.define_funs.get(n.as_str()) {
                out.push((fid, di, Vec::new()));
            }
        }
        BoogieExpr::App(n, args) => {
            if let Some(&(di, arity)) = idx.define_funs.get(n.as_str())
                && arity == args.len()
            {
                out.push((fid, di, args.clone()));
            }
            for a in args {
                collect_define_fun_apps(a, fid, idx, out);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_define_fun_apps(e, fid, idx, out),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_define_fun_apps(l, fid, idx, out);
            collect_define_fun_apps(r, fid, idx, out);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_define_fun_apps(c, fid, idx, out);
            collect_define_fun_apps(t, fid, idx, out);
            collect_define_fun_apps(e, fid, idx, out);
        }
        BoogieExpr::Let(_, _)
        | BoogieExpr::Quant { .. }
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _) => {}
    }
}

fn collect_unique_consts_owned(
    expr: &BoogieExpr,
    idx: &Index<'_>,
    seen: &mut HashSet<String>,
    out: &mut Vec<(usize, BoogieSort, String)>,
) {
    match expr {
        BoogieExpr::Var(n) => {
            if let Some(&(di, sort)) = idx.unique_consts.get(n.as_str())
                && seen.insert(n.clone())
            {
                out.push((di, sort.clone(), n.clone()));
            }
        }
        BoogieExpr::App(n, args) => {
            if args.is_empty()
                && let Some(&(di, sort)) = idx.unique_consts.get(n.as_str())
                && seen.insert(n.clone())
            {
                out.push((di, sort.clone(), n.clone()));
            }
            for a in args {
                collect_unique_consts_owned(a, idx, seen, out);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_unique_consts_owned(e, idx, seen, out),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_unique_consts_owned(l, idx, seen, out);
            collect_unique_consts_owned(r, idx, seen, out);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_unique_consts_owned(c, idx, seen, out);
            collect_unique_consts_owned(t, idx, seen, out);
            collect_unique_consts_owned(e, idx, seen, out);
        }
        BoogieExpr::Let(_, _)
        | BoogieExpr::Quant { .. }
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _) => {}
    }
}

fn collect_selects(
    expr: &BoogieExpr,
    fid: FactId,
    out: &mut Vec<(FactId, BoogieExpr, BoogieExpr)>,
) {
    match expr {
        BoogieExpr::Select(a, i) => {
            out.push((fid, (**a).clone(), (**i).clone()));
            collect_selects(a, fid, out);
            collect_selects(i, fid, out);
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_selects(e, fid, out),
        BoogieExpr::Binary(_, l, r) => {
            collect_selects(l, fid, out);
            collect_selects(r, fid, out);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_selects(c, fid, out);
            collect_selects(t, fid, out);
            collect_selects(e, fid, out);
        }
        BoogieExpr::App(_, args) => {
            for a in args {
                collect_selects(a, fid, out);
            }
        }
        BoogieExpr::Let(_, _)
        | BoogieExpr::Quant { .. }
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => {}
    }
}

fn collect_apps_filtered(
    expr: &BoogieExpr,
    allowed: &HashSet<&str>,
    out: &mut Vec<(String, Vec<BoogieExpr>)>,
) {
    match expr {
        BoogieExpr::App(n, args) => {
            if allowed.contains(n.as_str()) {
                out.push((n.clone(), args.clone()));
            }
            for a in args {
                collect_apps_filtered(a, allowed, out);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_apps_filtered(e, allowed, out),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_apps_filtered(l, allowed, out);
            collect_apps_filtered(r, allowed, out);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_apps_filtered(c, allowed, out);
            collect_apps_filtered(t, allowed, out);
            collect_apps_filtered(e, allowed, out);
        }
        BoogieExpr::Let(_, _)
        | BoogieExpr::Quant { .. }
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => {}
    }
}

fn collect_apps(expr: &BoogieExpr, out: &mut Vec<(String, Vec<BoogieExpr>)>) {
    match expr {
        BoogieExpr::App(n, args) => {
            out.push((n.clone(), args.clone()));
            for a in args {
                collect_apps(a, out);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_apps(e, out),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_apps(l, out);
            collect_apps(r, out);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_apps(c, out);
            collect_apps(t, out);
            collect_apps(e, out);
        }
        BoogieExpr::Let(_, _)
        | BoogieExpr::Quant { .. }
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => {}
    }
}

fn subst_simple(expr: &BoogieExpr, subst: &HashMap<&str, &BoogieExpr>) -> Option<BoogieExpr> {
    Some(match expr {
        BoogieExpr::Var(n) => subst
            .get(n.as_str())
            .map_or_else(|| expr.clone(), |v| (*v).clone()),
        BoogieExpr::App(n, args) => {
            if args.is_empty()
                && let Some(v) = subst.get(n.as_str())
            {
                return Some((*v).clone());
            }
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(subst_simple(a, subst)?);
            }
            BoogieExpr::App(n.clone(), new_args)
        }
        BoogieExpr::Unary(op, e) => BoogieExpr::Unary(*op, Box::new(subst_simple(e, subst)?)),
        BoogieExpr::Binary(op, l, r) => BoogieExpr::Binary(
            *op,
            Box::new(subst_simple(l, subst)?),
            Box::new(subst_simple(r, subst)?),
        ),
        BoogieExpr::Ite(c, t, e) => BoogieExpr::Ite(
            Box::new(subst_simple(c, subst)?),
            Box::new(subst_simple(t, subst)?),
            Box::new(subst_simple(e, subst)?),
        ),
        BoogieExpr::Select(a, i) => BoogieExpr::Select(
            Box::new(subst_simple(a, subst)?),
            Box::new(subst_simple(i, subst)?),
        ),
        BoogieExpr::Store(a, i, v) => BoogieExpr::Store(
            Box::new(subst_simple(a, subst)?),
            Box::new(subst_simple(i, subst)?),
            Box::new(subst_simple(v, subst)?),
        ),
        BoogieExpr::ConstArray(ks, vs, v) => {
            BoogieExpr::ConstArray(ks.clone(), vs.clone(), Box::new(subst_simple(v, subst)?))
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _) => expr.clone(),
        _ => return None,
    })
}

fn replace_sub(expr: &BoogieExpr, lhs: &BoogieExpr, rhs: &BoogieExpr) -> BoogieExpr {
    if expr == lhs {
        return rhs.clone();
    }
    match expr {
        BoogieExpr::Unary(op, e) => BoogieExpr::Unary(*op, Box::new(replace_sub(e, lhs, rhs))),
        BoogieExpr::Binary(op, l, r) => BoogieExpr::Binary(
            *op,
            Box::new(replace_sub(l, lhs, rhs)),
            Box::new(replace_sub(r, lhs, rhs)),
        ),
        BoogieExpr::App(n, args) => BoogieExpr::App(
            n.clone(),
            args.iter().map(|a| replace_sub(a, lhs, rhs)).collect(),
        ),
        BoogieExpr::Ite(c, t, e) => BoogieExpr::Ite(
            Box::new(replace_sub(c, lhs, rhs)),
            Box::new(replace_sub(t, lhs, rhs)),
            Box::new(replace_sub(e, lhs, rhs)),
        ),
        BoogieExpr::Select(a, i) => BoogieExpr::Select(
            Box::new(replace_sub(a, lhs, rhs)),
            Box::new(replace_sub(i, lhs, rhs)),
        ),
        BoogieExpr::Store(a, i, v) => BoogieExpr::Store(
            Box::new(replace_sub(a, lhs, rhs)),
            Box::new(replace_sub(i, lhs, rhs)),
            Box::new(replace_sub(v, lhs, rhs)),
        ),
        _ => expr.clone(),
    }
}

fn is_ineq_or_not_ineq(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::Binary(
            BBinOp::Le | BBinOp::Lt | BBinOp::Ge | BBinOp::Gt | BBinOp::Eq | BBinOp::Neq,
            _,
            _,
        ) => true,
        BoogieExpr::Unary(BUnOp::Not, inner) => matches!(
            inner.as_ref(),
            BoogieExpr::Binary(
                BBinOp::Le | BBinOp::Lt | BBinOp::Ge | BBinOp::Gt | BBinOp::Eq | BBinOp::Neq,
                _,
                _
            )
        ),
        _ => false,
    }
}

fn expr_size(expr: &BoogieExpr) -> usize {
    match expr {
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => 1 + expr_size(e),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => 1 + expr_size(l) + expr_size(r),
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            1 + expr_size(c) + expr_size(t) + expr_size(e)
        }
        BoogieExpr::App(_, args) => 1 + args.iter().map(expr_size).sum::<usize>(),
        _ => 1,
    }
}

fn expr_contains_sub(expr: &BoogieExpr, needle: &BoogieExpr) -> bool {
    if expr == needle {
        return true;
    }
    match expr {
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => expr_contains_sub(e, needle),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            expr_contains_sub(l, needle) || expr_contains_sub(r, needle)
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            expr_contains_sub(c, needle)
                || expr_contains_sub(t, needle)
                || expr_contains_sub(e, needle)
        }
        BoogieExpr::App(_, args) => args.iter().any(|a| expr_contains_sub(a, needle)),
        _ => false,
    }
}
