//! Budgeted pure-Rust refutation prover producing checkable [`ProofCert`]s.

use std::collections::BTreeMap;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_core::{FastHashMap as HashMap, FastHashSet as HashSet};
use bayleaf_vc::{PrunedDecls, VcPlan};

use crate::cert::{FactId, ProofCert, ProofStep, Refutation, RefutationEnd};
use crate::simplex::{LinConstraint, find_simplex_farkas};

const MAX_BOOL_DEFS: usize = 180;
const MAX_STEPS_PER_VC: usize = 512;
const MAX_SLICE_STEPS: usize = 128;
const MAX_SPLITS_PER_VC: usize = 12;
const MAX_SLICE_SPLITS: usize = 2;
const MAX_SPLIT_DEPTH: usize = 4;
const MAX_SLICE_DEPTH: usize = 2;
const MAX_INST_PER_AXIOM: usize = 8;
const MAX_AXIOM_VARS: usize = 10;
const MAX_TRIGGERS_PER_AXIOM: usize = 4;
const MAX_GATED_GROUND_AXIOMS: usize = 24;
const MAX_ROUNDS: usize = 5;
const MAX_EVAL_DEPTH: usize = 64;
const MAX_APPS_PER_FN: usize = 8;
const MAX_TRIGGER_APPS_PER_FN: usize = 16;
const MAX_EUF_EQS: usize = 48;
const MAX_PENDING_ITEMS: usize = 32;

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
            BoogieSort::Fp32 => self.write_u8(18),
            BoogieSort::Fp64 => self.write_u8(19),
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
            BoogieExpr::Fp32Lit(bits) => {
                self.write_u8(20);
                self.write_u64(u64::from(*bits));
            }
            BoogieExpr::Fp64Lit(bits) => {
                self.write_u8(21);
                self.write_u64(*bits);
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

/// Visit the immediate subterms of `expr` left to right; binders (`let`, quantifiers) are opaque.
fn for_each_child<'a>(expr: &'a BoogieExpr, mut visit: impl FnMut(&'a BoogieExpr)) {
    match expr {
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => visit(e),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            visit(l);
            visit(r);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            visit(c);
            visit(t);
            visit(e);
        }
        BoogieExpr::App(_, args) => args.iter().for_each(visit),
        BoogieExpr::Let(_, _)
        | BoogieExpr::Quant { .. }
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => {}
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
            | BoogieExpr::Fp32Lit(_)
            | BoogieExpr::Fp64Lit(_)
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
    /// Empty for a ground axiom, which needs no instantiation term.
    triggers: Vec<Trigger<'a>>,
    /// `true` for ground boolean/implication axioms emitted only when sharing a symbol with branch facts.
    gated_ground: bool,
}

/// Multi-variable trigger group (1 or 2 `App` patterns) matched structurally against ground applications.
struct Trigger<'a> {
    vars: Vec<&'a str>,
    patterns: Vec<(&'a str, &'a BoogieExpr)>,
}

impl<'a> Index<'a> {
    fn build(all_decls: &'a [BoogieDecl], plan: &'a VcPlan, pruned: &PrunedDecls<'a>) -> Self {
        let bool_def_idx = plan
            .bool_defs
            .iter()
            .enumerate()
            .map(|(i, (name, _))| (name.as_str(), i))
            .collect();
        let mut define_funs = HashMap::default();
        let mut unique_consts = HashMap::default();
        let mut simple_axioms = Vec::new();
        let mut axiom_trigger_fns = HashSet::default();
        let mut int_vars = HashSet::default();
        let mut int_fns = HashSet::default();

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
                BoogieDecl::Axiom { expr, .. }
                | BoogieDecl::Definition { expr, .. }
                | BoogieDecl::GatedAxiom { expr, .. } => {
                    if let Some(ax) = classify_axiom(idx, expr) {
                        for trigger in &ax.triggers {
                            for &(func, _) in &trigger.patterns {
                                axiom_trigger_fns.insert(func);
                            }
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
        } if !vars.is_empty() && vars.len() <= MAX_AXIOM_VARS => {
            let var_names: Vec<&str> = vars.iter().map(|(n, _)| n.as_str()).collect();
            let mut single_trigs = Vec::new();
            let mut pair_trigs = Vec::new();
            for tg in triggers {
                if tg.len() == 1
                    && let BoogieExpr::App(fn_name, _) = &tg[0]
                {
                    let mut covered: HashSet<&str> = HashSet::default();
                    collect_pattern_vars(&tg[0], &var_names, &mut covered);
                    if covered.len() == var_names.len()
                        && single_trigs.len() < MAX_TRIGGERS_PER_AXIOM
                    {
                        single_trigs.push(Trigger {
                            vars: var_names.clone(),
                            patterns: vec![(fn_name.as_str(), &tg[0])],
                        });
                    }
                } else if tg.len() == 2
                    && single_trigs.is_empty()
                    && pair_trigs.len() < MAX_TRIGGERS_PER_AXIOM
                    && let (BoogieExpr::App(fn0, _), BoogieExpr::App(fn1, _)) = (&tg[0], &tg[1])
                {
                    let mut covered: HashSet<&str> = HashSet::default();
                    collect_pattern_vars(&tg[0], &var_names, &mut covered);
                    collect_pattern_vars(&tg[1], &var_names, &mut covered);
                    if covered.len() == var_names.len() {
                        pair_trigs.push(Trigger {
                            vars: var_names.clone(),
                            patterns: vec![(fn0.as_str(), &tg[0]), (fn1.as_str(), &tg[1])],
                        });
                    }
                }
            }
            let chosen = if single_trigs.is_empty() {
                pair_trigs
            } else {
                single_trigs
            };
            if chosen.is_empty() {
                return None;
            }
            Some(SimpleAxiom {
                decl_idx,
                triggers: chosen,
                gated_ground: false,
            })
        }
        BoogieExpr::Binary(
            BBinOp::Eq | BBinOp::Le | BBinOp::Lt | BBinOp::Ge | BBinOp::Gt,
            _,
            _,
        ) => Some(SimpleAxiom {
            decl_idx,
            triggers: Vec::new(),
            gated_ground: false,
        }),
        BoogieExpr::Binary(
            BBinOp::Implies | BBinOp::And | BBinOp::Or | BBinOp::Equiv | BBinOp::Neq,
            _,
            _,
        )
        | BoogieExpr::Unary(BUnOp::Not, _)
        | BoogieExpr::App(_, _) => Some(SimpleAxiom {
            decl_idx,
            triggers: Vec::new(),
            gated_ground: true,
        }),
        _ => None,
    }
}

fn collect_pattern_vars<'a>(expr: &BoogieExpr, vars: &[&'a str], out: &mut HashSet<&'a str>) {
    match expr {
        BoogieExpr::Var(n) => {
            if let Some(&v) = vars.iter().find(|&&v| v == n.as_str()) {
                out.insert(v);
            }
        }
        BoogieExpr::App(n, args) => {
            if args.is_empty()
                && let Some(&v) = vars.iter().find(|&&v| v == n.as_str())
            {
                out.insert(v);
            }
            for a in args {
                collect_pattern_vars(a, vars, out);
            }
        }
        BoogieExpr::Select(a, i) => {
            collect_pattern_vars(a, vars, out);
            collect_pattern_vars(i, vars, out);
        }
        BoogieExpr::Store(a, i, v) => {
            collect_pattern_vars(a, vars, out);
            collect_pattern_vars(i, vars, out);
            collect_pattern_vars(v, vars, out);
        }
        _ => {}
    }
}

fn match_pattern<'a, 'b>(
    pattern: &BoogieExpr,
    term: &'a BoogieExpr,
    vars: &[&'b str],
    bindings: &mut HashMap<&'b str, &'a BoogieExpr>,
) -> bool {
    match pattern {
        BoogieExpr::Var(n) => {
            if let Some(&v) = vars.iter().find(|&&v| v == n.as_str()) {
                if let Some(&prev) = bindings.get(v) {
                    return prev == term;
                }
                bindings.insert(v, term);
                return true;
            }
            pattern == term
        }
        BoogieExpr::App(pn, pargs) => {
            if pargs.is_empty()
                && let Some(&v) = vars.iter().find(|&&v| v == pn.as_str())
            {
                if let Some(&prev) = bindings.get(v) {
                    return prev == term;
                }
                bindings.insert(v, term);
                return true;
            }
            if let BoogieExpr::App(tn, targs) = term
                && pn == tn
                && pargs.len() == targs.len()
            {
                pargs
                    .iter()
                    .zip(targs.iter())
                    .all(|(p, t)| match_pattern(p, t, vars, bindings))
            } else {
                false
            }
        }
        BoogieExpr::Select(pa, pi) => {
            matches!(term, BoogieExpr::Select(ta, ti)
                if match_pattern(pa, ta, vars, bindings) && match_pattern(pi, ti, vars, bindings))
        }
        BoogieExpr::Store(pa, pi, pv) => {
            matches!(term, BoogieExpr::Store(ta, ti, tv)
                if match_pattern(pa, ta, vars, bindings)
                    && match_pattern(pi, ti, vars, bindings)
                    && match_pattern(pv, tv, vars, bindings))
        }
        _ => pattern == term,
    }
}

struct Budget {
    steps_used: usize,
    step_limit: usize,
    splits_used: usize,
    max_splits: usize,
    max_depth: usize,
}

impl Budget {
    fn take_step(&mut self) -> bool {
        if self.steps_used >= self.step_limit {
            return false;
        }
        self.steps_used += 1;
        true
    }

    fn take_split(&mut self) -> bool {
        if self.splits_used >= self.max_splits {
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
    let mut remaining = MAX_STEPS_PER_VC;
    prove_plan_with_caps(
        all_decls,
        plan,
        pruned,
        &mut remaining,
        MAX_STEPS_PER_VC,
        MAX_SPLITS_PER_VC,
        MAX_SPLIT_DEPTH,
    )
}

/// Attempt to build an explicit refutation certificate sharing a caller-owned step budget.
#[must_use]
pub fn prove_plan_budgeted(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    remaining_steps: &mut usize,
) -> Option<ProofCert> {
    prove_plan_with_caps(
        all_decls,
        plan,
        pruned,
        remaining_steps,
        MAX_STEPS_PER_VC,
        MAX_SPLITS_PER_VC,
        MAX_SPLIT_DEPTH,
    )
}

/// Tightly capped variant for sliced single-assertion proofs.
#[must_use]
pub fn prove_slice_budgeted(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    remaining_steps: &mut usize,
) -> Option<ProofCert> {
    prove_plan_with_caps(
        all_decls,
        plan,
        pruned,
        remaining_steps,
        MAX_SLICE_STEPS,
        MAX_SLICE_SPLITS,
        MAX_SLICE_DEPTH,
    )
}

fn prove_plan_with_caps(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    remaining_steps: &mut usize,
    max_steps: usize,
    max_splits: usize,
    max_depth: usize,
) -> Option<ProofCert> {
    if *remaining_steps == 0
        || plan.bool_defs.len() > MAX_BOOL_DEFS
        || expr_size_exceeds(&plan.goal_formula, 1_024)
    {
        return None;
    }
    let idx = Index::build(all_decls, plan, pruned);
    // The `Goal` step counts against the budget.
    let step_limit = max_steps.min(*remaining_steps);
    let mut budget = Budget {
        steps_used: 1,
        step_limit,
        splits_used: 0,
        max_splits,
        max_depth,
    };
    let base_facts = [plan.goal_formula.clone()];
    let mut base_fact_ids = HashMap::default();
    base_fact_ids.insert(hash_expr(&plan.goal_formula), FactId(0));

    let sub = solve_branch(&idx, &mut budget, &base_facts, &base_fact_ids, 0);
    *remaining_steps = remaining_steps.saturating_sub(budget.steps_used);
    let sub = sub?;
    let mut steps = vec![ProofStep::Goal];
    steps.extend(sub.steps);
    Some(ProofCert {
        root: Refutation {
            steps,
            end: sub.end,
        },
    })
}

#[derive(Default)]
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
    emitted_ite: HashSet<u64>,
    emitted_eval: HashSet<u64>,
    pending_selects: Vec<(FactId, BoogieExpr, BoogieExpr)>,
    pending_ites: Vec<(FactId, BoogieExpr, BoogieExpr, BoogieExpr)>,
    seen_apps: HashMap<String, Vec<Vec<BoogieExpr>>>,
    true_fact: Option<FactId>,
    not_false_fact: Option<FactId>,
    gated_ground_emitted: usize,
    last_euf_counts: (usize, usize),
    last_lia_count: usize,
}

impl BranchState {
    fn from_outer(outer_facts: &[BoogieExpr], outer_ids: &HashMap<u64, FactId>) -> Box<Self> {
        Box::new(Self {
            facts: outer_facts.to_vec(),
            fact_ids: outer_ids.clone(),
            ..Self::default()
        })
    }

    /// Append a derived fact; decomposed propositions are never looked up, so stay unindexed.
    fn push(&mut self, step: ProofStep, expr: BoogieExpr) -> FactId {
        let id = FactId(self.facts.len());
        if !is_decomposed_prop(&expr) {
            self.fact_ids.entry(hash_expr(&expr)).or_insert(id);
        }
        self.facts.push(expr);
        self.steps.push(step);
        id
    }

    /// Append `expr` unless already known, returning its id and whether it was added.
    fn add(
        &mut self,
        budget: &mut Budget,
        step: ProofStep,
        expr: BoogieExpr,
    ) -> Option<(FactId, bool)> {
        if !is_decomposed_prop(&expr)
            && let Some(&existing) = self.fact_ids.get(&hash_expr(&expr))
            && self.facts[existing.0] == expr
        {
            return Some((existing, false));
        }
        if !budget.take_step() {
            return None;
        }
        Some((self.push(step, expr), true))
    }
}

#[allow(clippy::too_many_lines)]
fn solve_branch(
    idx: &Index<'_>,
    budget: &mut Budget,
    outer_facts: &[BoogieExpr],
    outer_ids: &HashMap<u64, FactId>,
    depth: usize,
) -> Option<Refutation> {
    if depth > budget.max_depth {
        return None;
    }
    let mut state = BranchState::from_outer(outer_facts, outer_ids);

    // Bounded saturation loop.
    let mut cursor = 0_usize;
    let mut theory_cursor = 0_usize;
    let mut rounds = 0_usize;
    while rounds < MAX_ROUNDS {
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
            progressed |= step_ite_rules(budget, &mut state, theory_cursor)?;
            progressed |= step_axiom_inst(idx, budget, &mut state, theory_cursor)?;
            theory_cursor = next_theory_cursor;
        } else if !state.pending_selects.is_empty() || !state.pending_ites.is_empty() {
            progressed |= step_array_rules(budget, &mut state, next_theory_cursor)?;
            progressed |= step_ite_rules(budget, &mut state, next_theory_cursor)?;
        }
        progressed |= step_eq_rewrites(idx, budget, &mut state)?;

        // 6. EUF equality-graph contradiction check (only when eq/neq counts changed).
        if let Some(end) = try_euf_contradiction(&mut state, budget) {
            return Some(Refutation {
                steps: state.steps,
                end,
            });
        }

        // 7. LIA Farkas contradiction check (only when arithmetic facts changed).
        let lia_count = state
            .facts
            .iter()
            .filter(|f| is_arith_or_eq_fact(f))
            .count();
        if lia_count > 0 && lia_count != state.last_lia_count {
            state.last_lia_count = lia_count;
            if let Some(terms) = find_farkas_contradiction(idx, &state.facts) {
                return Some(Refutation {
                    steps: state.steps,
                    end: RefutationEnd::FarkasLia { terms },
                });
            }
        }

        if cursor >= state.facts.len() && !progressed {
            break;
        }
    }

    // 8. Bounded case split on disjunctions, implications, not-and, or Ite conditions.
    if depth < budget.max_depth {
        let disj = state.facts.iter().enumerate().find_map(|(fi, f)| {
            if let BoogieExpr::Binary(BBinOp::Or, l, r) = f
                && !matches!(l.as_ref(), BoogieExpr::BoolLit(_))
                && !matches!(r.as_ref(), BoogieExpr::BoolLit(_))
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
        let imp = state.facts.iter().enumerate().find_map(|(fi, f)| {
            if let BoogieExpr::Binary(BBinOp::Implies, l, r) = f
                && !matches!(l.as_ref(), BoogieExpr::BoolLit(_))
                && !matches!(r.as_ref(), BoogieExpr::BoolLit(true))
                && lookup_exact(&state.fact_ids, &state.facts, l).is_none()
                && lookup_not_exact(&state.fact_ids, &state.facts, l).is_none()
                && lookup_exact(&state.fact_ids, &state.facts, r).is_none()
            {
                Some((FactId(fi), (**l).clone(), (**r).clone()))
            } else {
                None
            }
        });
        if let Some((imp_id, lhs, rhs)) = imp {
            if !budget.take_split() {
                return None;
            }
            let not_lhs = solve_split_child(idx, budget, &state, BoogieExpr::not(lhs), depth + 1)?;
            let rhs_branch = solve_split_child(idx, budget, &state, rhs, depth + 1)?;
            return Some(Refutation {
                steps: state.steps,
                end: RefutationEnd::ImpliesSplit {
                    imp: imp_id,
                    not_lhs: Box::new(not_lhs),
                    rhs: Box::new(rhs_branch),
                },
            });
        }
        let ite_cond = state.facts.iter().find_map(|f| {
            find_first_ite_cond(f).filter(|c| {
                lookup_exact(&state.fact_ids, &state.facts, c).is_none()
                    && lookup_not_exact(&state.fact_ids, &state.facts, c).is_none()
            })
        });
        if let Some(cond) = ite_cond {
            if !budget.take_split() {
                return None;
            }
            let pos = solve_split_child(idx, budget, &state, cond.clone(), depth + 1)?;
            let neg = solve_split_child(
                idx,
                budget,
                &state,
                BoogieExpr::not(cond.clone()),
                depth + 1,
            )?;
            return Some(Refutation {
                steps: state.steps,
                end: RefutationEnd::BoolSplit {
                    cond,
                    pos: Box::new(pos),
                    neg: Box::new(neg),
                },
            });
        }
        let not_and_cond = state.facts.iter().find_map(|f| {
            if let BoogieExpr::Unary(BUnOp::Not, inner) = f
                && let BoogieExpr::Binary(BBinOp::And, l, r) = inner.as_ref()
                && !matches!(l.as_ref(), BoogieExpr::BoolLit(_))
                && lookup_exact(&state.fact_ids, &state.facts, l).is_none()
                && lookup_not_exact(&state.fact_ids, &state.facts, l).is_none()
                && lookup_exact(&state.fact_ids, &state.facts, r).is_none()
                && lookup_not_exact(&state.fact_ids, &state.facts, r).is_none()
            {
                Some((**l).clone())
            } else {
                None
            }
        });
        if let Some(cond) = not_and_cond {
            if !budget.take_split() {
                return None;
            }
            let pos = solve_split_child(idx, budget, &state, cond.clone(), depth + 1)?;
            let neg = solve_split_child(
                idx,
                budget,
                &state,
                BoogieExpr::not(cond.clone()),
                depth + 1,
            )?;
            return Some(Refutation {
                steps: state.steps,
                end: RefutationEnd::BoolSplit {
                    cond,
                    pos: Box::new(pos),
                    neg: Box::new(neg),
                },
            });
        }
        let not_equiv_cond = state.facts.iter().find_map(|f| {
            let (l, r, is_equiv) = match f {
                BoogieExpr::Unary(BUnOp::Not, inner) => match inner.as_ref() {
                    BoogieExpr::Binary(BBinOp::Equiv, l, r) => (l, r, true),
                    BoogieExpr::Binary(BBinOp::Eq, l, r) => (l, r, false),
                    _ => return None,
                },
                BoogieExpr::Binary(BBinOp::Neq, l, r) => (l, r, false),
                _ => return None,
            };
            if (is_equiv || (is_clearly_bool_expr(l) && is_clearly_bool_expr(r)))
                && lookup_exact(&state.fact_ids, &state.facts, l).is_none()
                && lookup_not_exact(&state.fact_ids, &state.facts, l).is_none()
                && lookup_exact(&state.fact_ids, &state.facts, r).is_none()
                && lookup_not_exact(&state.fact_ids, &state.facts, r).is_none()
            {
                Some((**l).clone())
            } else {
                None
            }
        });
        if let Some(cond) = not_equiv_cond {
            if !budget.take_split() {
                return None;
            }
            let pos = solve_split_child(idx, budget, &state, cond.clone(), depth + 1)?;
            let neg = solve_split_child(
                idx,
                budget,
                &state,
                BoogieExpr::not(cond.clone()),
                depth + 1,
            )?;
            return Some(Refutation {
                steps: state.steps,
                end: RefutationEnd::BoolSplit {
                    cond,
                    pos: Box::new(pos),
                    neg: Box::new(neg),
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
        let unfold = match &cur {
            BoogieExpr::Var(name) => Some((name, false)),
            BoogieExpr::Unary(BUnOp::Not, inner) => match inner.as_ref() {
                BoogieExpr::Var(name) => Some((name, true)),
                _ => None,
            },
            _ => None,
        };
        if let Some((name, negated)) = unfold
            && let Some(&def_idx) = idx.bool_def_idx.get(name.as_str())
        {
            if expr_size_exceeds(&idx.plan.bool_defs[def_idx].1, 512) {
                return StepOutcome::Abort;
            }
            let Some(def) = ensure_bool_def(idx, def_idx, state, budget) else {
                return StepOutcome::Abort;
            };
            let rhs = idx.plan.bool_defs[def_idx].1.clone();
            let (step, derived) = if negated {
                let step = ProofStep::ExpandBoolDefNeg { neg: cur_id, def };
                (step, BoogieExpr::not(rhs))
            } else {
                (ProofStep::ExpandBoolDef { pos: cur_id, def }, rhs)
            };
            let Some((_, added)) = state.add(budget, step, derived) else {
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
            && !expr_size_exceeds(&cur, 64)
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
            BoogieExpr::Binary(BBinOp::And, l, r) => {
                if matches!(r.as_ref(), BoogieExpr::BoolLit(true)) {
                    let rid = ensure_true_intro(budget, state)?;
                    progressed |= state
                        .add(
                            budget,
                            ProofStep::NotAndUnitLeft {
                                neg_and: cur_id,
                                rhs: rid,
                            },
                            BoogieExpr::not((**l).clone()),
                        )?
                        .1;
                } else if let Some(rid) = lookup_exact(&state.fact_ids, &state.facts, r) {
                    progressed |= state
                        .add(
                            budget,
                            ProofStep::NotAndUnitLeft {
                                neg_and: cur_id,
                                rhs: rid,
                            },
                            BoogieExpr::not((**l).clone()),
                        )?
                        .1;
                }
                if matches!(l.as_ref(), BoogieExpr::BoolLit(true)) {
                    let lid = ensure_true_intro(budget, state)?;
                    progressed |= state
                        .add(
                            budget,
                            ProofStep::NotAndUnitRight {
                                neg_and: cur_id,
                                lhs: lid,
                            },
                            BoogieExpr::not((**r).clone()),
                        )?
                        .1;
                } else if let Some(lid) = lookup_exact(&state.fact_ids, &state.facts, l) {
                    progressed |= state
                        .add(
                            budget,
                            ProofStep::NotAndUnitRight {
                                neg_and: cur_id,
                                lhs: lid,
                            },
                            BoogieExpr::not((**r).clone()),
                        )?
                        .1;
                }
            }
            BoogieExpr::Binary(BBinOp::Eq | BBinOp::Equiv, l, r) => {
                progressed |= apply_not_equiv_rules(budget, state, cur_id, l, r)?;
            }
            _ => {}
        },
        BoogieExpr::Binary(BBinOp::Neq, l, r) => {
            progressed |= apply_not_equiv_rules(budget, state, cur_id, l, r)?;
        }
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
            } else if can_prove_conj(l, state, 4)
                && let Some(lid) = ensure_conj_fact(l, budget, state, 4)
            {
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
            if matches!(l.as_ref(), BoogieExpr::BoolLit(true))
                || matches!(r.as_ref(), BoogieExpr::BoolLit(true))
            {
                // Trivially satisfied disjunction.
            } else if matches!(l.as_ref(), BoogieExpr::BoolLit(false)) {
                let nl_id = ensure_not_false_intro(budget, state)?;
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
            } else if matches!(r.as_ref(), BoogieExpr::BoolLit(false)) {
                let nr_id = ensure_not_false_intro(budget, state)?;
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
            } else if let Some(nl_id) = find_negation(&state.fact_ids, &state.facts, l) {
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
            progressed |= rewrite_fact_with_eq(budget, state, fid, eq_id)?;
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

fn is_arith_or_eq_fact(f: &BoogieExpr) -> bool {
    match f {
        BoogieExpr::Binary(
            BBinOp::Le | BBinOp::Lt | BBinOp::Ge | BBinOp::Gt | BBinOp::Eq,
            _,
            _,
        ) => true,
        BoogieExpr::Unary(BUnOp::Not, inner) => matches!(
            inner.as_ref(),
            BoogieExpr::Binary(BBinOp::Le | BBinOp::Lt | BBinOp::Ge | BBinOp::Gt, _, _)
        ),
        _ => false,
    }
}

fn collect_ites(
    expr: &BoogieExpr,
    fid: FactId,
    out: &mut Vec<(FactId, BoogieExpr, BoogieExpr, BoogieExpr)>,
) {
    if out.len() >= MAX_PENDING_ITEMS {
        return;
    }
    match expr {
        BoogieExpr::Ite(c, t, e) => {
            out.push((fid, (**c).clone(), (**t).clone(), (**e).clone()));
            collect_ites(c, fid, out);
            collect_ites(t, fid, out);
            collect_ites(e, fid, out);
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_ites(e, fid, out),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_ites(l, fid, out);
            collect_ites(r, fid, out);
        }
        BoogieExpr::Store(a, i, v) => {
            collect_ites(a, fid, out);
            collect_ites(i, fid, out);
            collect_ites(v, fid, out);
        }
        BoogieExpr::App(_, args) => {
            for a in args {
                collect_ites(a, fid, out);
            }
        }
        _ => {}
    }
}

fn step_ite_rules(budget: &mut Budget, state: &mut BranchState, start: usize) -> Option<bool> {
    let mut progressed = false;
    let mut candidates = std::mem::take(&mut state.pending_ites);
    for (offset, f) in state.facts[start..].iter().enumerate() {
        if candidates.len() >= MAX_PENDING_ITEMS {
            break;
        }
        if !is_decomposed_prop(f) {
            collect_ites(f, FactId(start + offset), &mut candidates);
        }
    }
    let mut remaining = Vec::new();
    for (fid, cond, then_br, else_br) in candidates {
        let pos = lookup_exact(&state.fact_ids, &state.facts, &cond);
        let neg = if pos.is_none() {
            lookup_not_exact(&state.fact_ids, &state.facts, &cond)
        } else {
            None
        };
        let (rhs, step) = if let Some(cond_id) = pos {
            (
                then_br.clone(),
                ProofStep::IteTrue {
                    cond: cond_id,
                    then_br: then_br.clone(),
                    else_br: else_br.clone(),
                },
            )
        } else if let Some(not_cond_id) = neg {
            (
                else_br.clone(),
                ProofStep::IteFalse {
                    not_cond: not_cond_id,
                    then_br: then_br.clone(),
                    else_br: else_br.clone(),
                },
            )
        } else {
            if remaining.len() < MAX_PENDING_ITEMS {
                remaining.push((fid, cond, then_br, else_br));
            }
            continue;
        };
        let lhs = BoogieExpr::Ite(Box::new(cond), Box::new(then_br), Box::new(else_br));
        if !state.emitted_ite.insert(hash_expr(&lhs)) {
            continue;
        }
        let eq = BoogieExpr::bin(BBinOp::Eq, lhs, rhs);
        let (eq_id, added) = state.add(budget, step, eq)?;
        progressed |= added;
        progressed |= rewrite_fact_with_eq(budget, state, fid, eq_id)?;
    }
    state.pending_ites = remaining;
    Some(progressed)
}

fn step_array_rules(budget: &mut Budget, state: &mut BranchState, start: usize) -> Option<bool> {
    let mut progressed = false;
    let mut array_selects = std::mem::take(&mut state.pending_selects);
    for (offset, f) in state.facts[start..].iter().enumerate() {
        if array_selects.len() >= MAX_PENDING_ITEMS {
            break;
        }
        if !is_decomposed_prop(f) {
            collect_selects(f, FactId(start + offset), &mut array_selects);
        }
    }
    let mut remaining = Vec::new();
    for (fid, arr, idx_expr) in array_selects {
        let (lhs, rhs, step) = match arr {
            BoogieExpr::Store(inner_a, write_i, write_v) if *write_i == idx_expr => {
                let lhs = BoogieExpr::Select(
                    Box::new(BoogieExpr::Store(
                        inner_a.clone(),
                        write_i.clone(),
                        write_v.clone(),
                    )),
                    Box::new(idx_expr),
                );
                let rhs = (*write_v).clone();
                let step = ProofStep::SelectStoreSame {
                    arr: *inner_a,
                    idx: *write_i,
                    val: *write_v,
                };
                (lhs, rhs, step)
            }
            BoogieExpr::Store(inner_a, write_i, write_v) => {
                let Some(neq) = find_neq_fact(&state.fact_ids, &state.facts, &write_i, &idx_expr)
                else {
                    if remaining.len() < MAX_PENDING_ITEMS {
                        remaining.push((
                            fid,
                            BoogieExpr::Store(inner_a, write_i, write_v),
                            idx_expr,
                        ));
                    }
                    continue;
                };
                let lhs = BoogieExpr::Select(
                    Box::new(BoogieExpr::Store(inner_a.clone(), write_i, write_v.clone())),
                    Box::new(idx_expr.clone()),
                );
                let rhs = BoogieExpr::Select(inner_a.clone(), Box::new(idx_expr));
                let step = ProofStep::SelectStoreDiff {
                    arr: *inner_a,
                    val: *write_v,
                    neq,
                };
                (lhs, rhs, step)
            }
            BoogieExpr::ConstArray(ks, vs, val) => {
                let lhs = BoogieExpr::Select(
                    Box::new(BoogieExpr::ConstArray(ks.clone(), vs.clone(), val.clone())),
                    Box::new(idx_expr.clone()),
                );
                let rhs = (*val).clone();
                let step = ProofStep::SelectConstArray {
                    idx_sort: ks,
                    val_sort: vs,
                    val: *val,
                    idx: idx_expr,
                };
                (lhs, rhs, step)
            }
            _ => continue,
        };
        if !state.emitted_array.insert(hash_expr(&lhs)) {
            continue;
        }
        let eq = BoogieExpr::bin(BBinOp::Eq, lhs, rhs);
        let (eq_id, added) = state.add(budget, step, eq)?;
        progressed |= added;
        progressed |= rewrite_fact_with_eq(budget, state, fid, eq_id)?;
    }
    state.pending_selects = remaining;
    Some(progressed)
}

fn collect_gated_ground_allowed(idx: &Index<'_>, state: &BranchState) -> Option<HashSet<usize>> {
    if state.gated_ground_emitted >= MAX_GATED_GROUND_AXIOMS
        || !idx.simple_axioms.iter().any(|ax| ax.gated_ground)
    {
        return None;
    }
    let mut syms: HashSet<&str> = HashSet::default();
    for f in &state.facts {
        if !is_decomposed_prop(f) {
            collect_expr_syms(f, &mut syms);
        }
    }
    let allowed = idx
        .simple_axioms
        .iter()
        .filter(|ax| ax.gated_ground && !state.instantiated.contains(&(ax.decl_idx, 0)))
        .filter(|ax| {
            let (BoogieDecl::Axiom { expr, .. }
            | BoogieDecl::Definition { expr, .. }
            | BoogieDecl::GatedAxiom { expr, .. }) = &idx.all_decls[ax.decl_idx]
            else {
                return false;
            };
            expr_shares_sym(expr, &syms)
        })
        .map(|ax| ax.decl_idx)
        .collect();
    Some(allowed)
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
    if !idx.axiom_trigger_fns.is_empty() {
        let mut new_apps: Vec<(String, Vec<BoogieExpr>)> = Vec::new();
        for f in &state.facts[start..] {
            if !is_decomposed_prop(f) {
                collect_apps(f, Some(&idx.axiom_trigger_fns), &mut new_apps);
            }
        }
        for (name, args) in new_apps {
            let bucket = state.seen_apps.entry(name).or_default();
            if bucket.len() < MAX_TRIGGER_APPS_PER_FN && !bucket.contains(&args) {
                bucket.push(args);
            }
        }
    }
    let gated_allowed = collect_gated_ground_allowed(idx, state);
    for ax in &idx.simple_axioms {
        let (BoogieDecl::Axiom { expr, .. }
        | BoogieDecl::Definition { expr, .. }
        | BoogieDecl::GatedAxiom { expr, .. }) = &idx.all_decls[ax.decl_idx]
        else {
            continue;
        };
        if ax.triggers.is_empty() {
            if ax.gated_ground {
                if state.gated_ground_emitted >= MAX_GATED_GROUND_AXIOMS {
                    continue;
                }
                if !gated_allowed
                    .as_ref()
                    .is_some_and(|set| set.contains(&ax.decl_idx))
                {
                    continue;
                }
            }
            if state.instantiated.insert((ax.decl_idx, 0)) {
                if ax.gated_ground {
                    state.gated_ground_emitted += 1;
                }
                let step = ProofStep::AxiomInst {
                    decl_idx: ax.decl_idx,
                    subst: Vec::new(),
                };
                progressed |= state.add(budget, step, expr.clone())?.1;
            }
            continue;
        }
        let BoogieExpr::Quant { body, .. } = expr else {
            continue;
        };
        let mut count = 0_usize;
        for trigger in &ax.triggers {
            if count >= MAX_INST_PER_AXIOM {
                break;
            }
            let mut bindings_list: Vec<Vec<(String, BoogieExpr)>> = Vec::new();
            let mut cur_map: HashMap<&str, BoogieExpr> = HashMap::default();
            match_trigger_group(
                trigger,
                0,
                &state.seen_apps,
                &mut cur_map,
                &mut bindings_list,
                MAX_INST_PER_AXIOM - count,
            );
            for subst in bindings_list {
                let mut h = Fnv::new();
                for (_, val) in &subst {
                    h.feed_expr(val, 0);
                }
                if !state.instantiated.insert((ax.decl_idx, h.0)) {
                    continue;
                }
                let ref_map: HashMap<&str, &BoogieExpr> =
                    subst.iter().map(|(k, v)| (k.as_str(), v)).collect();
                if let Some(inst) = subst_simple(body, &ref_map) {
                    count += 1;
                    let step = ProofStep::AxiomInst {
                        decl_idx: ax.decl_idx,
                        subst,
                    };
                    progressed |= state.add(budget, step, inst)?.1;
                }
            }
        }
    }
    Some(progressed)
}

fn match_trigger_group<'a>(
    trigger: &Trigger<'a>,
    pat_idx: usize,
    seen_apps: &HashMap<String, Vec<Vec<BoogieExpr>>>,
    cur_map: &mut HashMap<&'a str, BoogieExpr>,
    out: &mut Vec<Vec<(String, BoogieExpr)>>,
    limit: usize,
) {
    if out.len() >= limit {
        return;
    }
    if pat_idx >= trigger.patterns.len() {
        if cur_map.len() == trigger.vars.len() {
            let mut ordered = Vec::with_capacity(trigger.vars.len());
            for &v in &trigger.vars {
                if let Some(val) = cur_map.get(v) {
                    ordered.push((v.to_owned(), val.clone()));
                } else {
                    return;
                }
            }
            out.push(ordered);
        }
        return;
    }
    let (fn_name, pattern) = trigger.patterns[pat_idx];
    let Some(buckets) = seen_apps.get(fn_name) else {
        return;
    };
    for args in buckets {
        if out.len() >= limit {
            return;
        }
        let candidate = BoogieExpr::App(fn_name.to_owned(), args.clone());
        let mut local: HashMap<&str, &BoogieExpr> = HashMap::default();
        if !match_pattern(pattern, &candidate, &trigger.vars, &mut local) {
            continue;
        }
        let mut ok = true;
        let mut added: Vec<&str> = Vec::new();
        for (k, v) in local {
            if let Some(existing) = cur_map.get(k) {
                if existing != v {
                    ok = false;
                    break;
                }
            } else {
                cur_map.insert(k, v.clone());
                added.push(k);
            }
        }
        if ok {
            match_trigger_group(trigger, pat_idx + 1, seen_apps, cur_map, out, limit);
        }
        for k in added {
            cur_map.remove(k);
        }
    }
}

fn collect_expr_syms<'a>(expr: &'a BoogieExpr, out: &mut HashSet<&'a str>) {
    match expr {
        BoogieExpr::Var(n) => {
            out.insert(n.as_str());
        }
        BoogieExpr::App(n, args) => {
            out.insert(n.as_str());
            for a in args {
                collect_expr_syms(a, out);
            }
        }
        _ => for_each_child(expr, |c| collect_expr_syms(c, out)),
    }
}

fn expr_shares_sym(expr: &BoogieExpr, syms: &HashSet<&str>) -> bool {
    match expr {
        BoogieExpr::Var(n) => syms.contains(n.as_str()),
        BoogieExpr::App(n, args) => {
            syms.contains(n.as_str()) || args.iter().any(|a| expr_shares_sym(a, syms))
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => expr_shares_sym(e, syms),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            expr_shares_sym(l, syms) || expr_shares_sym(r, syms)
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            expr_shares_sym(c, syms) || expr_shares_sym(t, syms) || expr_shares_sym(e, syms)
        }
        _ => false,
    }
}

fn is_clearly_bool_expr(expr: &BoogieExpr) -> bool {
    matches!(
        expr,
        BoogieExpr::BoolLit(_)
            | BoogieExpr::Unary(BUnOp::Not, _)
            | BoogieExpr::Binary(
                BBinOp::And
                    | BBinOp::Or
                    | BBinOp::Implies
                    | BBinOp::Equiv
                    | BBinOp::Eq
                    | BBinOp::Neq
                    | BBinOp::Lt
                    | BBinOp::Le
                    | BBinOp::Gt
                    | BBinOp::Ge,
                _,
                _
            )
    )
}

fn ensure_true_intro(budget: &mut Budget, state: &mut BranchState) -> Option<FactId> {
    if let Some(id) = state.true_fact {
        return Some(id);
    }
    if let Some(id) = lookup_exact(&state.fact_ids, &state.facts, &BoogieExpr::BoolLit(true)) {
        state.true_fact = Some(id);
        return Some(id);
    }
    let id = state
        .add(budget, ProofStep::TrueIntro, BoogieExpr::BoolLit(true))?
        .0;
    state.true_fact = Some(id);
    Some(id)
}

fn ensure_not_false_intro(budget: &mut Budget, state: &mut BranchState) -> Option<FactId> {
    if let Some(id) = state.not_false_fact {
        return Some(id);
    }
    let expr = BoogieExpr::not(BoogieExpr::BoolLit(false));
    if let Some(id) = lookup_exact(&state.fact_ids, &state.facts, &expr) {
        state.not_false_fact = Some(id);
        return Some(id);
    }
    let id = state.add(budget, ProofStep::NotFalseIntro, expr)?.0;
    state.not_false_fact = Some(id);
    Some(id)
}

fn can_prove_conj(expr: &BoogieExpr, state: &BranchState, depth: usize) -> bool {
    if matches!(expr, BoogieExpr::BoolLit(true)) {
        return true;
    }
    if lookup_exact(&state.fact_ids, &state.facts, expr).is_some() {
        return true;
    }
    if depth == 0 {
        return false;
    }
    if let BoogieExpr::Binary(BBinOp::And, l, r) = expr {
        return can_prove_conj(l, state, depth - 1) && can_prove_conj(r, state, depth - 1);
    }
    false
}

fn ensure_conj_fact(
    expr: &BoogieExpr,
    budget: &mut Budget,
    state: &mut BranchState,
    depth: usize,
) -> Option<FactId> {
    if matches!(expr, BoogieExpr::BoolLit(true)) {
        return ensure_true_intro(budget, state);
    }
    if let Some(id) = lookup_exact(&state.fact_ids, &state.facts, expr) {
        return Some(id);
    }
    if depth == 0 {
        return None;
    }
    if let BoogieExpr::Binary(BBinOp::And, l, r) = expr {
        let lid = ensure_conj_fact(l, budget, state, depth - 1)?;
        let rid = ensure_conj_fact(r, budget, state, depth - 1)?;
        return Some(
            state
                .add(
                    budget,
                    ProofStep::AndIntro {
                        left: lid,
                        right: rid,
                    },
                    expr.clone(),
                )?
                .0,
        );
    }
    None
}

fn apply_not_equiv_rules(
    budget: &mut Budget,
    state: &mut BranchState,
    cur_id: FactId,
    l: &BoogieExpr,
    r: &BoogieExpr,
) -> Option<bool> {
    let mut progressed = false;
    if let Some(lid) = lookup_exact(&state.fact_ids, &state.facts, l) {
        progressed |= state
            .add(
                budget,
                ProofStep::NotEquivElim {
                    neq: cur_id,
                    lhs: lid,
                },
                BoogieExpr::not(r.clone()),
            )?
            .1;
    }
    if let Some(rid) = lookup_exact(&state.fact_ids, &state.facts, r) {
        progressed |= state
            .add(
                budget,
                ProofStep::NotEquivElimRev {
                    neq: cur_id,
                    rhs: rid,
                },
                BoogieExpr::not(l.clone()),
            )?
            .1;
    }
    if let Some(nl_id) = find_negation(&state.fact_ids, &state.facts, l) {
        progressed |= state
            .add(
                budget,
                ProofStep::NotEquivElimNeg {
                    neq: cur_id,
                    not_lhs: nl_id,
                },
                r.clone(),
            )?
            .1;
    }
    if let Some(nr_id) = find_negation(&state.fact_ids, &state.facts, r) {
        progressed |= state
            .add(
                budget,
                ProofStep::NotEquivElimNegRev {
                    neq: cur_id,
                    not_rhs: nr_id,
                },
                l.clone(),
            )?
            .1;
    }
    Some(progressed)
}

fn step_eq_rewrites(idx: &Index<'_>, budget: &mut Budget, state: &mut BranchState) -> Option<bool> {
    if state.facts.len() > 128 {
        return Some(false);
    }
    let mut progressed = false;
    let mut eq_rewrites: Vec<(FactId, BoogieExpr, BoogieExpr, bool)> = Vec::new();
    for (fi, f) in state.facts.iter().enumerate() {
        if eq_rewrites.len() >= 16 {
            break;
        }
        if is_decomposed_prop(f) {
            continue;
        }
        if let BoogieExpr::Binary(BBinOp::Eq, l, r) = f {
            let l_sz = expr_size(l);
            let r_sz = expr_size(r);
            match (l.as_ref(), r.as_ref()) {
                (BoogieExpr::App(_, _), _)
                    if !expr_contains_sub(r, l) && r_sz < l_sz && r_sz <= 64 =>
                {
                    eq_rewrites.push((FactId(fi), (**l).clone(), (**r).clone(), true));
                }
                (BoogieExpr::Var(v), _)
                    if !idx.bool_def_idx.contains_key(v.as_str())
                        && !matches!(r.as_ref(), BoogieExpr::Var(_))
                        && !expr_contains_sub(r, l)
                        && r_sz <= 64 =>
                {
                    eq_rewrites.push((FactId(fi), (**l).clone(), (**r).clone(), r_sz < l_sz));
                }
                _ => {}
            }
        }
    }
    let cur_fact_count = state.facts.len();
    for (eq_id, lhs, rhs, size_reducing) in eq_rewrites {
        let rhs_small = expr_size(&rhs) <= 16;
        for fi in 0..cur_fact_count {
            if fi == eq_id.0 {
                continue;
            }
            let target = &state.facts[fi];
            if is_decomposed_prop(target) {
                continue;
            }
            let t_sz = expr_size(target);
            let allowed = if size_reducing {
                t_sz <= 128
            } else {
                (is_ineq_or_not_ineq(target) && t_sz <= 128)
                    || (rhs_small && t_sz <= 96 && is_rewritable_bool_target(target))
            };
            if !allowed {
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

fn is_rewritable_bool_target(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::App(_, _) | BoogieExpr::Binary(BBinOp::And | BBinOp::Or, _, _) => true,
        BoogieExpr::Unary(BUnOp::Not, inner) => matches!(
            inner.as_ref(),
            BoogieExpr::App(_, _) | BoogieExpr::Binary(BBinOp::And | BBinOp::Or, _, _)
        ),
        _ => false,
    }
}

fn ensure_bool_def(
    idx: &Index<'_>,
    def_idx: usize,
    state: &mut BranchState,
    budget: &mut Budget,
) -> Option<FactId> {
    if let Some(&fid) = state.bool_def_fact.get(&def_idx) {
        return Some(fid);
    }
    if !budget.take_step() {
        return None;
    }
    let (name, expr) = &idx.plan.bool_defs[def_idx];
    let eq = BoogieExpr::bin(BBinOp::Eq, BoogieExpr::Var(name.clone()), expr.clone());
    let fid = state.push(ProofStep::BoolDef { def_idx }, eq);
    state.bool_def_fact.insert(def_idx, fid);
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

/// Exact proof-replaying EUF contradiction checker (with one-step congruence closure).
#[allow(clippy::too_many_lines)]
fn try_euf_contradiction(state: &mut BranchState, budget: &mut Budget) -> Option<RefutationEnd> {
    type FnAppEntry = (u64, Vec<u64>, Vec<BoogieExpr>);
    let mut eq_count = 0_usize;
    let mut neq_count = 0_usize;
    for f in &state.facts {
        if is_decomposed_prop(f) {
            continue;
        }
        match f {
            BoogieExpr::Binary(BBinOp::Eq, _, _) => eq_count += 1,
            BoogieExpr::Binary(BBinOp::Neq, _, _) => neq_count += 1,
            BoogieExpr::Unary(BUnOp::Not, inner)
                if matches!(inner.as_ref(), BoogieExpr::Binary(BBinOp::Eq, _, _)) =>
            {
                neq_count += 1;
            }
            _ => {}
        }
    }
    if eq_count == 0 || neq_count == 0 || (eq_count, neq_count) == state.last_euf_counts {
        return None;
    }
    state.last_euf_counts = (eq_count, neq_count);

    let mut adj: HashMap<u64, Vec<(u64, BoogieExpr, FactId, bool)>> = HashMap::default();
    let mut uf: HashMap<u64, u64> = HashMap::default();
    let mut neqs: Vec<(FactId, BoogieExpr, BoogieExpr, bool)> = Vec::new();
    let mut added_eqs = 0_usize;

    let uf_find = |uf: &mut HashMap<u64, u64>, mut x: u64| -> u64 {
        let mut root = x;
        while let Some(&p) = uf.get(&root) {
            if p == root {
                break;
            }
            root = p;
        }
        while let Some(&p) = uf.get(&x) {
            if p == root {
                break;
            }
            uf.insert(x, root);
            x = p;
        }
        root
    };
    let uf_union = |uf: &mut HashMap<u64, u64>, a: u64, b: u64| {
        let ra = uf_find(uf, a);
        let rb = uf_find(uf, b);
        if ra != rb {
            uf.insert(ra, rb);
        }
    };

    for (fi, f) in state.facts.iter().enumerate() {
        if is_decomposed_prop(f) {
            continue;
        }
        match f {
            BoogieExpr::Binary(BBinOp::Eq, l, r) if added_eqs < MAX_EUF_EQS => {
                added_eqs += 1;
                let lk = hash_expr(l);
                let rk = hash_expr(r);
                uf.entry(lk).or_insert(lk);
                uf.entry(rk).or_insert(rk);
                uf_union(&mut uf, lk, rk);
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
    for f in &state.facts {
        if !is_decomposed_prop(f) {
            collect_apps(f, None, &mut apps);
        }
    }

    // Precompute app hash and per-arg hashes once so the congruence loop never
    // re-hashes or clones BoogieExprs unless every argument already matches in UF.
    let mut by_fn: Vec<(String, Vec<FnAppEntry>)> = Vec::new();
    let mut fn_slots: HashMap<String, usize> = HashMap::default();
    let mut seen_app_keys: HashSet<u64> = HashSet::default();
    for (name, args) in apps {
        if args.is_empty() {
            continue;
        }
        let arg_hashes: Vec<u64> = args.iter().map(hash_expr).collect();
        let app_key = {
            let mut h = Fnv::new();
            h.write_u8(8);
            h.write_str(&name);
            h.write_usize(args.len());
            for &ah in &arg_hashes {
                h.write_u64(ah);
            }
            h.0
        };
        if seen_app_keys.insert(app_key) {
            let slot = *fn_slots.entry(name).or_insert_with_key(|name| {
                by_fn.push((name.clone(), Vec::new()));
                by_fn.len() - 1
            });
            let list = &mut by_fn[slot].1;
            if list.len() < MAX_APPS_PER_FN {
                list.push((app_key, arg_hashes, args));
            }
        }
    }
    // Iterate up to 2 rounds; pre-check argument UF equivalence using hashes only before
    // emitting any Refl / bfs_eq_path / Congruence proof steps.
    for _round in 0..2 {
        let mut merged_any = false;
        for (func, arg_lists) in by_fn.iter().rev() {
            for i in 0..arg_lists.len() {
                for j in (i + 1)..arg_lists.len() {
                    let (lk, ref ah_a, ref a) = arg_lists[i];
                    let (rk, ref ah_b, ref b) = arg_lists[j];
                    if a.len() != b.len() {
                        continue;
                    }
                    if uf.contains_key(&lk)
                        && uf.contains_key(&rk)
                        && uf_find(&mut uf, lk) == uf_find(&mut uf, rk)
                    {
                        continue;
                    }
                    // Fast zero-alloc UF pre-check on argument hashes.
                    let all_equiv = ah_a
                        .iter()
                        .zip(ah_b.iter())
                        .zip(a.iter().zip(b.iter()))
                        .all(|((&ek_a, &ek_b), (ea, eb))| {
                            (ek_a == ek_b && ea == eb)
                                || (uf.contains_key(&ek_a)
                                    && uf.contains_key(&ek_b)
                                    && uf_find(&mut uf, ek_a) == uf_find(&mut uf, ek_b))
                        });
                    if !all_equiv {
                        continue;
                    }
                    let mut all_eq = true;
                    let mut eq_fids = Vec::with_capacity(a.len());
                    for ((&ek_a, &ek_b), (ea, eb)) in
                        ah_a.iter().zip(ah_b.iter()).zip(a.iter().zip(b.iter()))
                    {
                        if ek_a == ek_b && ea == eb {
                            let refl = BoogieExpr::bin(BBinOp::Eq, ea.clone(), ea.clone());
                            let rid = state.add(budget, ProofStep::Refl(ea.clone()), refl)?.0;
                            eq_fids.push(rid);
                        } else if let Some(path) = bfs_eq_path(&adj, ek_a, ek_b) {
                            let Some(eid) = replay_eq_path(ea, path, state, budget) else {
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
                        let lhs_app = BoogieExpr::App(func.clone(), a.clone());
                        let rhs_app = BoogieExpr::App(func.clone(), b.clone());
                        let eq_expr = BoogieExpr::bin(BBinOp::Eq, lhs_app.clone(), rhs_app.clone());
                        let congruence = ProofStep::Congruence {
                            func: func.clone(),
                            eqs: eq_fids,
                        };
                        let cid = state.add(budget, congruence, eq_expr)?.0;
                        uf.entry(lk).or_insert(lk);
                        uf.entry(rk).or_insert(rk);
                        uf_union(&mut uf, lk, rk);
                        adj.entry(lk).or_default().push((rk, rhs_app, cid, false));
                        adj.entry(rk).or_default().push((lk, lhs_app, cid, true));
                        merged_any = true;
                    }
                }
            }
        }
        if !merged_any {
            break;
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
        if !uf.contains_key(&lk)
            || !uf.contains_key(&rk)
            || uf_find(&mut uf, lk) != uf_find(&mut uf, rk)
        {
            continue;
        }
        if let Some(path) = bfs_eq_path(&adj, lk, rk) {
            let eq_id = replay_eq_path(&lhs, path, state, budget)?;
            if is_distinct {
                let target_rw = replace_sub(&state.facts[neq_id.0], &lhs, &rhs);
                let expected_rw = BoogieExpr::bin(BBinOp::Neq, rhs.clone(), rhs);
                if target_rw == expected_rw {
                    let subst = ProofStep::SubstFact {
                        fact: neq_id,
                        eq: eq_id,
                    };
                    let rewritten = state.add(budget, subst, expected_rw)?.0;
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

fn replay_eq_path(
    start_expr: &BoogieExpr,
    path: Vec<(BoogieExpr, FactId, bool)>,
    state: &mut BranchState,
    budget: &mut Budget,
) -> Option<FactId> {
    let mut cur_id: Option<FactId> = None;
    let mut cur_expr = start_expr.clone();
    for (next_expr, edge_fid, flip) in path {
        let step_eq = if flip {
            let sym_expr = BoogieExpr::bin(BBinOp::Eq, cur_expr.clone(), next_expr.clone());
            state.add(budget, ProofStep::Sym(edge_fid), sym_expr)?.0
        } else {
            edge_fid
        };
        cur_id = match cur_id {
            None => Some(step_eq),
            Some(prev) => {
                let trans_expr = BoogieExpr::bin(BBinOp::Eq, start_expr.clone(), next_expr.clone());
                let trans = ProofStep::Trans {
                    left: prev,
                    right: step_eq,
                };
                Some(state.add(budget, trans, trans_expr)?.0)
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
    let mut visited: HashSet<u64> = HashSet::default();
    let mut parent: HashMap<u64, (u64, BoogieExpr, FactId, bool)> = HashMap::default();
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
    /// The single uninterpreted term `expr` with coefficient one.
    fn atom(expr: &BoogieExpr) -> Self {
        Self {
            coeffs: BTreeMap::from([(hash_expr(expr), 1)]),
            constant: 0,
        }
    }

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

#[allow(clippy::too_many_lines)]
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
    // Pairwise opposing scaled cancellation: m1 * l1 + m2 * l2 cancels all vars with c > 0.
    for i in 0..ineqs.len() {
        for j in (i + 1)..ineqs.len() {
            let (id1, ref l1) = ineqs[i];
            let (id2, ref l2) = ineqs[j];
            if l1.coeffs.len() == l2.coeffs.len()
                && !l1.coeffs.is_empty()
                && let Some((m1, m2)) = scaled_opposite_pair(l1, l2)
            {
                return Some(vec![(id1, m1), (id2, m2)]);
            }
        }
    }
    // Difference-logic negative cycle detection (Bellman-Ford): x - y + c <= 0  <=>  x <= y - c.
    let mut nodes: HashMap<u64, usize> = HashMap::default();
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
    // Exact Dual Simplex fallback incorporating both inequalities and linear equalities.
    let mut constraints: Vec<LinConstraint> = ineqs
        .into_iter()
        .map(|(fact_id, lin)| LinConstraint {
            fact_id,
            coeffs: lin.coeffs,
            constant: lin.constant,
            is_eq: false,
        })
        .collect();
    for (fi, f) in facts.iter().enumerate() {
        if let BoogieExpr::Binary(BBinOp::Eq, l, r) = f
            && let (Some(mut fl), Some(fr)) = (expr_to_lin(l), expr_to_lin(r))
            && fl.add_scaled(&fr, -1).is_some()
            && !fl.coeffs.is_empty()
        {
            constraints.push(LinConstraint {
                fact_id: FactId(fi),
                coeffs: fl.coeffs,
                constant: fl.constant,
                is_eq: true,
            });
        }
    }
    find_simplex_farkas(&constraints)
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn scaled_opposite_pair(l1: &Lin, l2: &Lin) -> Option<(i128, i128)> {
    let (&k0, &v1) = l1.coeffs.iter().next()?;
    let v2 = *l2.coeffs.get(&k0)?;
    if v1 == 0 || v2 == 0 || (v1 > 0) == (v2 > 0) {
        return None;
    }
    let g = gcd_u128(v1.unsigned_abs(), v2.unsigned_abs());
    let m1 = i128::try_from(v2.unsigned_abs() / g).ok()?;
    let m2 = i128::try_from(v1.unsigned_abs() / g).ok()?;
    for (k, &a) in &l1.coeffs {
        let b = *l2.coeffs.get(k)?;
        if a.checked_mul(m1)?.checked_add(b.checked_mul(m2)?)? != 0 {
            return None;
        }
    }
    let c = l1
        .constant
        .checked_mul(m1)?
        .checked_add(l2.constant.checked_mul(m2)?)?;
    (c > 0).then_some((m1, m2))
}

fn find_first_ite_cond(expr: &BoogieExpr) -> Option<BoogieExpr> {
    if is_decomposed_prop(expr) {
        return None;
    }
    match expr {
        BoogieExpr::Ite(c, _, _) => Some((**c).clone()),
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => find_first_ite_cond(e),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            find_first_ite_cond(l).or_else(|| find_first_ite_cond(r))
        }
        BoogieExpr::Store(a, i, v) => find_first_ite_cond(a)
            .or_else(|| find_first_ite_cond(i))
            .or_else(|| find_first_ite_cond(v)),
        BoogieExpr::App(_, args) => args.iter().find_map(find_first_ite_cond),
        _ => None,
    }
}

fn fact_to_lin(idx: &Index<'_>, fact: &BoogieExpr) -> Option<Lin> {
    let (op, l, r) = match fact {
        BoogieExpr::Unary(BUnOp::Not, inner) => {
            let BoogieExpr::Binary(op, l, r) = inner.as_ref() else {
                return None;
            };
            let complement = match op {
                BBinOp::Le => BBinOp::Gt,
                BBinOp::Lt => BBinOp::Ge,
                BBinOp::Ge => BBinOp::Lt,
                BBinOp::Gt => BBinOp::Le,
                _ => return None,
            };
            (complement, l, r)
        }
        BoogieExpr::Binary(op, l, r) => (*op, l, r),
        _ => return None,
    };
    // `lo <= hi`, or `lo < hi` which tightens to `lo + 1 <= hi` over Int only.
    let (lo, hi, strict) = match op {
        BBinOp::Le => (l, r, false),
        BBinOp::Ge => (r, l, false),
        BBinOp::Lt => (l, r, true),
        BBinOp::Gt => (r, l, true),
        _ => return None,
    };
    if strict && !(idx.is_provably_int(l) && idx.is_provably_int(r)) {
        return None;
    }
    let mut out = expr_to_lin(lo)?;
    out.add_scaled(&expr_to_lin(hi)?, -1)?;
    if strict {
        out.constant = out.constant.checked_add(1)?;
    }
    Some(out)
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
            for (literal, factor) in [(l, r), (r, l)] {
                if let Some(k) = as_int_const(literal) {
                    let mut out = Lin::default();
                    out.add_scaled(&expr_to_lin(factor)?, k)?;
                    return Some(out);
                }
            }
            Some(Lin::atom(expr))
        }
        BoogieExpr::Var(_) | BoogieExpr::App(_, _) | BoogieExpr::Select(_, _) => {
            Some(Lin::atom(expr))
        }
        _ => None,
    }
}

fn as_int_const(expr: &BoogieExpr) -> Option<i128> {
    match expr {
        BoogieExpr::IntLit(s) => s.parse::<i128>().ok(),
        BoogieExpr::Unary(BUnOp::Neg, inner) => as_int_const(inner)?.checked_neg(),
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
                } else if let (Some((lv, lw)), Some((rv, rw))) =
                    (eval_if_ground_bv(l, d), eval_if_ground_bv(r, d))
                {
                    (lw == rw).then_some(lv == rv)
                } else {
                    Some(eval_if_ground_int(l, d)? == eval_if_ground_int(r, d)?)
                }
            }
            BBinOp::Neq => {
                if let (Some(lb), Some(rb)) = (eval_if_ground_bool(l, d), eval_if_ground_bool(r, d))
                {
                    Some(lb != rb)
                } else if let (Some((lv, lw)), Some((rv, rw))) =
                    (eval_if_ground_bv(l, d), eval_if_ground_bv(r, d))
                {
                    (lw == rw).then_some(lv != rv)
                } else {
                    Some(eval_if_ground_int(l, d)? != eval_if_ground_int(r, d)?)
                }
            }
            BBinOp::Lt => Some(eval_if_ground_int(l, d)? < eval_if_ground_int(r, d)?),
            BBinOp::Le => Some(eval_if_ground_int(l, d)? <= eval_if_ground_int(r, d)?),
            BBinOp::Gt => Some(eval_if_ground_int(l, d)? > eval_if_ground_int(r, d)?),
            BBinOp::Ge => Some(eval_if_ground_int(l, d)? >= eval_if_ground_int(r, d)?),
            BBinOp::BvULt => {
                let ((lv, lw), (rv, rw)) = (eval_if_ground_bv(l, d)?, eval_if_ground_bv(r, d)?);
                (lw == rw).then_some(lv < rv)
            }
            BBinOp::BvULe => {
                let ((lv, lw), (rv, rw)) = (eval_if_ground_bv(l, d)?, eval_if_ground_bv(r, d)?);
                (lw == rw).then_some(lv <= rv)
            }
            BBinOp::BvUGt => {
                let ((lv, lw), (rv, rw)) = (eval_if_ground_bv(l, d)?, eval_if_ground_bv(r, d)?);
                (lw == rw).then_some(lv > rv)
            }
            BBinOp::BvUGe => {
                let ((lv, lw), (rv, rw)) = (eval_if_ground_bv(l, d)?, eval_if_ground_bv(r, d)?);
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

fn eval_if_ground_bv(expr: &BoogieExpr, depth: usize) -> Option<(u128, u32)> {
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
            let iv = eval_if_ground_int(inner, d)?;
            let bits = u128::try_from(iv).ok()?;
            Some((bits & mask, *width))
        }
        BoogieExpr::Binary(op, l, r) => {
            let ((lv, lw), (rv, rw)) = (eval_if_ground_bv(l, d)?, eval_if_ground_bv(r, d)?);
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

fn eval_if_ground_int(expr: &BoogieExpr, depth: usize) -> Option<i128> {
    if depth > MAX_EVAL_DEPTH {
        return None;
    }
    let d = depth + 1;
    match expr {
        BoogieExpr::IntLit(s) => s.parse::<i128>().ok(),
        BoogieExpr::BvToInt(inner) => {
            let (val, _) = eval_if_ground_bv(inner, d)?;
            i128::try_from(val).ok()
        }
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
    let applied = match expr {
        BoogieExpr::Var(n) => Some((n, &[][..])),
        BoogieExpr::App(n, args) => Some((n, args.as_slice())),
        _ => None,
    };
    if let Some((n, args)) = applied
        && let Some(&(di, arity)) = idx.define_funs.get(n.as_str())
        && arity == args.len()
    {
        out.push((fid, di, args.to_vec()));
    }
    for_each_child(expr, |child| collect_define_fun_apps(child, fid, idx, out));
}

fn collect_unique_consts_owned(
    expr: &BoogieExpr,
    idx: &Index<'_>,
    seen: &mut HashSet<String>,
    out: &mut Vec<(usize, BoogieSort, String)>,
) {
    let constant = match expr {
        BoogieExpr::Var(n) => Some(n),
        BoogieExpr::App(n, args) if args.is_empty() => Some(n),
        _ => None,
    };
    if let Some(n) = constant
        && let Some(&(di, sort)) = idx.unique_consts.get(n.as_str())
        && seen.insert(n.clone())
    {
        out.push((di, sort.clone(), n.clone()));
    }
    for_each_child(expr, |child| {
        collect_unique_consts_owned(child, idx, seen, out);
    });
}

fn collect_selects(
    expr: &BoogieExpr,
    fid: FactId,
    out: &mut Vec<(FactId, BoogieExpr, BoogieExpr)>,
) {
    if let BoogieExpr::Select(a, i) = expr {
        out.push((fid, (**a).clone(), (**i).clone()));
    }
    for_each_child(expr, |child| collect_selects(child, fid, out));
}

/// Collect every application, or with `allowed` only those of the named functions.
fn collect_apps(
    expr: &BoogieExpr,
    allowed: Option<&HashSet<&str>>,
    out: &mut Vec<(String, Vec<BoogieExpr>)>,
) {
    if let BoogieExpr::App(n, args) = expr
        && allowed.is_none_or(|names| names.contains(n.as_str()))
    {
        out.push((n.clone(), args.clone()));
    }
    for_each_child(expr, |child| collect_apps(child, allowed, out));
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
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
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
    let mut size = 1;
    for_each_child(expr, |child| size += expr_size(child));
    size
}

fn expr_contains_sub(expr: &BoogieExpr, needle: &BoogieExpr) -> bool {
    let mut found = expr == needle;
    if !found {
        for_each_child(expr, |child| {
            found = found || expr_contains_sub(child, needle);
        });
    }
    found
}
