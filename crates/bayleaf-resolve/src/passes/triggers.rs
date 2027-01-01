//! The warnings of Dafny about quantifiers without a trigger, and about matching loops.
//!
//! This does the same steps as Dafny's `ComprehensionTriggerGenerator`, only to find these warnings.
//! The triggers for the solver come from `bayleaf-rewrite`. Equal expressions have equal numbers in
//! a [`Pool`], so a comparison of two expressions is a comparison of two numbers.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::mem::{Discriminant, discriminant};
use std::rc::Rc;

use bayleaf_core::{Diagnostic, FastHashMap as HashMap, FastHashSet as HashSet, Span};
use bayleaf_syntax::{BinOp, CompKind, FunctionKind, MethodKind, QuantKind, UnOp};

use super::warnings::reads_heap;
use crate::model::hir::{
    MapMemberKind, MethodHir, SpecClauseHir, TypedAssignLhs, TypedAssignRhs, TypedCalcLine,
    TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, LocalId, Ty};
use crate::model::visitor::{HirVisitor, guard_vars, walk_expr, walk_stmt};

pub use crate::model::scope::TriggerAttrs;

type Id = u32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Class {
    /// Can be a trigger.
    Candidate,
    /// Can be a trigger, but Dafny takes another one if possible.
    Arithmetic,
    /// Has variables of its own, so its terms with these variables stay inside.
    Binder,
    Match,
    Old,
    /// Cannot be in a trigger.
    Killer,
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Head {
    Local(LocalId),
    Not,
    And,
    Or,
    Implies,
    True,
    False,
    Eq,
    Quantifier(QuantKind),
    Kind(Discriminant<TypedExprKind>),
    IntLit(String),
    RealLit(String),
    CharLit(String),
    StringLit(String),
    This,
    Null,
    Const(DefId),
    SetDisplay(bool),
    TupleIndex(usize),
    DtCtor(Discriminant<TypedExprKind>, DefId, usize),
    DtDestr(DefId, String),
    FieldRead(Option<DefId>, String),
    ArrayLength(usize),
    MapMember(Discriminant<MapMemberKind>),
    Call(DefId, Vec<Ty>, Vec<Ty>),
    Slice(bool, bool),
    Cast(Ty),
    Old(Option<String>),
    NegLit,
    Comp(Discriminant<TypedExprKind>, Discriminant<CompKind>),
    Bin(Discriminant<BinOp>),
    CountInMultiset,
    Unsplittable(Box<Self>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Node {
    head: Head,
    class: Class,
    parts: Vec<Id>,
    /// The variables that a binder or a pattern declares.
    declared: Vec<LocalId>,
    /// The form of the node in a trigger, and whether this form can be in another trigger.
    prepared: Option<(Id, bool)>,
}

#[derive(Debug, Clone)]
struct Term {
    expr: Id,
    vars: Rc<BTreeSet<LocalId>>,
    is_arithmetic: bool,
}

struct Annotation {
    is_killer: bool,
    vars: Rc<BTreeSet<LocalId>>,
    /// The terms that a quantifier around this expression can use.
    exported: Vec<Term>,
}

/// Dafny's `TriggerTermSet`. Copies of a set share the variables of each term, as in Dafny.
#[derive(Clone, Default)]
struct TermSet {
    terms: Vec<usize>,
    vars: BTreeSet<LocalId>,
    owner: HashMap<LocalId, usize>,
    owned: HashMap<usize, Rc<RefCell<BTreeSet<LocalId>>>>,
}

impl TermSet {
    /// `None` if one of the terms is not necessary.
    fn with(&self, index: usize, new_vars: &BTreeSet<LocalId>) -> Option<Self> {
        let mut copy = self.clone();
        copy.terms.push(index);
        let mut is_redundant = new_vars.iter().all(|v| self.vars.contains(v));
        copy.vars.extend(new_vars);
        let mut owned = BTreeSet::new();
        for var in new_vars {
            if let Some(owner) = copy.owner.get(var) {
                if let Some(vars) = copy.owned.get(owner) {
                    let mut vars = vars.borrow_mut();
                    vars.remove(var);
                    is_redundant |= vars.is_empty();
                }
            } else {
                owned.insert(*var);
                copy.owner.insert(*var, index);
            }
        }
        copy.owned.insert(index, Rc::new(RefCell::new(owned)));
        (!is_redundant).then_some(copy)
    }
}

fn for_each_set(from: usize, vars: &[BTreeSet<LocalId>], found: &mut dyn FnMut(&TermSet)) {
    let Some(new_vars) = vars.get(from) else {
        return found(&TermSet::default());
    };
    for_each_set(from + 1, vars, &mut |set| {
        if let Some(larger) = set.with(from, new_vars) {
            found(&larger);
        }
        found(set);
    });
}

/// Minimal trigger covers when each term mentions exactly one binder.
///
/// Grouping the alternatives avoids enumerating the subsets of a unique cover.
pub fn singleton_covers<T: Clone>(
    count: usize,
    terms: impl Iterator<Item = (LocalId, T)>,
) -> Vec<Vec<T>> {
    const MAX_PRODUCT_TERMS: usize = 4096;
    let mut slots = HashMap::default();
    let mut choices: Vec<Vec<T>> = Vec::new();
    for (binder, term) in terms {
        let index = *slots.entry(binder).or_insert_with(|| {
            choices.push(Vec::new());
            choices.len() - 1
        });
        choices[index].push(term);
    }
    if count == 0 || choices.len() != count {
        return Vec::new();
    }
    // Cloning the product into the VC is exponential in the number of
    // binders. Retain a single complete cover for very large products.
    // This affects instantiation only, never the body of the quantifier.
    let size = choices
        .iter()
        .try_fold(count, |n, terms| n.checked_mul(terms.len()));
    if size.is_none_or(|n| n > MAX_PRODUCT_TERMS) {
        return vec![
            choices
                .into_iter()
                .filter_map(|terms| terms.into_iter().next())
                .collect(),
        ];
    }
    let mut groups = vec![Vec::new()];
    for terms in choices {
        let mut next = Vec::new();
        for group in &groups {
            for term in &terms {
                let mut extended = group.clone();
                extended.push(term.clone());
                next.push(extended);
            }
        }
        groups = next;
    }
    groups
}

/// One part of a split quantifier.
#[derive(Clone)]
struct Part {
    bound: Vec<LocalId>,
    range: Id,
    terms: Vec<Id>,
    candidates: Vec<Vec<Term>>,
    looping: Vec<Id>,
    has_safe_trigger: bool,
}

#[derive(Default)]
struct Pool {
    nodes: Vec<Node>,
    ids: HashMap<Node, Id>,
    annotations: HashMap<Id, Rc<Annotation>>,
    new_locals: u32,
}

impl Pool {
    fn add(&mut self, node: Node) -> Id {
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        let id = Id::try_from(self.nodes.len()).unwrap_or(Id::MAX);
        self.nodes.push(node.clone());
        self.ids.insert(node, id);
        id
    }

    fn plain(&mut self, head: Head, class: Class, parts: Vec<Id>) -> Id {
        self.add(Node {
            head,
            class,
            parts,
            declared: Vec::new(),
            prepared: None,
        })
    }

    fn node(&self, id: Id) -> &Node {
        &self.nodes[id as usize]
    }

    fn is_candidate(&self, id: Id) -> bool {
        matches!(
            self.node(id).class,
            Class::Candidate | Class::Arithmetic | Class::Old
        )
    }

    fn prepare(&self, id: Id) -> (Id, bool) {
        self.node(id).prepared.unwrap_or((id, false))
    }

    fn annotate(&mut self, id: Id) -> Rc<Annotation> {
        if let Some(found) = self.annotations.get(&id) {
            return Rc::clone(found);
        }
        let node = self.node(id).clone();
        let mut vars = BTreeSet::new();
        let mut is_killer = false;
        let mut terms = Vec::new();
        for &part in &node.parts {
            let part = self.annotate(part);
            vars.extend(part.vars.iter().copied());
            is_killer |= part.is_killer;
            terms.extend(part.exported.iter().cloned());
        }
        if let Head::Local(local) = node.head {
            vars.insert(local);
        }
        if node.class == Class::Old {
            for term in &mut terms {
                term.expr = self.in_old(id, term.expr);
            }
        }
        let vars = Rc::new(vars);
        match node.class {
            Class::Candidate | Class::Arithmetic | Class::Old => {
                let (expr, prepared_is_killer) = self.prepare(id);
                if !is_killer {
                    terms.push(Term {
                        expr,
                        vars: Rc::clone(&vars),
                        is_arithmetic: node.class == Class::Arithmetic,
                    });
                }
                is_killer |= prepared_is_killer;
            }
            Class::Binder => {
                is_killer = true;
                terms.retain(|term| !node.declared.iter().any(|v| term.vars.contains(v)));
            }
            Class::Match => {
                is_killer = true;
                terms.retain(|term| node.declared.iter().any(|v| !term.vars.contains(v)));
            }
            Class::Killer => is_killer = true,
            Class::Other => {}
        }
        let annotation = Rc::new(Annotation {
            is_killer,
            vars,
            exported: terms,
        });
        self.annotations.insert(id, Rc::clone(&annotation));
        annotation
    }

    /// The expression as a part of the expression `old`.
    fn in_old(&mut self, old: Id, expr: Id) -> Id {
        if matches!(self.node(expr).head, Head::Local(_)) {
            return expr;
        }
        let old = self.node(old).clone();
        self.plain(old.head, Class::Old, vec![expr])
    }

    /// All expressions in `id`, each one before the expression that contains it.
    fn subterms(&mut self, id: Id, found: &mut Vec<Id>, seen: &mut HashSet<Id>) {
        if seen.contains(&id) {
            return;
        }
        let node = self.node(id).clone();
        if node.class == Class::Old {
            let mut inner = Vec::new();
            for part in node.parts {
                self.subterms(part, &mut inner, &mut HashSet::default());
            }
            for expr in inner {
                let expr = self.in_old(id, expr);
                if seen.insert(expr) {
                    found.push(expr);
                }
            }
        } else {
            for part in node.parts {
                self.subterms(part, found, seen);
            }
        }
        if seen.insert(id) {
            found.push(id);
        }
    }

    /// Is there a value for each variable in `holes` that makes `pattern` equal to `expr`?
    fn matches(
        &self,
        expr: Id,
        pattern: Id,
        holes: &[LocalId],
        bindings: &mut HashMap<LocalId, Id>,
    ) -> bool {
        let (e, p) = (self.node(expr), self.node(pattern));
        if let Head::Local(var) = p.head
            && holes.contains(&var)
        {
            return *bindings.entry(var).or_insert(expr) == expr;
        }
        e.head == p.head
            && e.parts.len() == p.parts.len()
            && (e.parts.iter().zip(&p.parts)).all(|(&e, &p)| self.matches(e, p, holes, bindings))
    }

    /// Are the expressions equal, if parts of `other` without a bound variable are not important?
    fn is_same_instance(&mut self, term: Id, other: Id, bound: &[LocalId]) -> bool {
        if matches!(self.node(term).head, Head::Local(_)) {
            return matches!(self.node(other).head, Head::Local(_))
                || !(self.annotate(other).vars.iter()).any(|v| bound.contains(v));
        }
        let (t, o) = (self.node(term).clone(), self.node(other).clone());
        t.head == o.head
            && t.parts.len() == o.parts.len()
            && (t.parts.iter().zip(&o.parts)).all(|(&t, &o)| self.is_same_instance(t, o, bound))
    }

    fn not(&mut self, id: Id) -> Id {
        self.plain(Head::Not, Class::Killer, vec![id])
    }

    /// Dafny splits a quantifier before it looks into the body of `var x := e; ...`.
    fn unsplittable(&mut self, id: Id) -> Id {
        let node = self.node(id).clone();
        match node.head {
            Head::Not | Head::And | Head::Or | Head::Implies => self.plain(
                Head::Unsplittable(Box::new(node.head)),
                node.class,
                node.parts,
            ),
            _ => id,
        }
    }

    fn split(&mut self, id: Id, separator: &Head, found: &mut Vec<Id>) {
        let node = self.node(id).clone();
        let flipped = if *separator == Head::And {
            Head::Or
        } else {
            Head::And
        };
        match (&node.head, node.parts.as_slice()) {
            (Head::Not, &[inner]) => {
                let mut parts = Vec::new();
                self.split(inner, &flipped, &mut parts);
                for part in parts {
                    found.push(self.not(part));
                }
            }
            (head, &[left, right]) if head == separator => {
                let neutral = if *separator == Head::And {
                    Head::True
                } else {
                    Head::False
                };
                if self.node(left).head != neutral {
                    self.split(left, separator, found);
                }
                self.split(right, separator, found);
            }
            (Head::Implies, &[left, right]) if *separator == Head::Or => {
                let left = self.not(left);
                self.split(left, separator, found);
                self.split(right, separator, found);
            }
            _ => found.push(id),
        }
    }

    /// Dafny's `SplitQuantifier`.
    fn split_body(&mut self, kind: QuantKind, body: Id) -> Vec<Id> {
        let separator = match kind {
            QuantKind::Forall => Head::And,
            QuantKind::Exists => Head::Or,
        };
        let node = self.node(body).clone();
        let mut found = Vec::new();
        match (kind, &node.head, node.parts.as_slice()) {
            (QuantKind::Forall, Head::Implies | Head::Or, &[left, right])
            | (QuantKind::Exists, Head::And, &[left, right]) => {
                self.split(right, &separator, &mut found);
                for part in &mut found {
                    *part = self.plain(node.head.clone(), Class::Killer, vec![left, *part]);
                }
            }
            _ => self.split(body, &separator, &mut found),
        }
        found
    }

    fn terms_of(&mut self, part: &Part) -> Vec<Term> {
        let mut terms = Vec::new();
        for id in std::iter::once(part.range).chain(part.terms.iter().copied()) {
            terms.extend(self.annotate(id).exported.iter().cloned());
        }
        terms.retain(|term| part.bound.iter().any(|v| term.vars.contains(v)));
        without_equal(terms)
    }

    fn find_candidates(part: &mut Part, terms: &[Term]) {
        let vars: Vec<BTreeSet<LocalId>> = (terms.iter())
            .map(|term| {
                let vars = part.bound.iter().copied();
                vars.filter(|v| term.vars.contains(v)).collect()
            })
            .collect();
        let count = part.bound.iter().collect::<BTreeSet<_>>().len();
        if count > 1 && vars.iter().all(|v| v.len() == 1) {
            let indexed = vars
                .iter()
                .zip(terms)
                .rev()
                .filter_map(|(v, term)| Some((*v.first()?, term.clone())));
            part.candidates = singleton_covers(count, indexed);
            return;
        }
        let mut candidates = Vec::new();
        for_each_set(0, &vars, &mut |set| {
            if set.vars.len() == count && count > 0 {
                candidates.push(set.terms.iter().map(|&i| terms[i].clone()).collect());
            }
        });
        part.candidates = candidates;
    }

    /// Dafny's `DetectAndFilterLoopingCandidates`.
    fn filter_loops(&mut self, part: &mut Part, attrs: TriggerAttrs) -> bool {
        let mut subterms = Vec::new();
        let mut seen = HashSet::default();
        for id in std::iter::once(part.range).chain(part.terms.iter().copied()) {
            self.subterms(id, &mut subterms, &mut seen);
        }
        part.looping.clear();
        let mut safe = Vec::new();
        let mut has_loop = false;
        for candidate in &part.candidates {
            let mut matched: Vec<(Id, Id)> = Vec::new();
            for term in candidate {
                for &original in &subterms {
                    let expr = self.prepare(original).0;
                    if matched.iter().all(|(other, _)| *other != expr)
                        && self.matches(expr, term.expr, &part.bound, &mut HashMap::default())
                    {
                        matched.push((expr, original));
                    }
                }
            }
            matched.retain(|&(expr, _)| {
                !(candidate.iter()).any(|term| self.is_same_instance(term.expr, expr, &part.bound))
            });
            if matched.is_empty() {
                safe.push(candidate.clone());
            } else {
                has_loop = true;
                part.looping = matched.into_iter().map(|(_, original)| original).collect();
            }
        }
        part.has_safe_trigger = !safe.is_empty();
        if !attrs.allows_loops && part.has_safe_trigger {
            part.candidates = safe;
        }
        has_loop
    }

    /// Dafny's `RewriteMatchingLoop`: arguments such as `x + 1` become new variables.
    fn rewrite_loop(&mut self, part: &mut Part) {
        let mut names: Vec<(Id, Id, LocalId)> = Vec::new();
        for original in part.looping.clone() {
            if !self.is_candidate(original) || !self.annotate(original).is_killer {
                continue;
            }
            for arg in self.node(original).parts.clone() {
                if self.annotate(arg).is_killer
                    && !self.is_candidate(arg)
                    && names.iter().all(|(other, ..)| *other != arg)
                {
                    let local = LocalId(u32::MAX - self.new_locals);
                    self.new_locals += 1;
                    let id = self.plain(Head::Local(local), Class::Other, Vec::new());
                    names.push((arg, id, local));
                }
            }
        }
        let mut used = Vec::new();
        part.range = self.substitute(part.range, &names, &mut used);
        for term in &mut part.terms {
            *term = self.substitute(*term, &names, &mut used);
        }
        part.range = self.define(part.range, &mut part.bound, &names, &mut used);
        part.candidates.clear();
        part.looping.clear();
    }

    /// Adds the new variables to a quantifier.
    fn define(
        &mut self,
        mut range: Id,
        bound: &mut Vec<LocalId>,
        names: &[(Id, Id, LocalId)],
        used: &mut Vec<usize>,
    ) -> Id {
        for (value, name, local) in used.drain(..).filter_map(|i| names.get(i)) {
            let eq = self.plain(Head::Eq, Class::Killer, vec![*name, *value]);
            range = self.plain(Head::And, Class::Killer, vec![eq, range]);
            bound.push(*local);
        }
        range
    }

    fn substitute(&mut self, id: Id, names: &[(Id, Id, LocalId)], used: &mut Vec<usize>) -> Id {
        if let Some(index) = names.iter().position(|(value, ..)| *value == id) {
            if !used.contains(&index) {
                used.push(index);
            }
            return names[index].1;
        }
        let mut node = self.node(id).clone();
        let parts: Vec<Id> = (node.parts.iter())
            .map(|&part| self.substitute(part, names, used))
            .collect();
        if parts == node.parts {
            return id;
        }
        node.parts = parts;
        if let Some((prepared, is_killer)) = node.prepared {
            let mut form = self.node(prepared).clone();
            form.parts = (form.parts.iter())
                .map(|&part| self.substitute(part, names, used))
                .collect();
            node.prepared = Some((self.add(form), is_killer));
        }
        // As in Dafny, an inner quantifier takes all new variables that are in use until now.
        if matches!(node.head, Head::Quantifier(_))
            && let Some(range) = node.parts.first().copied()
        {
            node.parts[0] = self.define(range, &mut node.declared, names, used);
        }
        self.add(node)
    }

    /// Removes the candidates that contain a weaker one.
    fn filter_strong(&mut self, part: &mut Part) {
        let all = part.candidates.clone();
        let ids: HashSet<Id> = all.iter().flatten().map(|term| term.expr).collect();
        let inner: HashMap<Id, HashSet<Id>> = (ids.into_iter())
            .map(|id| {
                let mut found = Vec::new();
                self.subterms(id, &mut found, &mut HashSet::default());
                (id, found.into_iter().filter(|&other| other != id).collect())
            })
            .collect();
        let is_stronger = |this: &[Term], that: &[Term]| {
            let mut has_stronger_term = false;
            this.iter().all(|t| {
                let is_inside =
                    |o: &Term| inner.get(&t.expr).is_some_and(|set| set.contains(&o.expr));
                let stronger = that.iter().any(is_inside);
                has_stronger_term |= stronger;
                stronger || that.iter().any(|o| o.expr == t.expr)
            }) && has_stronger_term
        };
        part.candidates
            .retain(|this| !all.iter().any(|that| is_stronger(this, that)));
    }

    /// The parts of a quantifier after the search. Parts with the same triggers are one part.
    fn find_triggers(
        &mut self,
        mut parts: Vec<Part>,
        attrs: TriggerAttrs,
        is_quantifier: bool,
    ) -> Vec<Part> {
        let mut pool = Vec::new();
        for part in &parts {
            let mut terms = self.terms_of(part);
            if terms.iter().any(|term| !term.is_arithmetic) {
                terms.retain(|term| !term.is_arithmetic);
            }
            pool.extend(terms);
        }
        let pool = without_equal(pool);
        let mut has_loop = false;
        for part in &mut parts {
            Self::find_candidates(part, &pool);
            has_loop |= self.filter_loops(part, attrs);
        }
        if has_loop && is_quantifier && !attrs.no_rewrite {
            for part in &mut parts {
                self.rewrite_loop(part);
                let terms = self.terms_of(part);
                Self::find_candidates(part, &terms);
                self.filter_loops(part, attrs);
            }
        }
        for part in &mut parts {
            self.filter_strong(part);
        }
        let mut groups: Vec<Part> = Vec::new();
        let exprs = |part: &Part| -> Vec<Vec<Id>> {
            let candidates = part.candidates.iter();
            candidates
                .map(|terms| terms.iter().map(|term| term.expr).collect())
                .collect()
        };
        for part in parts {
            if groups.iter().all(|group| exprs(group) != exprs(&part)) {
                groups.push(part);
            }
        }
        groups
    }
}

fn without_equal(terms: Vec<Term>) -> Vec<Term> {
    let mut seen = HashSet::default();
    let terms = terms.into_iter();
    terms.filter(|term| seen.insert(term.expr)).collect()
}

fn base(ty: &Ty) -> &Ty {
    match ty {
        Ty::Subset { base: inner, .. } | Ty::Newtype { base: inner, .. } | Ty::Ghost(inner) => {
            base(inner)
        }
        _ => ty,
    }
}

const fn is_integer(ty: &Ty) -> bool {
    matches!(ty, Ty::Int | Ty::Nat)
}

/// Makes the nodes of expressions.
struct Builder<'a, 'p> {
    ctx: &'a ResolverCtx,
    pool: &'p mut Pool,
    /// The values of the variables of `var x := e; ...`, which Dafny puts in their places.
    values: HashMap<LocalId, Id>,
    /// The nodes of the parts that were visited.
    parts: Vec<Id>,
    /// The value of `this` in the postconditions of a called method.
    this: Option<Id>,
}

impl HirVisitor for Builder<'_, '_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        let id = self.build(expr);
        self.parts.push(id);
    }
}

impl Builder<'_, '_> {
    fn build_all<'e>(&mut self, exprs: impl IntoIterator<Item = &'e TypedExpr>) -> Vec<Id> {
        exprs.into_iter().map(|e| self.build(e)).collect()
    }

    /// A node with all direct parts of the expression.
    fn build_parts(&mut self, expr: &TypedExpr, head: Head, class: Class) -> Id {
        let before = std::mem::take(&mut self.parts);
        walk_expr(self, expr);
        let parts = std::mem::replace(&mut self.parts, before);
        self.pool.plain(head, class, parts)
    }

    fn binder(&mut self, head: Head, declared: Vec<LocalId>, parts: Vec<Id>) -> Id {
        self.pool.add(Node {
            head,
            class: Class::Binder,
            parts,
            declared,
            prepared: None,
        })
    }

    #[allow(clippy::too_many_lines)]
    fn build(&mut self, expr: &TypedExpr) -> Id {
        use TypedExprKind as K;
        let kind = &expr.kind;
        let kind_disc = discriminant(kind);
        match kind {
            K::Local(id, _) => match self.values.get(id) {
                Some(value) => *value,
                None => self.pool.plain(Head::Local(*id), Class::Other, Vec::new()),
            },
            K::This if self.this.is_some() => self.this.unwrap_or_default(),
            K::BoolLit(true) => self.pool.plain(Head::True, Class::Other, Vec::new()),
            K::BoolLit(false) => self.pool.plain(Head::False, Class::Other, Vec::new()),
            K::IntLit(s) => self
                .pool
                .plain(Head::IntLit(s.clone()), Class::Other, Vec::new()),
            K::RealLit(s) => self
                .pool
                .plain(Head::RealLit(s.clone()), Class::Other, Vec::new()),
            K::CharLit(ch, _) => {
                self.pool
                    .plain(Head::CharLit(ch.clone()), Class::Other, Vec::new())
            }
            K::StringLit(cs, _) => {
                self.pool
                    .plain(Head::StringLit(cs.clone()), Class::Other, Vec::new())
            }
            K::This => self.pool.plain(Head::This, Class::Other, Vec::new()),
            K::Null => self.pool.plain(Head::Null, Class::Other, Vec::new()),
            K::ConstRef(id, _, receiver, _) => {
                let parts = self.build_all(receiver.as_deref());
                self.pool.plain(Head::Const(*id), Class::Candidate, parts)
            }
            K::Tuple(_) | K::SeqDisplay(_) | K::MultiSetDisplay(_) | K::MapDisplay { .. } => {
                self.build_parts(expr, Head::Kind(kind_disc), Class::Candidate)
            }
            K::SetDisplay { is_iset, .. } => {
                self.build_parts(expr, Head::SetDisplay(*is_iset), Class::Candidate)
            }
            K::TupleIndex { index, .. } => {
                self.build_parts(expr, Head::TupleIndex(*index), Class::Candidate)
            }
            K::DatatypeCtor {
                datatype, ctor_idx, ..
            }
            | K::DatatypeDiscriminator {
                datatype, ctor_idx, ..
            } => self.build_parts(
                expr,
                Head::DtCtor(kind_disc, *datatype, *ctor_idx),
                Class::Candidate,
            ),
            K::DatatypeDestructor {
                datatype,
                field_name,
                ..
            } => self.build_parts(
                expr,
                Head::DtDestr(*datatype, field_name.clone()),
                Class::Candidate,
            ),
            K::FieldRead { owner, field, .. } => self.build_parts(
                expr,
                Head::FieldRead(*owner, field.clone()),
                Class::Candidate,
            ),
            K::ArrayLength { dim, .. } => {
                self.build_parts(expr, Head::ArrayLength(*dim), Class::Candidate)
            }
            K::MapMember { member, .. } => self.build_parts(
                expr,
                Head::MapMember(discriminant(member)),
                Class::Candidate,
            ),
            K::FunctionCall {
                func,
                owner_args,
                type_args,
                ..
            } => self.build_parts(
                expr,
                Head::Call(*func, owner_args.clone(), type_args.clone()),
                Class::Candidate,
            ),
            K::Slice { start, end, .. } => self.build_parts(
                expr,
                Head::Slice(start.is_some(), end.is_some()),
                Class::Candidate,
            ),
            K::Index { .. }
            | K::Apply { .. }
            | K::ArrowRequires { .. }
            | K::ArrowReads { .. }
            | K::PrefixEq { .. }
            | K::RealFloor(_)
            | K::Cardinality(_) => self.build_parts(expr, Head::Kind(kind_disc), Class::Candidate),
            K::MultiSetFrom(_) | K::SeqComprehension { .. } => {
                self.build_parts(expr, Head::Kind(kind_disc), Class::Other)
            }
            K::Cast { to, .. } => {
                let class = if matches!(base(to), Ty::Ordinal) {
                    Class::Candidate
                } else {
                    Class::Killer
                };
                self.build_parts(expr, Head::Cast(to.clone()), class)
            }
            K::Old { at_label, expr } => {
                let class = if reads_heap(self.ctx, expr) {
                    Class::Old
                } else {
                    Class::Killer
                };
                let part = self.build(expr);
                self.pool
                    .plain(Head::Old(at_label.clone()), class, vec![part])
            }
            K::Unary {
                op: UnOp::Not,
                expr,
            } => {
                let part = self.build(expr);
                self.pool.not(part)
            }
            K::Unary {
                op: UnOp::Neg,
                expr: inner,
            } if matches!(inner.kind, K::IntLit(..) | K::RealLit(..)) => {
                self.pool.plain(Head::NegLit, Class::Other, Vec::new())
            }
            K::Binary { op, left, right } => {
                let (l, r) = (self.build(left), self.build(right));
                self.binary(*op, (left, l), (right, r))
            }
            K::ChainedRel { first, ops } => {
                let mut left: (&TypedExpr, Id) = (first, self.build(first));
                let mut all = None;
                for (op, right) in ops {
                    let right = (right, self.build(right));
                    let next = self.binary(*op, left, right);
                    all = Some(match all {
                        None => next,
                        Some(all) => self.pool.plain(Head::And, Class::Killer, vec![all, next]),
                    });
                    left = right;
                }
                all.unwrap_or(left.1)
            }
            K::Let {
                vars,
                is_such_that,
                rhs,
                body,
                ..
            } => {
                let values = self.build_all(rhs);
                if !is_such_that && values.len() == vars.len() {
                    let ids = vars.iter().map(|v| v.id);
                    self.values.extend(ids.zip(values));
                    let body = self.build(body);
                    return self.pool.unsplittable(body);
                }
                let mut parts = values;
                parts.push(self.build(body));
                let declared = vars.iter().map(|v| v.id).collect();
                self.binder(Head::Kind(kind_disc), declared, parts)
            }
            K::Match { scrutinee, cases } => {
                let mut parts = vec![self.build(scrutinee)];
                parts.extend(self.build_all(cases.iter().map(|case| &case.body)));
                let mut declared = Vec::new();
                for case in cases {
                    pattern_vars(&case.pattern, &mut declared);
                }
                self.pool.add(Node {
                    head: Head::Kind(kind_disc),
                    class: Class::Match,
                    parts,
                    declared,
                    prepared: None,
                })
            }
            K::Quantifier {
                kind,
                binders,
                range,
                body,
                triggers,
                ..
            } => {
                let range = self.range(range.as_deref());
                let mut parts = vec![range, self.build(body)];
                parts.extend(self.build_all(triggers.iter().flatten()));
                let declared = binders.iter().map(|v| v.id).collect();
                self.binder(Head::Quantifier(*kind), declared, parts)
            }
            K::SetComprehension {
                kind,
                binders,
                range,
                term,
                map_val,
                triggers,
            } => {
                let mut parts = vec![self.range(range.as_deref())];
                let terms = term.as_deref().into_iter().chain(map_val.as_deref());
                parts.extend(self.build_all(terms.chain(triggers.iter().flatten())));
                let declared = binders.iter().map(|v| v.id).collect();
                self.binder(Head::Comp(kind_disc, discriminant(kind)), declared, parts)
            }
            K::Lambda {
                params,
                requires,
                body,
                ..
            } => {
                let mut parts = self.build_all(requires);
                parts.push(self.build(body));
                let declared = params.iter().map(|v| v.id).collect();
                self.binder(Head::Kind(kind_disc), declared, parts)
            }
            _ => self.build_parts(expr, Head::Kind(kind_disc), Class::Killer),
        }
    }

    fn range(&mut self, range: Option<&TypedExpr>) -> Id {
        match range {
            Some(range) => self.build(range),
            None => self.pool.plain(Head::True, Class::Other, Vec::new()),
        }
    }

    fn binary(&mut self, op: BinOp, left: (&TypedExpr, Id), right: (&TypedExpr, Id)) -> Id {
        let parts = vec![left.1, right.1];
        let ty = base(&left.0.ty);
        let is_collection = matches!(ty, Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_));
        let head = Head::Bin(discriminant(&op));
        match op {
            BinOp::And => self.pool.plain(Head::And, Class::Killer, parts),
            BinOp::Or => self.pool.plain(Head::Or, Class::Killer, parts),
            BinOp::Implies => self.pool.plain(Head::Implies, Class::Killer, parts),
            BinOp::In | BinOp::NotIn => {
                let is_rewritten = matches!(
                    &right.0.kind,
                    TypedExprKind::SetDisplay { .. }
                        | TypedExprKind::MultiSetDisplay(_)
                        | TypedExprKind::SetComprehension {
                            kind: CompKind::Set | CompKind::Iset,
                            ..
                        }
                );
                if is_rewritten {
                    return self.pool.plain(head, Class::Killer, parts);
                }
                // `x in m` of a multiset is `m[x] > 0`.
                let form = if matches!(base(&right.0.ty), Ty::MultiSet(_)) {
                    (
                        self.pool.plain(
                            Head::CountInMultiset,
                            Class::Candidate,
                            vec![right.1, left.1],
                        ),
                        true,
                    )
                } else {
                    let form = self.pool.plain(
                        Head::Bin(discriminant(&BinOp::In)),
                        Class::Candidate,
                        parts.clone(),
                    );
                    if op == BinOp::In {
                        return form;
                    }
                    (form, false)
                };
                self.pool.add(Node {
                    head,
                    class: Class::Candidate,
                    parts,
                    declared: Vec::new(),
                    prepared: Some(form),
                })
            }
            BinOp::Lt | BinOp::Gt if is_collection => {
                let whole = if op == BinOp::Lt {
                    BinOp::Le
                } else {
                    BinOp::Ge
                };
                let form = self.pool.plain(
                    Head::Bin(discriminant(&whole)),
                    Class::Candidate,
                    parts.clone(),
                );
                self.pool.add(Node {
                    head,
                    class: Class::Candidate,
                    parts,
                    declared: Vec::new(),
                    prepared: Some((form, false)),
                })
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Le | BinOp::Ge if is_collection => {
                self.pool.plain(head, Class::Candidate, parts)
            }
            BinOp::Add if matches!(ty, Ty::Seq(_) | Ty::Map(..) | Ty::IMap(..)) => {
                self.pool.plain(head, Class::Candidate, parts)
            }
            BinOp::Sub if matches!(ty, Ty::Map(..) | Ty::IMap(..)) => {
                self.pool.plain(head, Class::Candidate, parts)
            }
            BinOp::Lt | BinOp::Gt if matches!(ty, Ty::Ordinal) => {
                self.pool.plain(head, Class::Candidate, parts)
            }
            BinOp::Mul | BinOp::Div | BinOp::Mod if is_integer(ty) => {
                self.pool.plain(head, Class::Arithmetic, parts)
            }
            _ => self.pool.plain(head, Class::Killer, parts),
        }
    }
}

fn pattern_vars(pattern: &TypedPattern, found: &mut Vec<LocalId>) {
    match pattern {
        TypedPattern::Var(var) => found.push(var.id),
        TypedPattern::Ctor { args, .. } => args.iter().for_each(|p| pattern_vars(p, found)),
        TypedPattern::Tuple { elems, .. } => elems.iter().for_each(|p| pattern_vars(p, found)),
        TypedPattern::Or { left, right, .. } => {
            pattern_vars(left, found);
            pattern_vars(right, found);
        }
        TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => {}
    }
}

/// Is this the condition of `if x :| P then ..`?
fn is_guard(cond: &TypedExpr, then_branch: &TypedExpr) -> bool {
    match (&cond.kind, &then_branch.kind) {
        (
            TypedExprKind::Quantifier { binders, .. },
            TypedExprKind::Let {
                is_such_that: true,
                vars,
                ..
            },
        ) => (binders.iter().map(|v| v.id)).eq(vars.iter().map(|v| v.id)),
        _ => false,
    }
}

/// A quantifier, or an expression or statement that Dafny handles as one.
struct Search<'e> {
    span: Span,
    kind: Option<QuantKind>,
    binders: Vec<LocalId>,
    range: Option<&'e TypedExpr>,
    terms: Vec<&'e TypedExpr>,
    attrs: TriggerAttrs,
    call: Option<Call<'e>>,
}

/// The only statement in the body of a `forall` statement. Its postconditions are the terms.
struct Call<'e> {
    method: &'e MethodHir,
    receiver: Option<&'e TypedExpr>,
    args: &'e [TypedExpr],
}

struct Finder<'a> {
    ctx: &'a ResolverCtx,
    found: Vec<Diagnostic>,
    missing_choice_triggers: std::collections::HashSet<Span>,
    is_in_old: bool,
}

const HINT: &str = "To silence this warning, add an explicit trigger using the {:trigger} attribute. For more information, see the section on quantifier instantiation rules in the reference manual.";

impl<'a> Finder<'a> {
    fn groups(&self, search: &Search<'_>) -> Vec<Part> {
        let attrs = search.attrs;
        if attrs.has_own || attrs.no_warning || search.binders.is_empty() {
            return Vec::new();
        }
        let mut pool = Pool::default();
        let mut builder = Builder {
            ctx: self.ctx,
            pool: &mut pool,
            values: HashMap::default(),
            parts: Vec::new(),
            this: None,
        };
        let range = builder.range(search.range);
        if let Some(call) = &search.call {
            let args = builder.build_all(call.args);
            builder.this = call.receiver.map(|e| builder.build(e));
            let params = call.method.params.iter().map(|p| p.id);
            builder.values.extend(params.zip(args));
        }
        let mut terms = builder.build_all(search.terms.iter().copied());
        if terms.is_empty() {
            terms.push(builder.range(None));
        }
        // The clauses of a statement are one condition.
        if search.kind.is_some() && terms.len() > 1 {
            let mut rest = terms.into_iter();
            let first = rest.next();
            let all = first.map(|first| {
                rest.fold(first, |all, term| {
                    pool.plain(Head::And, Class::Killer, vec![all, term])
                })
            });
            terms = all.into_iter().collect();
        }
        let part = |terms: Vec<Id>| Part {
            bound: search.binders.clone(),
            range,
            terms,
            candidates: Vec::new(),
            looping: Vec::new(),
            has_safe_trigger: false,
        };
        let parts: Vec<Part> = match (search.kind, terms.as_slice()) {
            (Some(kind), &[body]) if !attrs.no_split => {
                let bodies = pool.split_body(kind, body);
                bodies.into_iter().map(|body| part(vec![body])).collect()
            }
            _ => vec![part(terms)],
        };
        pool.find_triggers(parts, attrs, search.kind.is_some())
    }

    // Dafny searches for triggers of the existential behind :|, but only
    // reports their absence when the existence check itself fails.
    fn choice(&mut self, span: Span, binders: Vec<LocalId>, predicate: &TypedExpr) {
        let groups = self.groups(&Search {
            span,
            kind: Some(QuantKind::Exists),
            binders,
            range: None,
            terms: vec![predicate],
            attrs: self.attrs(span),
            call: None,
        });
        if groups.iter().any(|group| group.candidates.is_empty()) {
            self.missing_choice_triggers.insert(predicate.span);
        }
    }

    fn search(&mut self, search: &Search<'_>) {
        let attrs = search.attrs;
        for part in self.groups(search) {
            let message = if part.candidates.is_empty() {
                "Could not find a trigger for this quantifier. Without a trigger, the quantifier may cause brittle verification."
            } else if !part.has_safe_trigger && !attrs.allows_loops && !self.is_in_old {
                "Triggers were added to this quantifier that may introduce matching loops, which may cause brittle verification."
            } else {
                continue;
            };
            let message = format!("{message} {HINT}");
            self.found.push(Diagnostic::warning(search.span, message));
        }
    }

    fn only_call<'e>(&self, body: &'e [TypedStmt]) -> Option<Call<'e>>
    where
        'a: 'e,
    {
        let [stmt] = body else { return None };
        match &stmt.kind {
            TypedStmtKind::Block(inner) => self.only_call(inner),
            TypedStmtKind::MethodCall {
                method,
                receiver,
                args,
                ..
            } => Some(Call {
                method: self.ctx.method(*method)?,
                receiver: receiver.as_ref(),
                args,
            }),
            _ => None,
        }
    }

    fn attrs(&self, span: Span) -> TriggerAttrs {
        let attrs = self.ctx.trigger_attrs.get(&span);
        attrs.copied().unwrap_or_default()
    }

    fn clauses(&mut self, clauses: &[SpecClauseHir]) {
        for clause in clauses {
            self.visit_expr(&clause.expr);
        }
    }

    /// `if x :| P { .. }`. Its first statement declares `x`, with `P` once more.
    fn guarded(&mut self, guard: &TypedExpr, body: &[TypedStmt], span: Span) {
        let is_binding = guard_vars(body, span).next().is_some();
        if is_binding
            && let TypedExprKind::Quantifier { binders, body, .. } = &guard.kind
            && let Some(last) = binders.last()
        {
            self.binding_guard(last.span, binders, body);
        } else {
            self.visit_expr(guard);
        }
        for stmt in body.iter().skip(usize::from(is_binding)) {
            self.visit_stmt(stmt);
        }
    }

    fn binding_guard(&mut self, last: Span, binders: &[VarDeclHir], condition: &TypedExpr) {
        self.search(&Search {
            span: Span::new(last.file, last.end.saturating_sub(2), last.end),
            kind: Some(QuantKind::Exists),
            binders: binders.iter().map(|v| v.id).collect(),
            range: None,
            terms: vec![condition],
            attrs: TriggerAttrs {
                no_split: true,
                ..TriggerAttrs::default()
            },
            call: None,
        });
        self.visit_expr(condition);
    }
}

impl HirVisitor for Finder<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            // `if x :| P then ..`, with `P` once more in the first branch.
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } if is_guard(cond, then_branch) => {
                if let TypedExprKind::Quantifier { binders, body, .. } = &cond.kind
                    && let Some(last) = binders.last()
                {
                    self.binding_guard(last.span, binders, body);
                }
                if let TypedExprKind::Let { body, .. } = &then_branch.kind {
                    self.visit_expr(body);
                }
                return self.visit_expr(else_branch);
            }
            TypedExprKind::Let {
                is_such_that: true,
                vars,
                rhs,
                ..
            } => {
                if let Some(pred) = rhs.first() {
                    self.choice(expr.span, vars.iter().map(|v| v.id).collect(), pred);
                }
            }
            TypedExprKind::Quantifier {
                kind,
                binders,
                range,
                body,
                ..
            } => self.search(&Search {
                span: keyword_span(expr.span, 6),
                kind: Some(*kind),
                binders: binders.iter().map(|v| v.id).collect(),
                range: range.as_deref(),
                terms: vec![body],
                attrs: self.attrs(expr.span),
                call: None,
            }),
            TypedExprKind::SetComprehension {
                kind,
                binders,
                range,
                term,
                map_val,
                ..
            } => self.search(&Search {
                span: keyword_span(
                    expr.span,
                    match kind {
                        CompKind::Set | CompKind::Map => 3,
                        CompKind::Iset | CompKind::Imap => 4,
                    },
                ),
                kind: None,
                binders: binders.iter().map(|v| v.id).collect(),
                range: range.as_deref(),
                terms: (term.as_deref().into_iter())
                    .chain(map_val.as_deref())
                    .collect(),
                attrs: self.attrs(expr.span),
                call: None,
            }),
            TypedExprKind::Old { .. } => {
                let before = std::mem::replace(&mut self.is_in_old, true);
                walk_expr(self, expr);
                self.is_in_old = before;
                return;
            }
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl {
                vars,
                init:
                    Some(TypedVarInit::SuchThat {
                        predicate,
                        has_assume: false,
                    }),
            } => self.choice(stmt.span, vars.iter().map(|v| v.id).collect(), predicate),
            TypedStmtKind::AssignSuchThat { lhs, predicate } => {
                let ids = lhs.iter().filter_map(|l| match l {
                    TypedAssignLhs::Local(id, ..) => Some(*id),
                    _ => None,
                });
                self.choice(stmt.span, ids.collect(), predicate);
            }
            TypedStmtKind::If {
                cond: Some(cond),
                then_branch,
                else_branch,
            } => {
                self.guarded(cond, then_branch, stmt.span);
                return else_branch.iter().for_each(|s| self.visit_stmt(s));
            }
            TypedStmtKind::IfCase { cases } => {
                return cases
                    .iter()
                    .for_each(|(guard, body, span)| self.guarded(guard, body, *span));
            }
            // Dafny looks at all lines before the hints.
            TypedStmtKind::Calc { lines, .. } => {
                for line in lines {
                    self.visit_expr(&line.expr);
                    line.op_k.iter().for_each(|e| self.visit_expr(e));
                }
                let hints = lines.iter().flat_map(|line| &line.hints).flatten();
                return hints.for_each(|s| self.visit_stmt(s));
            }
            _ => {}
        }
        if let TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } = &stmt.kind
        {
            let call = self.only_call(body.as_deref().unwrap_or_default());
            let call = call.filter(|_| ensures.is_empty());
            let body_slice = body.as_deref().unwrap_or_default();
            let extra_terms = if ensures.is_empty() && call.is_none() {
                let assign = forall_assign_terms(binders, body_slice);
                if assign.is_empty() {
                    forall_calc_term(body_slice, stmt.span)
                        .into_iter()
                        .collect()
                } else {
                    assign
                }
            } else {
                Vec::new()
            };
            let own = ensures;
            let ensures = ensures.iter();
            let clauses = call.iter().flat_map(|call| &call.method.ensures);
            self.search(&Search {
                span: stmt.span,
                kind: Some(QuantKind::Forall),
                binders: binders.iter().map(|v| v.id).collect(),
                range: range.as_ref(),
                terms: ensures
                    .chain(clauses.map(|clause| &clause.expr))
                    .chain(extra_terms.iter())
                    .collect(),
                attrs: self.attrs(stmt.span),
                call,
            });
            (own.iter().chain(range)).for_each(|e| self.visit_expr(e));
            return body.iter().flatten().for_each(|s| self.visit_stmt(s));
        }
        walk_stmt(self, stmt);
    }
}

struct Mentions<'a> {
    bound: &'a HashSet<LocalId>,
    found: bool,
}

impl HirVisitor for Mentions<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if self.found {
            return;
        }
        if let TypedExprKind::Local(id, _) = &expr.kind
            && self.bound.contains(id)
        {
            self.found = true;
            return;
        }
        walk_expr(self, expr);
    }
}

fn mentions_bound(expr: &TypedExpr, bound: &HashSet<LocalId>) -> bool {
    let mut visitor = Mentions {
        bound,
        found: false,
    };
    visitor.visit_expr(expr);
    visitor.found
}

fn invert_assign_index(expr: &TypedExpr, bound: &HashSet<LocalId>) -> Option<TypedExpr> {
    match &expr.kind {
        TypedExprKind::Local(id, _) if bound.contains(id) => Some(expr.clone()),
        TypedExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => invert_assign_index(inner, bound),
        TypedExprKind::Binary {
            op: BinOp::Add | BinOp::Sub,
            left,
            right,
        } => {
            if !mentions_bound(left, bound) {
                invert_assign_index(right, bound)
            } else if !mentions_bound(right, bound) {
                invert_assign_index(left, bound)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn only_calc(body: &[TypedStmt]) -> Option<(BinOp, &[TypedCalcLine])> {
    let [stmt] = body else { return None };
    match &stmt.kind {
        TypedStmtKind::Block(inner) => only_calc(inner),
        TypedStmtKind::Calc {
            default_op, lines, ..
        } => Some((*default_op, lines)),
        _ => None,
    }
}

fn forall_calc_term(body: &[TypedStmt], span: Span) -> Option<TypedExpr> {
    let (default_op, lines) = only_calc(body)?;
    if lines.len() < 2 {
        return None;
    }
    let (first, last) = (lines.first()?, lines.last()?);
    Some(TypedExpr {
        kind: TypedExprKind::Binary {
            op: default_op,
            left: Box::new(first.expr.clone()),
            right: Box::new(last.expr.clone()),
        },
        ty: Ty::Bool,
        span,
    })
}

fn only_assign(body: &[TypedStmt]) -> Option<(&[TypedAssignLhs], &[TypedAssignRhs])> {
    let [stmt] = body else { return None };
    match &stmt.kind {
        TypedStmtKind::Block(inner) => only_assign(inner),
        TypedStmtKind::Assign { lhs, rhs } => Some((lhs, rhs)),
        _ => None,
    }
}

fn forall_assign_terms(binders: &[VarDeclHir], body: &[TypedStmt]) -> Vec<TypedExpr> {
    let Some((lhs, rhs)) = only_assign(body) else {
        return Vec::new();
    };
    let bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
    let mut terms = Vec::new();
    for (idx, target) in lhs.iter().enumerate() {
        let (lhs_expr, span) = match target {
            TypedAssignLhs::Index {
                receiver,
                indices,
                ty,
                span,
            } => {
                let inv_indices = indices
                    .iter()
                    .map(|i| invert_assign_index(i, &bound).unwrap_or_else(|| i.clone()))
                    .collect();
                (
                    TypedExpr {
                        kind: TypedExprKind::Index {
                            receiver: receiver.clone(),
                            indices: inv_indices,
                        },
                        ty: ty.clone(),
                        span: *span,
                    },
                    *span,
                )
            }
            TypedAssignLhs::Field {
                receiver,
                owner,
                field,
                ty,
                span,
                ..
            } => (
                TypedExpr {
                    kind: TypedExprKind::FieldRead {
                        receiver: receiver.clone(),
                        owner: *owner,
                        field: field.clone(),
                    },
                    ty: ty.clone(),
                    span: *span,
                },
                *span,
            ),
            TypedAssignLhs::Local(..) => continue,
        };
        if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
            let old_rhs = TypedExpr {
                kind: TypedExprKind::Old {
                    at_label: None,
                    expr: Box::new(e.clone()),
                },
                ty: e.ty.clone(),
                span: e.span,
            };
            terms.push(TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(lhs_expr),
                    right: Box::new(old_rhs),
                },
                ty: Ty::Bool,
                span,
            });
        } else {
            terms.push(lhs_expr);
        }
    }
    terms
}

/// Span covering just the leading keyword of a quantifier or comprehension expression.
fn keyword_span(span: Span, len: u32) -> Span {
    Span::new(
        span.file,
        span.start,
        span.start.saturating_add(len).min(span.end),
    )
}

/// Search the whole lemma contract as one quantifier. Dafny's GetTriggers(false)
/// rejects patterns that need fresh binders from a matching-loop rewrite.
#[must_use]
pub fn has_induction_trigger(
    ctx: &ResolverCtx,
    binders: &[LocalId],
    requires: &[SpecClauseHir],
    ensures: &[SpecClauseHir],
) -> bool {
    let mut pool = Pool::default();
    let mut builder = Builder {
        ctx,
        pool: &mut pool,
        values: HashMap::default(),
        parts: Vec::new(),
        this: None,
    };
    let range = builder.range(None);
    let term_ids = builder.build_all(requires.iter().chain(ensures).map(|c| &c.expr));
    let part = Part {
        bound: binders.to_vec(),
        range,
        terms: term_ids,
        candidates: Vec::new(),
        looping: Vec::new(),
        has_safe_trigger: false,
    };
    pool.find_triggers(vec![part], TriggerAttrs::default(), true)
        .iter()
        .any(|p| p.bound.len() == binders.len() && !p.candidates.is_empty())
}

/// Finds the quantifiers without a trigger. The warnings of one member are in the order of Dafny.
#[must_use]
pub fn find_missing_triggers(ctx: &ResolverCtx) -> Vec<Diagnostic> {
    trigger_diagnostics(ctx).0
}

pub(crate) fn trigger_diagnostics(
    ctx: &ResolverCtx,
) -> (Vec<Diagnostic>, std::collections::HashSet<Span>) {
    let mut finder = Finder {
        ctx,
        found: Vec::new(),
        missing_choice_triggers: std::collections::HashSet::new(),
        is_in_old: false,
    };
    for f in &ctx.program.functions {
        // Dafny also makes a prefix predicate of an extreme predicate.
        let is_extreme = matches!(
            f.kind,
            FunctionKind::LeastPredicate | FunctionKind::GreatestPredicate
        );
        for _ in 0..=usize::from(is_extreme) {
            finder.clauses(&f.ensures);
            finder.clauses(&f.requires);
            f.reads.iter().for_each(|e| finder.visit_expr(e));
            f.decreases.iter().for_each(|d| finder.visit_decreases(d));
            f.body.iter().for_each(|e| finder.visit_expr(e));
            let by_method = f.by_method.iter().flatten();
            by_method.for_each(|s| finder.visit_stmt(s));
        }
    }
    for m in &ctx.program.methods {
        let is_extreme = matches!(m.kind, MethodKind::LeastLemma | MethodKind::GreatestLemma);
        for _ in 0..=usize::from(is_extreme) {
            finder.clauses(&m.ensures);
            finder.clauses(&m.requires);
            m.modifies.iter().for_each(|e| finder.visit_expr(e));
            m.reads.iter().for_each(|e| finder.visit_expr(e));
            m.decreases.iter().for_each(|d| finder.visit_decreases(d));
            m.body.iter().flatten().for_each(|s| finder.visit_stmt(s));
        }
        // The body that Dafny makes for an extreme lemma calls the prefix lemma in a `forall`
        // statement with the same clauses.
        if is_extreme && m.body.is_some() {
            finder.clauses(&m.requires);
            finder.clauses(&m.ensures);
        }
    }
    (finder.found, finder.missing_choice_triggers)
}
