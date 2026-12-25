use std::collections::{BTreeMap, HashMap, HashSet};

use bayleaf_core::{DafnyOptions, GeneralTraits, Span};
use bayleaf_syntax::{Expr, FunctionKind, Ident, MethodKind, TypeExpr};

use crate::model::hir::{FieldHir, TypedDecreases};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::passes::decl_resolve::PendingUnits;
use crate::passes::expr_resolve::all_implemented_traits;

use super::meta::{ValidationMeta, has_attr, is_inc};

/// Which types that are not classes can have traits as parents depends on `--general-traits`.
pub(super) fn check_general_traits(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    let mut check = |kind: &str, name: &Ident, parents: &[TypeExpr], resolved: &[Ty]| {
        if parents.is_empty() || is_inc(pending, name.span) {
            return;
        }
        let is_enabled = match opts.general_traits {
            GeneralTraits::Legacy => false,
            GeneralTraits::Datatype => kind != "newtype",
            GeneralTraits::Full => true,
        };
        if !is_enabled {
            let msg = if kind == "newtype" {
                "newtype extending traits is not fully supported (specifically, compilation of such types is not supported); to use them for verification only, use --general-traits=full".to_owned()
            } else {
                format!(
                    "{kind} extending traits is not yet enabled by default; use --general-traits=datatype to enable it"
                )
            };
            diags.push((name.span, msg));
            return;
        }
        for (parent, ty) in parents.iter().zip(resolved) {
            let is_reference = match ty {
                Ty::Object { .. } => true,
                Ty::Trait { id, .. } => meta.datatype_rules.is_reference_trait(*id),
                _ => false,
            };
            if is_reference {
                diags.push((
                    parent.span(),
                    format!(
                        "{kind} is not allowed to extend '{ty}', because it is a reference type"
                    ),
                ));
            }
        }
    };
    for d in &pending.datatypes {
        let kind = if d.decl.is_codatatype {
            "codatatype"
        } else {
            "datatype"
        };
        if let Some(hir) = ctx.datatype(d.id) {
            check(kind, &d.decl.name, &d.decl.extends, &hir.extends);
        }
    }
    for n in &pending.newtypes {
        if let Some(hir) = ctx.newtype(n.id) {
            check("newtype", &n.decl.name, &n.decl.extends, &hir.extends);
        }
    }
    for o in &pending.opaques {
        if let Some(hir) = ctx.opaque(o.id) {
            check("abstract type", &o.decl.name, &o.decl.extends, &hir.extends);
        }
    }
}

pub(super) fn validate_traits_and_overrides(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    check_traits_and_overrides(ctx, pending, opts, diags);
}

fn collect_trait_ancestors(ctx: &ResolverCtx, direct: &[Ty]) -> Vec<DefId> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut stack: Vec<DefId> = direct
        .iter()
        .filter_map(|t| match t.unwrap_subset_base() {
            Ty::Trait { id, .. } => Some(*id),
            _ => None,
        })
        .collect();
    while let Some(tid) = stack.pop() {
        if !seen.insert(tid) {
            continue;
        }
        out.push(tid);
        if let Some(tr) = ctx.trait_decl(tid) {
            for e in &tr.extends {
                if let Ty::Trait { id, .. } = e.unwrap_subset_base() {
                    stack.push(*id);
                }
            }
        }
    }
    out
}

fn trait_strictly_extends(ctx: &ResolverCtx, sub: DefId, anc: DefId) -> bool {
    if sub == anc {
        return false;
    }
    let mut stack = vec![sub];
    let mut seen = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if let Some(tr) = ctx.trait_decl(cur) {
            for ext in &tr.extends {
                if let Ty::Trait { id, .. } = ext.unwrap_subset_base() {
                    if *id == anc {
                        return true;
                    }
                    stack.push(*id);
                }
            }
        }
    }
    false
}

fn check_extends_are_traits(extends: &[Ty], span: Span, diags: &mut Vec<(Span, String)>) {
    for e in extends {
        match e.unwrap_subset_base() {
            Ty::Trait { .. } | Ty::Object { .. } | Ty::Proxy(_) | Ty::Error => {}
            other => {
                diags.push((
                    span,
                    format!("a type can only extend traits (found '{other}')"),
                ));
            }
        }
    }
}

fn has_decreases_star(decreases: &[TypedDecreases]) -> bool {
    decreases
        .iter()
        .any(|d| matches!(d, TypedDecreases::Star(_)))
}

/// Checks that each type implements the functions and methods of its traits, and that no member
/// comes from two traits.
pub(super) fn check_implementations(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
) -> Vec<(Span, String)> {
    let extern_functions = (pending.functions.iter())
        .filter(|f| has_attr(&f.decl.attrs, "extern"))
        .map(|f| f.id);
    let extern_methods = (pending.methods.iter())
        .filter(|m| has_attr(&m.decl.attrs, "extern"))
        .map(|m| m.id);
    let externs: HashSet<DefId> = extern_functions.chain(extern_methods).collect();
    let mut diags = Vec::new();
    let mut known_traits = HashMap::new();
    for (kind, name, extends, functions, methods) in types_with_traits(ctx, pending) {
        if is_inc(pending, name.span) {
            continue;
        }
        if kind == "trait" {
            let constructors = (methods.iter())
                .filter_map(|id| ctx.method(*id))
                .filter(|m| m.kind == MethodKind::Constructor);
            diags.extend(constructors.map(|m| {
                (
                    name_span(pending, m.id, m.span),
                    "a trait is not allowed to declare a constructor".to_owned(),
                )
            }));
        }
        if extends.is_empty() {
            continue;
        }
        let (mut members, conflicts) = inherited_members(ctx, extends, &mut known_traits);
        for (first, second) in conflicts {
            let message = format!(
                "{kind} '{}' inherits a member named '{}' from both trait '{}' and trait '{}'",
                name.name, first.name, first.owner_name, second.owner_name
            );
            diags.push((name.span, message));
            members.remove(first.name);
        }
        if let Some((first, second)) = different_parents(ctx, extends) {
            let message = format!(
                "duplicate trait parents with the same head type must also have the same type arguments; got {first} and {second}"
            );
            diags.push((name.span, message));
        }
        if kind == "trait" {
            continue;
        }
        let own: HashSet<&str> = (functions.iter().chain(methods))
            .filter_map(|id| Callable::new(ctx, *id))
            .map(|member| member.name)
            .collect();
        for member in members.into_values() {
            if let Some(callable) = member.callable
                && !callable.has_body
                && !own.contains(member.name)
                && !externs.contains(&callable.id)
            {
                let message = format!(
                    "{kind} '{}' does not implement trait {} '{}.{}'",
                    name.name, callable.kind, member.owner_name, member.name
                );
                diags.push((name.span, message));
            }
        }
    }
    diags
}

type TypeWithTraits<'a> = (&'static str, &'a Ident, &'a [Ty], &'a [DefId], &'a [DefId]);

fn types_with_traits<'a>(
    ctx: &'a ResolverCtx,
    pending: &'a PendingUnits,
) -> Vec<TypeWithTraits<'a>> {
    let mut types: Vec<TypeWithTraits<'a>> = Vec::new();
    for t in &pending.traits {
        if let Some(d) = ctx.trait_decl(t.id) {
            types.push(("trait", &t.decl.name, &d.extends, &d.functions, &d.methods));
        }
    }
    for c in &pending.classes {
        if let Some(d) = ctx.class_decl(c.id) {
            types.push(("class", &c.decl.name, &d.extends, &d.functions, &d.methods));
        }
    }
    for t in &pending.datatypes {
        if let Some(d) = ctx.datatype(t.id) {
            let kind = if d.is_codatatype {
                "codatatype"
            } else {
                "datatype"
            };
            types.push((kind, &t.decl.name, &d.extends, &d.functions, &d.methods));
        }
    }
    for n in &pending.newtypes {
        if let Some(d) = ctx.newtype(n.id) {
            types.push((
                "newtype",
                &n.decl.name,
                &d.extends,
                &d.functions,
                &d.methods,
            ));
        }
    }
    for o in &pending.opaques {
        if let Some(d) = ctx.opaque(o.id) {
            let name = &o.decl.name;
            types.push(("abstract type", name, &d.extends, &d.functions, &d.methods));
        }
    }
    types
}

/// Two parents, direct or not, that are the same trait with different type arguments.
fn different_parents(ctx: &ResolverCtx, extends: &[Ty]) -> Option<(String, String)> {
    let base = |ty: &Ty| -> Ty {
        fn without_constraints(ty: &Ty) -> Ty {
            match ty {
                Ty::Nat => Ty::Int,
                Ty::Subset { base, .. } => without_constraints(base),
                _ => ty.map_children(&mut without_constraints),
            }
        }
        without_constraints(ty)
    };
    let mut parents: Vec<(Ty, String)> = Vec::new();
    for parent in extends {
        parents.push((base(parent), parent.to_string()));
    }
    for direct in extends {
        let Ty::Trait { name: via, .. } = direct.unwrap_subset_base() else {
            continue;
        };
        for ancestor in all_implemented_traits(&ctx.program, direct) {
            if ancestor != *direct {
                parents.push((base(&ancestor), format!("{ancestor} (via {via})")));
            }
        }
    }
    let id = |ty: &Ty| match ty {
        Ty::Trait { id, .. } => Some(*id),
        _ => None,
    };
    parents.iter().enumerate().find_map(|(index, (ty, text))| {
        let earlier = parents[..index].iter();
        let mut different = earlier.filter(|(other, _)| id(other) == id(ty) && other != ty);
        different
            .next()
            .map(|(_, other)| (other.clone(), text.clone()))
    })
}

#[derive(Clone)]
struct Member<'a> {
    name: &'a str,
    owner: DefId,
    owner_name: &'a str,
    callable: Option<Callable<'a>>,
}

type Members<'a> = BTreeMap<&'a str, Member<'a>>;

/// The members that a type gets from its traits, and the pairs of members with the same name from
/// two traits. A trait hides the members of its own parents.
fn inherited_members<'a>(
    ctx: &'a ResolverCtx,
    extends: &[Ty],
    known_traits: &mut HashMap<DefId, Members<'a>>,
) -> (Members<'a>, Vec<(Member<'a>, Member<'a>)>) {
    let mut members: Members<'a> = BTreeMap::new();
    let mut conflicts = Vec::new();
    for parent in extends {
        let Ty::Trait { id, .. } = parent.unwrap_subset_base() else {
            continue;
        };
        for (name, member) in members_of_trait(ctx, *id, known_traits) {
            let Some(known) = members.get(name) else {
                members.insert(name, member);
                continue;
            };
            if known.owner == member.owner || trait_strictly_extends(ctx, known.owner, member.owner)
            {
                continue;
            }
            if trait_strictly_extends(ctx, member.owner, known.owner) {
                members.insert(name, member);
            } else {
                conflicts.push((known.clone(), member));
            }
        }
    }
    (members, conflicts)
}

fn members_of_trait<'a>(
    ctx: &'a ResolverCtx,
    id: DefId,
    known_traits: &mut HashMap<DefId, Members<'a>>,
) -> Members<'a> {
    if let Some(members) = known_traits.get(&id) {
        return members.clone();
    }
    // This entry stops the recursion if a trait is its own parent.
    known_traits.insert(id, BTreeMap::new());
    let Some(decl) = ctx.trait_decl(id) else {
        return BTreeMap::new();
    };
    let (mut members, _) = inherited_members(ctx, &decl.extends, known_traits);
    let callables = (decl.functions.iter().chain(&decl.methods))
        .filter_map(|member| Callable::new(ctx, *member))
        .map(|callable| (callable.name, Some(callable)));
    let consts = (decl.consts.iter())
        .filter_map(|constant| ctx.const_decl(*constant))
        .map(|constant| (constant.name.as_str(), None));
    let fields = (decl.fields.iter()).map(|field| (field.name.as_str(), None));
    for (name, callable) in callables.chain(consts).chain(fields) {
        let member = Member {
            name,
            owner: id,
            owner_name: &decl.name,
            callable,
        };
        members.insert(name, member);
    }
    known_traits.insert(id, members.clone());
    members
}

#[derive(Clone)]
struct Callable<'a> {
    id: DefId,
    name: &'a str,
    kind: &'static str,
    has_body: bool,
}

impl<'a> Callable<'a> {
    /// The function or method `id`, unless it is static.
    fn new(ctx: &'a ResolverCtx, id: DefId) -> Option<Self> {
        if let Some(function) = ctx.function(id) {
            return (!function.is_static).then(|| Self {
                id,
                name: &function.name,
                kind: match function.kind {
                    FunctionKind::Function | FunctionKind::FunctionMethod => "function",
                    FunctionKind::Predicate | FunctionKind::PredicateMethod => "predicate",
                    FunctionKind::LeastPredicate => "least predicate",
                    FunctionKind::GreatestPredicate => "greatest predicate",
                    FunctionKind::TwostateFunction => "twostate function",
                    FunctionKind::TwostatePredicate => "twostate predicate",
                },
                has_body: function.body.is_some(),
            });
        }
        let method = ctx.method(id).filter(|m| !m.is_static)?;
        Some(Self {
            id,
            name: if method.kind == MethodKind::Constructor && method.name == "constructor" {
                "_ctor"
            } else {
                &method.name
            },
            kind: match method.kind {
                MethodKind::Method => "method",
                MethodKind::Constructor => "constructor",
                MethodKind::Lemma => "lemma",
                MethodKind::LeastLemma => "least lemma",
                MethodKind::GreatestLemma => "greatest lemma",
                MethodKind::TwostateLemma => "twostate lemma",
            },
            has_body: method.body.is_some(),
        })
    }
}

struct OverrideSets {
    owners: HashSet<DefId>,
    fns: HashSet<DefId>,
    methods: HashSet<DefId>,
}

struct OwnerMembers<'a> {
    fields: &'a [FieldHir],
    consts: &'a [DefId],
    fns: &'a [DefId],
    methods: &'a [DefId],
    extends: &'a [Ty],
    is_refining_owner: bool,
}

/// The position of the name of a function or method.
fn name_span(pending: &PendingUnits, id: DefId, declaration: Span) -> Span {
    let functions = (pending.functions.iter()).map(|f| (f.id, f.decl.name.span));
    let methods =
        (pending.methods.iter()).filter_map(|m| m.decl.name.as_ref().map(|name| (m.id, name.span)));
    (functions.chain(methods))
        .find(|(member, _)| *member == id)
        .map_or(declaration, |(_, span)| span)
}

#[allow(clippy::too_many_lines)]
fn check_member_overrides(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    sets: &OverrideSets,
    owner: &OwnerMembers<'_>,
    diags: &mut Vec<(Span, String)>,
) {
    let super_traits = collect_trait_ancestors(ctx, owner.extends);
    if super_traits.is_empty() {
        return;
    }
    let mut super_fields: HashMap<&str, &str> = HashMap::new();
    let mut super_consts: HashMap<&str, (DefId, &str)> = HashMap::new();
    let mut super_fns: HashMap<&str, (DefId, &str)> = HashMap::new();
    let mut super_methods: HashMap<&str, (DefId, &str)> = HashMap::new();
    for tid in super_traits {
        let Some(tr) = ctx.trait_decl(tid) else {
            continue;
        };
        for fld in &tr.fields {
            super_fields
                .entry(fld.name.as_str())
                .or_insert(tr.name.as_str());
        }
        for &cid in &tr.consts {
            if let Some(c) = ctx.const_decl(cid) {
                super_consts
                    .entry(c.name.as_str())
                    .or_insert((cid, tr.name.as_str()));
            }
        }
        for &fid in &tr.functions {
            if let Some(f) = ctx.function(fid) {
                super_fns
                    .entry(f.name.as_str())
                    .or_insert((fid, tr.name.as_str()));
            }
        }
        for &mid in &tr.methods {
            if let Some(m) = ctx.method(mid) {
                super_methods
                    .entry(m.name.as_str())
                    .or_insert((mid, tr.name.as_str()));
            }
        }
    }

    if !owner.is_refining_owner {
        for fld in owner.fields {
            if !is_inc(pending, fld.span)
                && let Some(tname) = super_fields.get(fld.name.as_str())
            {
                diags.push((
                    fld.span,
                    format!(
                        "field '{}' is inherited from trait '{tname}' and is not allowed to be re-declared",
                        fld.name
                    ),
                ));
            }
        }
    }
    for &cid in owner.consts {
        let Some(c) = ctx.const_decl(cid) else {
            continue;
        };
        if is_inc(pending, c.span) {
            continue;
        }
        if let Some(&(scid, tname)) = super_consts.get(c.name.as_str())
            && !owner.is_refining_owner
            && ctx.const_decl(scid).is_some_and(|sc| sc.init.is_some())
            && c.init.is_some()
        {
            diags.push((
                c.span,
                format!(
                    "const '{}' is inherited with an initializer from trait '{tname}' and is not allowed to be re-declared",
                    c.name
                ),
            ));
        }
    }
    for &fid in owner.fns {
        let Some(f) = ctx.function(fid) else { continue };
        if is_inc(pending, f.span) {
            continue;
        }
        if let Some(&(_, tname)) = super_methods.get(f.name.as_str()) {
            diags.push((
                name_span(pending, fid, f.span),
                format!(
                    "method '{}' in trait '{tname}' can only be overridden by a method",
                    f.name
                ),
            ));
        }
        if let Some(&(sfid, tname)) = super_fns.get(f.name.as_str())
            && let Some(sf) = ctx.function(sfid)
        {
            if !sets.fns.contains(&fid) && !owner.is_refining_owner {
                if sf.is_static {
                    diags.push((
                        name_span(pending, fid, f.span),
                        format!(
                            "static function '{}' is inherited from trait '{tname}' and is not allowed to be re-declared",
                            f.name
                        ),
                    ));
                } else if sf.body.is_some() {
                    diags.push((
                        name_span(pending, fid, f.span),
                        format!(
                            "fully defined function '{}' is inherited from trait '{tname}' and is not allowed to be re-declared",
                            f.name
                        ),
                    ));
                }
            }
            let super_term = !has_decreases_star(&sf.decreases);
            let child_wild = has_decreases_star(&f.decreases);
            if super_term && child_wild {
                diags.push((
                    name_span(pending, fid, f.span),
                    format!(
                        "not allowed to override a terminating function with a possibly non-terminating function ('{}')",
                        f.name
                    ),
                ));
            }
        }
    }
    for &mid in owner.methods {
        let Some(m) = ctx.method(mid) else { continue };
        if is_inc(pending, m.span) {
            continue;
        }
        if let Some(&(_, tname)) = super_fns.get(m.name.as_str()) {
            diags.push((
                name_span(pending, mid, m.span),
                format!(
                    "function '{}' in trait '{tname}' can only be overridden by a function",
                    m.name
                ),
            ));
        }
        if let Some(&(smid, tname)) = super_methods.get(m.name.as_str())
            && let Some(sm) = ctx.method(smid)
        {
            if sm.is_static && !sets.methods.contains(&mid) && !owner.is_refining_owner {
                diags.push((
                    name_span(pending, mid, m.span),
                    format!(
                        "static method '{}' is inherited from trait '{tname}' and is not allowed to be re-declared",
                        m.name
                    ),
                ));
            }
            let super_term = !has_decreases_star(&sm.decreases);
            let child_wild = has_decreases_star(&m.decreases);
            if super_term && child_wild {
                diags.push((
                    name_span(pending, mid, m.span),
                    format!(
                        "not allowed to override a terminating method with a possibly non-terminating method ('{}')",
                        m.name
                    ),
                ));
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
fn check_traits_and_overrides(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    for t in &ctx.program.traits {
        if !is_inc(pending, t.span) {
            check_extends_are_traits(&t.extends, t.span, diags);
        }
    }
    for c in &ctx.program.classes {
        if !is_inc(pending, c.span) {
            check_extends_are_traits(&c.extends, c.span, diags);
        }
    }
    for d in &ctx.program.datatypes {
        if !is_inc(pending, d.span) {
            check_extends_are_traits(&d.extends, d.span, diags);
        }
    }
    for n in &ctx.program.newtypes {
        if !is_inc(pending, n.span) {
            check_extends_are_traits(&n.extends, n.span, diags);
        }
    }

    let trait_mod: HashMap<DefId, (usize, bool)> = pending
        .traits
        .iter()
        .map(|pt| {
            let term_false = pt.decl.attrs.iter().any(|a| {
                a.name == "termination" && matches!(a.args.first(), Some(Expr::BoolLit(false, _)))
            });
            (pt.id, (pt.mod_idx, term_false))
        })
        .collect();

    let mut refining_owners: HashSet<DefId> = HashSet::new();
    for pc in &pending.classes {
        if pc.decl.is_refining {
            refining_owners.insert(pc.id);
        }
    }
    for pd in &pending.datatypes {
        if pd.decl.is_refining {
            refining_owners.insert(pd.id);
        }
    }
    for pn in &pending.newtypes {
        if pn.decl.is_refining {
            refining_owners.insert(pn.id);
        }
    }
    for pt in &pending.traits {
        if pt.decl.is_refining {
            refining_owners.insert(pt.id);
        }
    }

    let refining_fns: HashSet<DefId> = pending
        .functions
        .iter()
        .filter(|pf| pf.decl.is_refining)
        .map(|pf| pf.id)
        .collect();
    let refining_methods: HashSet<DefId> = pending
        .methods
        .iter()
        .filter(|pm| pm.decl.is_refining)
        .map(|pm| pm.id)
        .collect();

    let sets = OverrideSets {
        owners: refining_owners,
        fns: refining_fns,
        methods: refining_methods,
    };

    // Check cross-module trait inheritance for Legacy general-traits mode.
    if opts.general_traits == GeneralTraits::Legacy {
        for pc in &pending.classes {
            if is_inc(pending, pc.decl.span)
                || has_attr(&pc.decl.attrs, "AssumeCrossModuleTermination")
            {
                continue;
            }
            if let Some(ch) = ctx.class_decl(pc.id) {
                for ext in &ch.extends {
                    if let Ty::Trait { id, name, .. } = ext.unwrap_subset_base()
                        && let Some(&(t_mod, term_false)) = trait_mod.get(id)
                        && !term_false
                        && t_mod != pc.mod_idx
                    {
                        diags.push((
                            pc.decl.span,
                            format!(
                                "class '{}' is in a different module than trait '{name}'; a class may only extend a trait in the same module",
                                ch.name
                            ),
                        ));
                    }
                }
            }
        }
    }

    for c in &ctx.program.classes {
        check_member_overrides(
            ctx,
            pending,
            &sets,
            &OwnerMembers {
                fields: &c.fields,
                consts: &c.consts,
                fns: &c.functions,
                methods: &c.methods,
                extends: &c.extends,
                is_refining_owner: sets.owners.contains(&c.id),
            },
            diags,
        );
    }
    for dt in &ctx.program.datatypes {
        check_member_overrides(
            ctx,
            pending,
            &sets,
            &OwnerMembers {
                fields: &[],
                consts: &dt.consts,
                fns: &dt.functions,
                methods: &dt.methods,
                extends: &dt.extends,
                is_refining_owner: sets.owners.contains(&dt.id),
            },
            diags,
        );
    }
    for nt in &ctx.program.newtypes {
        let is_refining_owner = sets.owners.contains(&nt.id);
        if !is_inc(pending, nt.span) && !is_refining_owner {
            if matches!(nt.base.unwrap_newtype_and_subset_base(), Ty::Real) {
                for &cid in &nt.consts {
                    if let Some(c) = ctx.const_decl(cid)
                        && c.name == "Floor"
                    {
                        diags.push((
                            c.span,
                            format!(
                                "field 'Floor' is inherited from type 'real' and is not allowed to be re-declared in newtype '{}'",
                                nt.name
                            ),
                        ));
                    }
                }
                for &fid in &nt.functions {
                    if let Some(f) = ctx.function(fid)
                        && f.name == "Floor"
                    {
                        diags.push((
                            f.span,
                            format!(
                                "member 'Floor' is inherited from type 'real' and is not allowed to be re-declared in newtype '{}'",
                                nt.name
                            ),
                        ));
                    }
                }
                for &mid in &nt.methods {
                    if let Some(m) = ctx.method(mid)
                        && m.name == "Floor"
                    {
                        diags.push((
                            m.span,
                            format!(
                                "member 'Floor' is inherited from type 'real' and is not allowed to be re-declared in newtype '{}'",
                                nt.name
                            ),
                        ));
                    }
                }
            }
            check_newtype_parent_member_redecl(ctx, nt, diags);
        }
        check_member_overrides(
            ctx,
            pending,
            &sets,
            &OwnerMembers {
                fields: &[],
                consts: &nt.consts,
                fns: &nt.functions,
                methods: &nt.methods,
                extends: &nt.extends,
                is_refining_owner,
            },
            diags,
        );
    }
    for tr in &ctx.program.traits {
        check_member_overrides(
            ctx,
            pending,
            &sets,
            &OwnerMembers {
                fields: &tr.fields,
                consts: &tr.consts,
                fns: &tr.functions,
                methods: &tr.methods,
                extends: &tr.extends,
                is_refining_owner: sets.owners.contains(&tr.id),
            },
            diags,
        );
    }
}

fn check_newtype_parent_member_redecl(
    ctx: &ResolverCtx,
    nt: &crate::model::hir::NewtypeHir,
    diags: &mut Vec<(Span, String)>,
) {
    let mut parent_members: HashMap<&str, &str> = HashMap::new();
    let mut visited = HashSet::new();
    visited.insert(nt.id);
    let mut cur = &nt.base;
    while let Ty::Newtype { id: pid, .. } = cur.unwrap_subset_base() {
        if !visited.insert(*pid) {
            break;
        }
        let Some(pnh) = ctx.newtype(*pid) else {
            break;
        };
        for &cid in &pnh.consts {
            if let Some(c) = ctx.const_decl(cid) {
                parent_members
                    .entry(c.name.as_str())
                    .or_insert(pnh.name.as_str());
            }
        }
        for &fid in &pnh.functions {
            if let Some(f) = ctx.function(fid) {
                parent_members
                    .entry(f.name.as_str())
                    .or_insert(pnh.name.as_str());
            }
        }
        for &mid in &pnh.methods {
            if let Some(m) = ctx.method(mid) {
                parent_members
                    .entry(m.name.as_str())
                    .or_insert(pnh.name.as_str());
            }
        }
        cur = &pnh.base;
    }
    if parent_members.is_empty() {
        return;
    }
    for &cid in &nt.consts {
        if let Some(c) = ctx.const_decl(cid)
            && let Some(pname) = parent_members.get(c.name.as_str())
        {
            diags.push((
                c.span,
                format!(
                    "const '{}' is inherited from newtype '{pname}' and is not allowed to be re-declared in newtype '{}'",
                    c.name, nt.name
                ),
            ));
        }
    }
    for &fid in &nt.functions {
        if let Some(f) = ctx.function(fid)
            && let Some(pname) = parent_members.get(f.name.as_str())
        {
            diags.push((
                f.span,
                format!(
                    "function '{}' is inherited from newtype '{pname}' and is not allowed to be re-declared in newtype '{}'",
                    f.name, nt.name
                ),
            ));
        }
    }
    for &mid in &nt.methods {
        if let Some(m) = ctx.method(mid)
            && let Some(pname) = parent_members.get(m.name.as_str())
        {
            diags.push((
                m.span,
                format!(
                    "method '{}' is inherited from newtype '{pname}' and is not allowed to be re-declared in newtype '{}'",
                    m.name, nt.name
                ),
            ));
        }
    }
}
