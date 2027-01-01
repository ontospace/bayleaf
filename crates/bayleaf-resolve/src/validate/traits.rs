use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, GeneralTraits, Span};
use bayleaf_syntax::{Expr, Ident, TypeExpr};

use crate::model::scope::ResolverCtx;
use crate::model::types::Ty;
use crate::passes::decl_resolve::{PendingUnits, find_sorted};

use super::meta::{ValidationMeta, has_attr, is_inc};
use super::type_identity::refined_modules;

/// Which types that are not classes can have traits as parents depends on `--general-traits`.
/// The errors for names `T?` of traits that are not reference types.
pub(super) fn check_nullable_traits(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
) -> Vec<(Span, String)> {
    let mut errors: Vec<(Span, String)> = Vec::new();
    for (id, span, message) in &ctx.nullable_traits {
        let is_new = !errors.iter().any(|(reported, _)| reported == span);
        if is_new && !meta.datatype_rules.is_reference_trait(*id) {
            errors.push((*span, message.clone()));
        }
    }
    errors
}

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

pub(super) fn check_trait_fields(
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    for pending_decl in &pending.traits {
        if meta.datatype_rules.is_reference_trait(pending_decl.id) {
            continue;
        }
        for (field, _, is_included) in &pending_decl.fields {
            if *is_included {
                continue;
            }
            for (name, _) in &field.names {
                diags.push((
                    name.span,
                    "mutable fields are allowed only in reference types (consider declaring the field as a 'const' or declaring the trait with 'extends object')".to_owned(),
                ));
            }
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

/// Checks the parents of a type. `written` has the types of `extends` as they are in the program.
fn check_extends_are_traits(
    ctx: &ResolverCtx,
    mod_idx: usize,
    kind: &str,
    extends: &[Ty],
    written: &[TypeExpr],
    diags: &mut Vec<(Span, String)>,
) {
    for (ty, written) in extends.iter().zip(written) {
        match ty.unwrap_subset_base() {
            Ty::Trait { id, .. } if ctx.is_trait_revealed(mod_idx, *id) => {}
            Ty::Object { .. } | Ty::Proxy(_) | Ty::Error => {}
            _ => {
                let (position, name) = parent_name(ty, written);
                let message = format!("a {kind} can only extend traits (found '{name}')");
                diags.push((position, message));
            }
        }
    }
}

/// The position and the text of a parent type, with the module names from the program.
fn parent_name(ty: &Ty, written: &TypeExpr) -> (Span, String) {
    let name = ty.to_string();
    let TypeExpr::Named { path, .. } = written else {
        return (written.span(), name);
    };
    let Some((last, modules)) = path.split_last() else {
        return (written.span(), name);
    };
    let mut qualified: String = (modules.iter())
        .flat_map(|module| [module.name.as_str(), "."])
        .collect();
    if name.starts_with(&qualified) {
        return (last.span, name);
    }
    qualified.push_str(&name);
    (last.span, qualified)
}

/// Checks that the parents of a class or trait are in its module, or that their methods need not
/// terminate.
fn check_parent_modules(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    (kind, name, module): (&str, &Ident, usize),
    extends: &[Ty],
    written: &[TypeExpr],
    diags: &mut Vec<(Span, String)>,
) {
    for (ty, written) in extends.iter().zip(written) {
        let Ty::Trait { id, .. } = ty.unwrap_subset_base() else {
            continue;
        };
        let Some(parent) = find_sorted(&pending.traits, *id, |t| t.id)
            .or_else(|| pending.traits.iter().find(|t| t.id == *id))
        else {
            continue;
        };
        let need_not_terminate = parent.decl.attrs.iter().any(|a| {
            a.name == "termination" && matches!(a.args.first(), Some(Expr::BoolLit(false, _)))
        });
        // A refining module has the traits of the module that it refines.
        let is_inherited = matches!(written, TypeExpr::Named { path, .. } if path.len() == 1)
            && refined_modules(ctx, module).any(|refined| refined == parent.mod_idx);
        if parent.mod_idx == module || is_inherited || need_not_terminate {
            continue;
        }
        let mut path = ctx.modules[parent.mod_idx].path.clone();
        path.push(parent.decl.name.name.clone());
        let message = format!(
            "{kind} '{}' is in a different module than trait '{}'. A {kind} may only extend a trait in the same module, unless the parent trait is annotated with {{:termination false}} or the {kind} with @AssumeCrossModuleTermination.",
            name.name,
            path.join(".")
        );
        diags.push((parent_name(ty, written).0, message));
    }
}

#[allow(clippy::too_many_lines)]
fn check_traits_and_overrides(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    for pending_decl in &pending.traits {
        let written = &pending_decl.decl.extends;
        if let Some(decl) = ctx.trait_decl(pending_decl.id)
            && !is_inc(pending, decl.span)
        {
            check_extends_are_traits(
                ctx,
                pending_decl.mod_idx,
                "trait",
                &decl.extends,
                written,
                diags,
            );
        }
    }
    for pending_decl in &pending.classes {
        let written = &pending_decl.decl.extends;
        if let Some(decl) = ctx.class_decl(pending_decl.id)
            && !is_inc(pending, decl.span)
        {
            check_extends_are_traits(
                ctx,
                pending_decl.mod_idx,
                "class",
                &decl.extends,
                written,
                diags,
            );
        }
    }
    for pending_decl in &pending.datatypes {
        let written = &pending_decl.decl.extends;
        if let Some(decl) = ctx.datatype(pending_decl.id)
            && !is_inc(pending, decl.span)
        {
            check_extends_are_traits(
                ctx,
                pending_decl.mod_idx,
                "datatype",
                &decl.extends,
                written,
                diags,
            );
        }
    }
    for pending_decl in &pending.newtypes {
        let written = &pending_decl.decl.extends;
        if let Some(decl) = ctx.newtype(pending_decl.id)
            && !is_inc(pending, decl.span)
        {
            check_extends_are_traits(
                ctx,
                pending_decl.mod_idx,
                "newtype",
                &decl.extends,
                written,
                diags,
            );
        }
    }

    if opts.general_traits == GeneralTraits::Legacy {
        let classes = (pending.classes.iter()).filter_map(|c| {
            let extends = &ctx.class_decl(c.id)?.extends;
            let decl = &c.decl;
            Some((
                ("class", &decl.name, c.mod_idx),
                &decl.attrs,
                extends,
                &decl.extends,
            ))
        });
        let traits = (pending.traits.iter()).filter_map(|t| {
            let extends = &ctx.trait_decl(t.id)?.extends;
            let decl = &t.decl;
            Some((
                ("trait", &decl.name, t.mod_idx),
                &decl.attrs,
                extends,
                &decl.extends,
            ))
        });
        for (declaration, attrs, extends, written) in classes.chain(traits) {
            if !is_inc(pending, declaration.1.span)
                && !has_attr(attrs, "AssumeCrossModuleTermination")
            {
                check_parent_modules(ctx, pending, declaration, extends, written, diags);
            }
        }
    }

    let refining_newtypes: HashSet<_> = (pending.newtypes.iter())
        .filter(|n| n.decl.is_refining)
        .map(|n| n.id)
        .collect();
    for nt in &ctx.program.newtypes {
        if !is_inc(pending, nt.span) && !refining_newtypes.contains(&nt.id) {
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
