//! The rules of `--enforce-determinism`.

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::MethodKind;

use super::meta::has_attr;
use crate::model::scope::ResolverCtx;
use crate::passes::decl_resolve::PendingUnits;

/// Reports the declarations that can have more than one initial value. The resolver of statements
/// has the rules for statements.
pub(super) fn check_determinism(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    if !opts.enforce_determinism {
        return;
    }
    for iterator in &pending.iterators {
        if !iterator.decl.yields.is_empty() {
            forbid(
                iterator.decl.name.span,
                "since yield parameters are initialized arbitrarily, iterators are",
                diags,
            );
        }
    }
    check_classes(ctx, pending, diags);
}

fn forbid(span: Span, what: &str, diags: &mut Vec<(Span, String)>) {
    diags.push((
        span,
        format!("{what} forbidden by the --enforce-determinism option"),
    ));
}

fn check_classes(ctx: &ResolverCtx, pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    for class in &pending.classes {
        if has_attr(&class.decl.attrs, "extern") {
            continue;
        }
        let has_constructor = ctx.class_decl(class.id).is_some_and(|c| {
            c.methods.iter().any(|&id| {
                ctx.method(id)
                    .is_some_and(|m| m.kind == MethodKind::Constructor)
            })
        });
        let has_open_const = pending
            .consts
            .iter()
            .any(|c| c.enclosing_type == Some(class.id) && c.decl.init.is_none());
        if !has_constructor && (!class.fields.is_empty() || has_open_const) {
            forbid(
                class.decl.name.span,
                "since fields are initialized arbitrarily, constructor-less classes are",
                diags,
            );
        }
    }
}
