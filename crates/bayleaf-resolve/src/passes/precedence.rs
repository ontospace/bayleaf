//! Gives the warnings about unusual indentation to the functions and methods of the program.

use std::collections::HashSet;

use bayleaf_core::{Diagnostic, Span};
use bayleaf_syntax::{LoadedUnit, PrecedenceWarning};

use crate::model::hir::{SpecClauseHir, TypedDecreases};
use crate::model::scope::ResolverCtx;

/// The warnings with the place of their member. The warnings of one member are in the order of Dafny. A copy of a member has its own warnings.
#[must_use]
pub fn find_precedence_warnings(
    ctx: &ResolverCtx,
    units: &[LoadedUnit],
) -> Vec<(Span, Diagnostic)> {
    let all: Vec<&PrecedenceWarning> = (units.iter())
        .flat_map(|unit| &unit.program.precedence_warnings)
        .filter(|w| !(w.is_right && ctx.included_files.contains(&w.warning.span.file)))
        .collect();
    if all.is_empty() {
        return Vec::new();
    }
    let clauses =
        |clauses: &[SpecClauseHir]| -> Vec<Span> { clauses.iter().map(|c| c.expr.span).collect() };
    let measures = |items: &[TypedDecreases]| -> Vec<Span> {
        let items = items.iter().filter_map(|item| match item {
            TypedDecreases::Expr(e) => Some(e.span),
            TypedDecreases::Star(_) => None,
        });
        items.collect()
    };
    let mut members = Vec::new();
    for f in &ctx.program.functions {
        let parts = [
            clauses(&f.ensures),
            clauses(&f.requires),
            f.reads.iter().map(|e| e.span).collect(),
            measures(&f.decreases),
            f.body.iter().map(|e| e.span).collect(),
        ];
        members.push((f.span, parts.concat()));
    }
    for m in &ctx.program.methods {
        let parts = [
            clauses(&m.ensures),
            clauses(&m.requires),
            m.reads.iter().map(|e| e.span).collect(),
            m.modifies.iter().map(|e| e.span).collect(),
            measures(&m.decreases),
            m.body.iter().flatten().map(|s| s.span).collect(),
        ];
        members.push((m.span, parts.concat()));
    }
    let mut seen = HashSet::new();
    let mut found = Vec::new();
    let parts = (members.into_iter())
        .flat_map(|(member, parts)| parts.into_iter().map(move |part| (member, part)));
    for (member, part) in parts {
        for PrecedenceWarning { warning, .. } in &all {
            let at = warning.span;
            let is_inside = part.file.source() == at.file && part.start <= at.start;
            if is_inside
                && at.end <= part.end
                && seen.insert((part.file, at.start, &warning.message))
            {
                let mut warning = warning.clone();
                warning.span.file = part.file;
                found.push((member, warning));
            }
        }
    }
    found
}
