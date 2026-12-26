//! The merge of a refining method body with the body that it refines.

use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_syntax::{AssignRhs, BlockStmt, Expr, Respan, SpecClause, Stmt, VarInit, expr_span};

use crate::passes::decl_resolve::while_template;
use crate::passes::refine::{MergeResult, has_decreases_star};

pub struct BodyMerger<'a> {
    copy: u32,
    /// The parameters and the local variables of the refined method.
    variables: HashSet<String>,
    out: &'a mut MergeResult,
}

fn template_mismatch(own: &Stmt) -> &'static str {
    match own {
        Stmt::Assert { .. } => "assert template does not match inherited statement",
        Stmt::Expect { .. } => "expect template does not match inherited statement",
        Stmt::Assume { .. } => "assume template does not match inherited statement",
        Stmt::If { .. } => "if-statement template does not match inherited statement",
        Stmt::While { .. } => "while-statement template does not match inherited statement",
        _ => "modify template does not match inherited statement",
    }
}

/// Calls `f` on the statements directly inside `stmt`.
pub fn for_each_part(stmt: &Stmt, f: &mut dyn FnMut(&Stmt)) {
    let mut all = |stmts: &[Stmt]| stmts.iter().for_each(&mut *f);
    match stmt {
        Stmt::Block(b)
        | Stmt::Opaque { body: b, .. }
        | Stmt::While { body: Some(b), .. }
        | Stmt::For { body: Some(b), .. }
        | Stmt::Forall { body: Some(b), .. }
        | Stmt::Modify { body: Some(b), .. }
        | Stmt::Assert {
            by_block: Some(b), ..
        }
        | Stmt::Expect {
            by_block: Some(b), ..
        }
        | Stmt::CallOrExpr {
            by_block: Some(b), ..
        } => all(&b.stmts),
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            all(&then_branch.stmts);
            if let Some(branch) = else_branch {
                all(std::slice::from_ref(branch));
            }
        }
        Stmt::IfCase { cases, .. } => cases.iter().for_each(|(_, _, body, _)| all(body)),
        Stmt::Match { cases, .. } => cases.iter().for_each(|c| all(&c.body)),
        Stmt::ByProof { stmt, proof } => {
            all(std::slice::from_ref(stmt));
            all(&proof.stmts);
        }
        Stmt::Calc { lines, .. } => {
            let hints = lines.iter().flat_map(|l| &l.hints);
            hints.for_each(|hint| all(&hint.stmts));
        }
        Stmt::Label { stmt, .. } => all(std::slice::from_ref(stmt)),
        _ => {}
    }
}

fn collect_variables(stmts: &[Stmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        if let Stmt::VarDecl { vars, .. } = stmt {
            out.extend(vars.iter().map(|v| v.name.name.clone()));
        }
        for_each_part(stmt, &mut |part| {
            collect_variables(std::slice::from_ref(part), out);
        });
    }
}

const fn is_dots(expr: &Expr) -> bool {
    matches!(expr, Expr::Wildcard(_))
}

/// A statement that has `...` in the place of its condition, or a loop with `...` as its body.
fn is_template(stmt: &Stmt) -> bool {
    match unlabeled(stmt) {
        Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } | Stmt::Expect { expr, .. } => {
            is_dots(expr)
        }
        Stmt::If { cond, .. } => cond.as_ref().is_some_and(is_dots),
        while_stmt @ Stmt::While { .. } => while_template(while_stmt).is_some(),
        Stmt::Modify { frames, .. } => {
            matches!(frames.as_slice(), [bayleaf_syntax::FrameExpr::Expr(e)] if is_dots(e))
        }
        _ => false,
    }
}

fn unlabeled(stmt: &Stmt) -> &Stmt {
    match stmt {
        Stmt::Label { stmt, .. } => unlabeled(stmt),
        _ => stmt,
    }
}

fn labels(stmt: &Stmt) -> Vec<&str> {
    let mut stmt = stmt;
    let mut out = Vec::new();
    while let Stmt::Label {
        label, stmt: inner, ..
    } = stmt
    {
        out.push(label.name.as_str());
        stmt = inner;
    }
    out
}

/// In Dafny, a label belongs to the statement after it only when that is a block, a loop, or an
/// `if`. Before another statement, the label is a statement of its own.
fn separate_labels(stmts: &[Stmt]) -> Vec<Stmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        let target = unlabeled(stmt);
        let keeps_label = matches!(
            target,
            Stmt::Block(_)
                | Stmt::While { .. }
                | Stmt::For { .. }
                | Stmt::If { .. }
                | Stmt::IfCase { .. }
                | Stmt::Opaque { .. }
        );
        if keeps_label || !matches!(stmt, Stmt::Label { .. }) {
            out.push(stmt.clone());
        } else {
            out.push(bare_labels(stmt));
            out.push(target.clone());
        }
    }
    out
}

/// The labels of `stmt` on an empty block.
fn bare_labels(stmt: &Stmt) -> Stmt {
    match stmt {
        Stmt::Label { label, stmt, span } => Stmt::Label {
            label: label.clone(),
            stmt: Box::new(bare_labels(stmt)),
            span: *span,
        },
        _ => Stmt::Block(BlockStmt {
            stmts: Vec::new(),
            span: stmt.span(),
        }),
    }
}

fn is_bare_label(stmt: &Stmt) -> bool {
    matches!(stmt, Stmt::Label { .. })
        && matches!(unlabeled(stmt), Stmt::Block(b) if b.stmts.is_empty())
}

/// Whether Dafny stores labels in the statement.
fn is_labeled(stmt: &Stmt) -> bool {
    matches!(stmt, Stmt::Label { .. })
        || matches!(
            stmt,
            Stmt::Block(_)
                | Stmt::While { .. }
                | Stmt::For { .. }
                | Stmt::If { .. }
                | Stmt::IfCase { .. }
                | Stmt::Match { .. }
                | Stmt::Opaque { .. }
        )
}

fn same_variables(a: &[bayleaf_syntax::BoundVar], b: &[bayleaf_syntax::BoundVar]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.name.name == b.name.name)
}

fn only_havoc(rhs: &[AssignRhs]) -> bool {
    rhs.iter().all(|r| matches!(r, AssignRhs::Havoc(_)))
}

impl<'a> BodyMerger<'a> {
    pub fn new(copy: u32, formals: impl Iterator<Item = String>, out: &'a mut MergeResult) -> Self {
        Self {
            copy,
            variables: formals.collect(),
            out,
        }
    }

    #[must_use]
    pub fn merge(mut self, own: &BlockStmt, base: &BlockStmt) -> BlockStmt {
        collect_variables(&base.stmts, &mut self.variables);
        let new_at = |b: &BlockStmt| b.stmts.iter().position(|s| matches!(s, Stmt::New(_)));
        let (own_new, base_new) = (new_at(own), new_at(base));
        if own_new.or(base_new).is_none() {
            return self.merge_block(own, base);
        }
        let own_split = own_new.unwrap_or(own.stmts.len());
        // The two parts of the body of a constructor merge separately.
        let base_split = base_new.unwrap_or(base.stmts.len());
        let part = |stmts: &[Stmt], from: usize, to: usize| {
            stmts
                .get(from..to.min(stmts.len()))
                .unwrap_or_default()
                .to_vec()
        };
        // Without `new;`, all statements are in the first part.
        let own_init = part(&own.stmts, 0, own_split);
        let own_rest = part(&own.stmts, own_split + 1, own.stmts.len());
        let base_init = part(&base.stmts, 0, base_split);
        let base_rest = part(&base.stmts, base_split + 1, base.stmts.len());
        let mut stmts = self.merge_stmts(&own_init, &base_init);
        let separator = (own.stmts.get(own_split))
            .cloned()
            .or_else(|| base.stmts.get(base_split).map(|s| self.copy(s)));
        stmts.extend(separator);
        stmts.extend(self.merge_stmts(&own_rest, &base_rest));
        BlockStmt {
            stmts,
            span: own.span,
        }
    }

    fn error(&mut self, span: Span, message: &str) {
        self.out.errors.push((span, message.to_owned()));
    }

    fn copy<T: Clone + Respan>(&self, item: &T) -> T {
        let mut item = item.clone();
        item.respan(self.copy);
        item
    }

    fn merge_block(&mut self, own: &BlockStmt, base: &BlockStmt) -> BlockStmt {
        BlockStmt {
            stmts: self.merge_stmts(&own.stmts, &base.stmts),
            span: own.span,
        }
    }

    fn merge_stmts(&mut self, own: &[Stmt], base: &[Stmt]) -> Vec<Stmt> {
        let (own, base) = (separate_labels(own), separate_labels(base));
        let mut out = Vec::with_capacity(own.len() + base.len());
        let mut j = 0;
        for (i, cur) in own.iter().enumerate() {
            let next = own.get(i + 1);
            let Some(old) = base.get(j) else {
                match cur {
                    Stmt::Skeleton(_) => {}
                    _ if is_template(cur) => {
                        self.error(
                            cur.span(),
                            "skeleton statement does not match old statement",
                        );
                    }
                    _ => self.add(cur, &mut out),
                }
                continue;
            };
            if matches!(cur, Stmt::Skeleton(_)) {
                if matches!(next, Some(Stmt::Skeleton(_))) {
                    continue;
                }
                while let Some(old) = base.get(j) {
                    if next.is_some_and(|next| self.can_replace(next, old)) {
                        break;
                    }
                    out.push(self.copy(old));
                    j += 1;
                }
            } else if is_template(cur) {
                if self.fill_template(cur, old, &mut out) {
                    j += 1;
                }
            } else if self.replace(cur, old, &mut out) {
                j += 1;
            } else {
                self.add(cur, &mut out);
                // Dafny leaves out the statement in the place of a new labeled one.
                let checked_before = matches!(
                    unlabeled(cur),
                    Stmt::If { .. } | Stmt::While { .. } | Stmt::Block(_)
                );
                if is_bare_label(cur) || (is_labeled(cur) && !checked_before) {
                    j += 1;
                }
            }
        }
        // Each block ends with an implicit `...;`.
        out.extend(base.iter().skip(j).map(|old| self.copy(old)));
        out
    }

    /// Whether the statement after a `...;` can take the place of the inherited statement.
    fn can_replace(&self, next: &Stmt, old: &Stmt) -> bool {
        let next_labels = labels(next);
        if is_labeled(old) && !next_labels.is_empty() {
            return labels(old).iter().any(|l| next_labels.contains(l));
        }
        let (next, old) = (unlabeled(next), unlabeled(old));
        if is_template(next) {
            return match next {
                Stmt::Assert { .. } => matches!(old, Stmt::Assert { .. } | Stmt::Assume { .. }),
                Stmt::Expect { .. } => matches!(old, Stmt::Expect { .. }),
                Stmt::Assume { .. } => matches!(old, Stmt::Assume { .. }),
                Stmt::If { .. } => matches!(old, Stmt::If { .. }),
                Stmt::While { .. } => matches!(old, Stmt::While { .. }),
                _ => matches!(old, Stmt::Modify { .. }),
            };
        }
        match (next, old) {
            (Stmt::If { .. }, Stmt::If { cond, .. })
            | (Stmt::While { .. }, Stmt::While { cond, .. }) => cond.is_none(),
            (Stmt::VarDecl { vars, .. }, Stmt::VarDecl { vars: old, .. }) => {
                same_variables(vars, old)
            }
            (Stmt::Block(_), Stmt::Block(_)) => true,
            (Stmt::Assign { lhs, .. }, Stmt::AssignSuchThat { lhs: old, .. }) => {
                self.same_targets(old, lhs)
            }
            _ => false,
        }
    }

    /// Whether both assign to the same variables. An inherited field does not count.
    fn same_targets(&self, old: &[Expr], new: &[Expr]) -> bool {
        old.len() == new.len()
            && old.iter().zip(new).all(|pair| {
                matches!(pair, (Expr::Ident(old), Expr::Ident(new))
                    if old.name == new.name && self.variables.contains(&old.name))
            })
    }

    /// Puts the inherited condition into a statement with `...`. Gives whether it uses `old`.
    fn fill_template(&mut self, cur: &Stmt, old: &Stmt, out: &mut Vec<Stmt>) -> bool {
        let at = cur.span();
        let mut filled = cur.clone();
        let mut target = &mut filled;
        while let Stmt::Label { stmt, .. } = target {
            target = stmt;
        }
        let old = unlabeled(old);
        let mismatch = match (&mut *target, old) {
            (
                Stmt::Assert { attrs, expr, .. },
                Stmt::Assert {
                    attrs: old_attrs,
                    expr: old_expr,
                    ..
                }
                | Stmt::Assume {
                    attrs: old_attrs,
                    expr: old_expr,
                    ..
                },
            )
            | (
                Stmt::Assume { attrs, expr, .. },
                Stmt::Assume {
                    attrs: old_attrs,
                    expr: old_expr,
                    ..
                },
            ) => {
                // An assumption that becomes an assertion has a proof obligation here.
                *expr = self.copy(old_expr);
                let mut all = self.copy(old_attrs);
                all.append(attrs);
                *attrs = all;
                None
            }
            (
                Stmt::Expect {
                    attrs, expr, msg, ..
                },
                Stmt::Expect {
                    attrs: old_attrs,
                    expr: old_expr,
                    msg: old_msg,
                    ..
                },
            ) => {
                *expr = self.copy(old_expr);
                *msg = self.copy(old_msg);
                let mut all = self.copy(old_attrs);
                all.append(attrs);
                *attrs = all;
                None
            }
            (
                Stmt::If {
                    is_binding,
                    guard_vars,
                    cond,
                    then_branch,
                    else_branch,
                    ..
                },
                Stmt::If {
                    is_binding: old_binding,
                    guard_vars: old_vars,
                    cond: old_cond,
                    then_branch: old_then,
                    else_branch: old_else,
                    ..
                },
            ) => {
                *is_binding = *old_binding;
                *guard_vars = self.copy(old_vars);
                *cond = self.copy(old_cond);
                *then_branch = self.merge_block(then_branch, old_then);
                *else_branch = self.merge_else(else_branch.as_deref(), old_else.as_deref(), at);
                None
            }
            (Stmt::While { .. }, Stmt::While { .. }) => {
                self.fill_loop(target, old);
                None
            }
            (Stmt::Modify { .. }, Stmt::Modify { .. }) => {
                self.fill_modify(target, old);
                None
            }
            (own, _) => Some(template_mismatch(own)),
        };
        if let Some(message) = mismatch {
            self.error(at, message);
            return false;
        }
        out.push(filled);
        true
    }

    fn fill_loop(&mut self, target: &mut Stmt, old: &Stmt) {
        if let (Stmt::While { cond, .. }, Stmt::While { cond: old_cond, .. }) = (&mut *target, old)
        {
            match cond {
                Some(guard) if !is_dots(guard) => {
                    if old_cond.is_some() {
                        let message = "a skeleton while statement with a guard can only replace a while statement with a non-deterministic guard";
                        self.error(expr_span(guard), message);
                    }
                }
                _ => *cond = self.copy(old_cond),
            }
        }
        self.merge_loop(target, old);
    }

    fn fill_modify(&mut self, target: &mut Stmt, old: &Stmt) {
        let (
            Stmt::Modify {
                attrs,
                frames,
                body,
                span,
            },
            Stmt::Modify {
                attrs: old_attrs,
                frames: old_frames,
                body: old_body,
                ..
            },
        ) = (target, old)
        else {
            return;
        };
        *frames = self.copy(old_frames);
        *attrs = self.copy(old_attrs);
        match (body.as_mut(), old_body) {
            (Some(own), old_body) => {
                let old_body = old_body.clone().unwrap_or(BlockStmt {
                    stmts: Vec::new(),
                    span: own.span,
                });
                *own = self.merge_block(own, &old_body);
            }
            (None, Some(_)) => {
                let message =
                    "modify template must have a body if the inherited modify statement does";
                self.error(*span, message);
            }
            (None, None) => {}
        }
    }

    /// Replaces a nondeterministic inherited statement by a more specific one. Gives false when
    /// the new statement is not a replacement of the inherited one.
    fn replace(&mut self, cur: &Stmt, old: &Stmt, out: &mut Vec<Stmt>) -> bool {
        let own = unlabeled(cur);
        let condition = match (own, unlabeled(old)) {
            (
                Stmt::VarDecl {
                    vars,
                    init: Some(VarInit::Assign(_)),
                    ..
                },
                Stmt::VarDecl {
                    vars: old_vars,
                    init,
                    ..
                },
            ) if same_variables(old_vars, vars) => match init {
                None => None,
                Some(VarInit::Assign(rhs)) if only_havoc(rhs) => None,
                Some(VarInit::Assign(_)) => return false,
                Some(VarInit::SuchThat { pred, .. }) => Some(&**pred),
            },
            (
                Stmt::Assign { lhs, .. },
                Stmt::Assign {
                    lhs: old_lhs, rhs, ..
                },
            ) if self.same_targets(old_lhs, lhs) && only_havoc(rhs) => None,
            (
                Stmt::Assign { lhs, .. },
                Stmt::AssignSuchThat {
                    lhs: old_lhs,
                    predicate,
                    ..
                },
            ) if self.same_targets(old_lhs, lhs) => Some(predicate),
            (
                Stmt::If { .. } | Stmt::While { .. },
                Stmt::If { cond: None, .. } | Stmt::While { cond: None, .. },
            )
            | (Stmt::Block(_), Stmt::Block(_)) => return self.merge_nested(cur, old, out),
            _ => return false,
        };
        out.push(cur.clone());
        if let Some(condition) = condition {
            // The new value must have the property that the inherited code relies on.
            let mut span = expr_span(condition);
            span.respan(0);
            out.push(Stmt::Assert {
                attrs: Vec::new(),
                label: None,
                expr: self.copy(condition),
                by_block: None,
                span,
            });
        }
        true
    }

    fn merge_nested(&mut self, cur: &Stmt, old: &Stmt, out: &mut Vec<Stmt>) -> bool {
        if is_bare_label(cur) {
            return false;
        }
        let at = cur.span();
        let mut merged = cur.clone();
        let mut target = &mut merged;
        while let Stmt::Label { stmt, .. } = target {
            target = stmt;
        }
        match (&mut *target, unlabeled(old)) {
            (Stmt::Block(own), Stmt::Block(old)) => *own = self.merge_block(own, old),
            (
                Stmt::If {
                    then_branch,
                    else_branch,
                    ..
                },
                Stmt::If {
                    then_branch: old_then,
                    else_branch: old_else,
                    ..
                },
            ) => {
                *then_branch = self.merge_block(then_branch, old_then);
                *else_branch = self.merge_else(else_branch.as_deref(), old_else.as_deref(), at);
            }
            (Stmt::While { .. }, old @ Stmt::While { .. }) => self.merge_loop(target, old),
            _ => return false,
        }
        out.push(merged);
        true
    }

    fn merge_else(
        &mut self,
        own: Option<&Stmt>,
        old: Option<&Stmt>,
        at: Span,
    ) -> Option<Box<Stmt>> {
        let as_block = |stmt: &Stmt| match stmt {
            Stmt::Block(b) => b.clone(),
            _ => BlockStmt {
                stmts: vec![stmt.clone()],
                span: stmt.span(),
            },
        };
        let Some(own) = own else {
            return old.map(|old| Box::new(self.copy(old)));
        };
        let old = old.map_or(
            BlockStmt {
                stmts: Vec::new(),
                span: at,
            },
            as_block,
        );
        let merged = self.merge_block(&as_block(own), &old);
        Some(Box::new(Stmt::Block(merged)))
    }

    /// Adds the specification and the body of the inherited loop to a loop.
    fn merge_loop(&mut self, own: &mut Stmt, old: &Stmt) {
        let (
            Stmt::While {
                specs, body, span, ..
            },
            Stmt::While {
                specs: old_specs,
                body: old_body,
                ..
            },
        ) = (own, old)
        else {
            return;
        };
        let own_decreases = specs.iter().find_map(|s| match s {
            SpecClause::Decreases { items, .. } => items.first(),
            _ => None,
        });
        if let Some(item) = own_decreases
            && !has_decreases_star(old_specs)
        {
            let at = match item {
                bayleaf_syntax::DecreasesItem::Star(span) => *span,
                bayleaf_syntax::DecreasesItem::Expr(e) => expr_span(e),
            };
            self.error(at, "a refining loop can provide a decreases clause only if the loop being refined was declared with 'decreases *'");
        }
        let has_decreases = own_decreases.is_some();
        let inherited = old_specs
            .iter()
            .filter(|s| !(has_decreases && matches!(s, SpecClause::Decreases { .. })));
        let mut merged: Vec<SpecClause> = inherited.map(|s| self.copy(s)).collect();
        merged.append(specs);
        *specs = merged;
        match (body.as_mut(), old_body) {
            (Some(own), old_body) => {
                let old_body = old_body.clone().unwrap_or(BlockStmt {
                    stmts: Vec::new(),
                    span: own.span,
                });
                *own = self.merge_block(own, &old_body);
            }
            (None, Some(_)) => {
                let at = *span;
                self.error(
                    at,
                    "while template must have a body if the inherited while statement does",
                );
            }
            (None, None) => {}
        }
    }

    /// Adds a new statement if it cannot disturb the inherited ones.
    fn add(&mut self, stmt: &Stmt, out: &mut Vec<Stmt>) {
        let errors = self.out.errors.len();
        self.check_new(stmt, &mut Vec::new(), 0);
        if self.out.errors.len() == errors {
            out.push(stmt.clone());
        }
    }

    fn check_new(&mut self, stmt: &Stmt, labels: &mut Vec<String>, loops: usize) {
        if matches!(stmt, Stmt::Skeleton(_))
            || (!matches!(stmt, Stmt::Label { .. }) && is_template(stmt))
        {
            return self.error(stmt.span(), "skeleton statement may not be used here; it does not have a matching statement in what is being replaced");
        }
        let depth = labels.len();
        let mut inner_loops = loops;
        match stmt {
            Stmt::Yield { span, .. } => {
                self.error(*span, "yield statements are not allowed in skeletons");
            }
            Stmt::Break { label, count, span } | Stmt::Continue { label, count, span } => {
                let is_outside = label
                    .as_ref()
                    .map_or(loops < *count, |l| !labels.contains(&l.name));
                if is_outside {
                    let kind = if matches!(stmt, Stmt::Break { .. }) {
                        "break"
                    } else {
                        "continue"
                    };
                    self.error(*span, &format!("{kind} statement in skeleton is not allowed to break outside the skeleton fragment"));
                }
            }
            Stmt::Assign { span, .. }
            | Stmt::AssignSuchThat { span, .. }
            | Stmt::VarDecl { span, .. } => {
                self.out.added_assignments.push(*span);
            }
            Stmt::Label { label, .. } => labels.push(label.name.clone()),
            Stmt::While { .. } => inner_loops += 1,
            _ => {}
        }
        let mut parts = Vec::new();
        for_each_part(stmt, &mut |part| parts.push(part.clone()));
        for part in &parts {
            self.check_new(part, labels, inner_loops);
        }
        labels.truncate(depth);
    }
}
