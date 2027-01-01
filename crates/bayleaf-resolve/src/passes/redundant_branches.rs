//! The warnings about `match` cases that no value reaches.

use std::collections::{BTreeSet, HashSet};

use bayleaf_core::{Diagnostic, Span};
use bayleaf_syntax::UnOp;

use crate::model::hir::{
    SpecClauseHir, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedWitness,
    VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::visitor::{HirVisitor, walk_expr, walk_stmt};
use crate::passes::warnings::keyword;

#[derive(Default)]
pub struct RedundantBranches {
    pub warnings: Vec<Diagnostic>,
    /// The cases of statements. In a refining module, Dafny does not name the module for them.
    pub in_statements: HashSet<Span>,
}

/// Finds the cases that no value reaches. The warnings of one member are in the order of Dafny.
#[must_use]
pub fn find_redundant_branches(ctx: &ResolverCtx) -> RedundantBranches {
    let mut finder = Finder {
        ctx,
        found: Vec::new(),
        in_statements: HashSet::new(),
    };
    for f in &ctx.program.functions {
        let by_method = f.by_method.iter().flatten();
        by_method.for_each(|s| finder.visit_stmt(s));
        f.reads.iter().for_each(|e| finder.visit_expr(e));
        finder.clauses(&f.requires);
        finder.clauses(&f.ensures);
        f.decreases.iter().for_each(|d| finder.visit_decreases(d));
        // The default measure of a function has the objects that it reads.
        if !f.has_explicit_decreases {
            f.reads.iter().for_each(|e| finder.visit_expr(e));
        }
        finder.defaults(&f.params);
        f.body.iter().for_each(|e| finder.visit_expr(e));
    }
    for m in &ctx.program.methods {
        m.body.iter().flatten().for_each(|s| finder.visit_stmt(s));
        m.reads.iter().for_each(|e| finder.visit_expr(e));
        m.decreases.iter().for_each(|d| finder.visit_decreases(d));
        finder.defaults(&m.params);
        finder.clauses(&m.requires);
        finder.clauses(&m.ensures);
        m.modifies.iter().for_each(|e| finder.visit_expr(e));
    }
    for c in ctx.program.consts.iter().filter_map(|c| c.init.as_ref()) {
        finder.visit_expr(c);
    }
    for t in &ctx.program.subsets {
        finder.visit_expr(&t.constraint);
        finder.witness(&t.witness);
    }
    for t in &ctx.program.newtypes {
        t.constraint.iter().for_each(|e| finder.visit_expr(e));
        finder.witness(&t.witness);
    }
    let ctors = ctx.program.datatypes.iter().flat_map(|d| &d.ctors);
    for field in ctors.flat_map(|ctor| &ctor.params) {
        field.default.iter().for_each(|e| finder.visit_expr(e));
    }
    RedundantBranches {
        warnings: finder.found,
        in_statements: finder.in_statements,
    }
}

struct Finder<'a> {
    ctx: &'a ResolverCtx,
    found: Vec<Diagnostic>,
    in_statements: HashSet<Span>,
}

impl Finder<'_> {
    fn defaults(&mut self, params: &[VarDeclHir]) {
        for default in params.iter().filter_map(|param| param.default.as_ref()) {
            self.visit_expr(default);
        }
    }

    fn witness(&mut self, witness: &TypedWitness) {
        if let TypedWitness::Expr(e) | TypedWitness::Ghost(e) = witness {
            self.visit_expr(e);
        }
    }

    fn clauses(&mut self, clauses: &[SpecClauseHir]) {
        for c in clauses {
            self.visit_expr(&c.expr);
        }
    }

    fn check<'a>(&mut self, cases: impl Iterator<Item = (&'a TypedPattern, Span)>) {
        let mut rows: Vec<Vec<Shape>> = Vec::new();
        for (pattern, span) in cases {
            // Each alternative of a case is a case for Dafny.
            for shape in shapes(self.ctx, pattern) {
                let row = vec![shape];
                if !self.is_useful(&rows, &row) {
                    let message = "this branch is redundant";
                    let warning = Diagnostic::warning(keyword(span, "case"), message);
                    self.found.push(warning);
                }
                rows.push(row);
            }
        }
    }

    /// Tells if a value exists that `row` accepts and none of the `rows` before it.
    fn is_useful(&self, rows: &[Vec<Shape>], row: &[Shape]) -> bool {
        let Some((first, rest)) = row.split_first() else {
            return rows.is_empty();
        };
        if rows.is_empty() {
            return true;
        }
        if let Shape::Node(head, args) = first {
            let row = [args.as_slice(), rest].concat();
            return self.is_useful(&with_head(rows, head, args.len()), &row);
        }
        let heads: BTreeSet<(&Head, usize)> = (rows.iter())
            .filter_map(|row| match row.first() {
                Some(Shape::Node(head, args)) => Some((head, args.len())),
                _ => None,
            })
            .collect();
        let is_useful_for = |(head, arity): (&Head, usize)| {
            let row = [vec![Shape::Any; arity], rest.to_vec()].concat();
            self.is_useful(&with_head(rows, head, arity), &row)
        };
        // Dafny does not know that `true` and `false` are all values of `bool`.
        let has_other_values = heads.first().is_none_or(|(head, _)| match head {
            Head::Constructor(datatype, _) => {
                let datatype = (self.ctx.program.datatypes.iter()).find(|d| d.id.0 == *datatype);
                datatype.is_none_or(|d| heads.len() < d.ctors.len())
            }
            Head::Tuple => false,
            Head::Literal(_) => true,
        });
        let others = || {
            let rows: Vec<Vec<Shape>> = (rows.iter())
                .filter_map(|row| match row.split_first() {
                    Some((Shape::Any, rest)) => Some(rest.to_vec()),
                    _ => None,
                })
                .collect();
            self.is_useful(&rows, rest)
        };
        (has_other_values && others()) || heads.iter().copied().any(is_useful_for)
    }
}

/// The rows that accept a value with `head`, with the parts of the value in place of the value.
fn with_head(rows: &[Vec<Shape>], head: &Head, arity: usize) -> Vec<Vec<Shape>> {
    let rows = rows.iter().filter_map(|row| match row.split_first()? {
        (Shape::Any, rest) => Some([vec![Shape::Any; arity], rest.to_vec()].concat()),
        (Shape::Node(other, args), rest) if other == head => Some([args.as_slice(), rest].concat()),
        _ => None,
    });
    rows.collect()
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Head {
    /// The datatype and the index of the constructor.
    Constructor(u32, usize),
    Tuple,
    Literal(String),
}

/// What a pattern without alternatives accepts.
#[derive(Debug, Clone)]
enum Shape {
    Any,
    Node(Head, Vec<Self>),
}

impl HirVisitor for Finder<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::Match { cases, .. } = &expr.kind {
            self.check(cases.iter().map(|case| (&case.pattern, case.span)));
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::Match { cases, .. } = &stmt.kind {
            let start = self.found.len();
            self.check(cases.iter().map(|case| (&case.pattern, case.span)));
            let found = self.found.iter().skip(start);
            self.in_statements.extend(found.map(|w| w.span));
        }
        // Dafny goes to the statements in a statement before its expressions.
        match &stmt.kind {
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                for s in then_branch {
                    self.visit_stmt(s);
                }
                if let Some(s) = else_branch {
                    self.visit_stmt(s);
                }
                if let Some(e) = cond {
                    self.visit_expr(e);
                }
            }
            TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body,
                ..
            } => {
                let body = body.iter().flatten();
                body.for_each(|s| self.visit_stmt(s));
                self.clauses(invariants);
                for d in decreases {
                    self.visit_decreases(d);
                }
                for e in modifies {
                    self.visit_expr(e);
                }
                if let Some(e) = cond {
                    self.visit_expr(e);
                }
            }
            _ => walk_stmt(self, stmt),
        }
    }
}

/// The alternatives of a pattern.
fn shapes(ctx: &ResolverCtx, pattern: &TypedPattern) -> Vec<Shape> {
    match pattern {
        TypedPattern::Wildcard(..) | TypedPattern::Var(_) => vec![Shape::Any],
        TypedPattern::Lit(e) => vec![Shape::Node(Head::Literal(literal(ctx, e)), Vec::new())],
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => nodes(ctx, &Head::Constructor(datatype.0, *ctor_idx), args),
        TypedPattern::Tuple { elems, .. } => nodes(ctx, &Head::Tuple, elems),
        TypedPattern::Or { left, right, .. } => [shapes(ctx, left), shapes(ctx, right)].concat(),
    }
}

fn nodes(ctx: &ResolverCtx, head: &Head, parts: &[TypedPattern]) -> Vec<Shape> {
    let mut rows: Vec<Vec<Shape>> = vec![Vec::new()];
    for part in parts {
        let alternatives = shapes(ctx, part);
        rows = (rows.iter())
            .flat_map(|row| {
                (alternatives.iter())
                    .map(|shape| [row.as_slice(), std::slice::from_ref(shape)].concat())
            })
            .collect();
    }
    let rows = rows.into_iter();
    rows.map(|args| Shape::Node(head.clone(), args)).collect()
}

/// The digits of an integer literal in base 10, without `_` and zeros at the start.
pub(crate) fn integer(text: &str) -> String {
    let text = text.replace('_', "");
    let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) else {
        let digits = text.trim_start_matches('0');
        return if digits.is_empty() { "0" } else { digits }.to_owned();
    };
    // The decimal digits, with the last one first.
    let mut digits: Vec<u32> = vec![0];
    for digit in hex.chars().filter_map(|c| c.to_digit(16)) {
        let mut carry = digit;
        for d in &mut digits {
            let value = *d * 16 + carry;
            *d = value % 10;
            carry = value / 10;
        }
        while carry > 0 {
            digits.push(carry % 10);
            carry /= 10;
        }
    }
    let digits = digits.iter().rev();
    digits.filter_map(|&d| char::from_digit(d, 10)).collect()
}

/// A real literal without `_` and zeros that have no effect.
fn real(text: &str) -> String {
    let text = text.replace('_', "");
    if text.contains(['e', 'E']) {
        return text;
    }
    let (whole, fraction) = text.split_once('.').unwrap_or((&text, ""));
    format!("{}.{}", integer(whole), fraction.trim_end_matches('0'))
}

/// A text that is the same for equal literals.
fn literal(ctx: &ResolverCtx, e: &TypedExpr) -> String {
    // Dafny compares characters and strings as they are in the source, so `'a'` and `'\U{61}'` are
    // not equal. The length shows whether one of them has an escape sequence.
    let width = |e: &TypedExpr| e.span.end - e.span.start;
    match &e.kind {
        TypedExprKind::BoolLit(b) => format!("bool {b}"),
        TypedExprKind::Null => "null".to_owned(),
        TypedExprKind::IntLit(text) => format!("int {}", integer(text)),
        TypedExprKind::RealLit(text) => format!("real {}", real(text)),
        TypedExprKind::CharLit(text, unit) => format!("char {} {unit:?} {text}", width(e)),
        TypedExprKind::StringLit(text, units) => format!("string {} {units:?} {text}", width(e)),
        TypedExprKind::ConstRef(id, ..) => {
            let constant = ctx.program.find_const(*id);
            let value = constant.and_then(|c| c.init.as_ref());
            value.map_or_else(|| format!("const {id:?}"), |value| literal(ctx, value))
        }
        TypedExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => match literal(ctx, expr) {
            zero if matches!(zero.as_str(), "int 0" | "real 0.") => zero,
            other => format!("-{other}"),
        },
        // Other patterns are different from all literals.
        _ => format!("at {:?}", e.span),
    }
}
