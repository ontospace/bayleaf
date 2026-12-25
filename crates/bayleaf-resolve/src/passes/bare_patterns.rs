//! The warnings of `--warn-missing-constructor-parentheses`.

use bayleaf_core::{Diagnostic, Span};
use bayleaf_syntax::{Expr, LoadedUnit, Pattern, UnOp};

use crate::model::hir::{
    SpecClauseHir, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind,
};
use crate::model::scope::ResolverCtx;
use crate::validate::visitor::{HirVisitor, walk_expr, walk_stmt};

impl ResolverCtx {
    /// Remembers that `pat` has no parentheses that Dafny knows. A tuple pattern has none, because
    /// for Dafny it is a pattern with a hidden constructor.
    pub fn record_bare_pattern(&mut self, pat: &Pattern, span: Span) {
        if let Some(patterns) = &mut self.bare_patterns {
            patterns.insert(span, pattern_text(pat));
        }
    }
}

/// Finds the patterns without parentheses in the `match` cases of functions and methods. The
/// warnings of one member are in the order of Dafny.
#[must_use]
pub fn find_bare_patterns(ctx: &ResolverCtx, units: &[LoadedUnit]) -> Vec<Diagnostic> {
    if ctx.bare_patterns.is_none() {
        return Vec::new();
    }
    let mut finder = Finder {
        ctx,
        units,
        found: Vec::new(),
    };
    for f in &ctx.program.functions {
        finder.clauses(&f.ensures);
        finder.clauses(&f.requires);
        f.reads.iter().for_each(|e| finder.visit_expr(e));
        f.decreases.iter().for_each(|d| finder.visit_decreases(d));
        f.body.iter().for_each(|e| finder.visit_expr(e));
    }
    for m in &ctx.program.methods {
        finder.clauses(&m.ensures);
        finder.clauses(&m.requires);
        m.reads.iter().for_each(|e| finder.visit_expr(e));
        m.modifies.iter().for_each(|e| finder.visit_expr(e));
        m.decreases.iter().for_each(|d| finder.visit_decreases(d));
        m.body.iter().flatten().for_each(|s| finder.visit_stmt(s));
    }
    finder.found
}

struct Finder<'a> {
    ctx: &'a ResolverCtx,
    units: &'a [LoadedUnit],
    found: Vec<Diagnostic>,
}

impl Finder<'_> {
    fn clauses(&mut self, clauses: &[SpecClauseHir]) {
        for c in clauses {
            self.visit_expr(&c.expr);
        }
    }

    fn check(&mut self, pattern: &TypedPattern) {
        let (parts, span) = match pattern {
            TypedPattern::Ctor { args, span, .. } => (args, *span),
            TypedPattern::Tuple { elems, span, .. } => (elems, *span),
            _ => return,
        };
        for part in parts {
            self.check(part);
        }
        let bare = self.ctx.bare_patterns.as_ref();
        if let Some(text) = bare.and_then(|patterns| patterns.get(&span)) {
            let text = self.number_wildcards(text, span);
            let mut span = span;
            if matches!(pattern, TypedPattern::Tuple { .. }) {
                span.end = span.start + 1;
            }
            self.found.push(Diagnostic::warning(
                span,
                format!("Constructor name '{text}' should be followed by parentheses"),
            ));
        }
    }

    /// Gives each `_` in the text its name in Dafny, which numbers them in each file.
    fn number_wildcards(&self, text: &str, span: Span) -> String {
        let unit = self.units.iter().find(|u| u.file_id == span.file.source());
        let first = unit.map_or(0, |unit| {
            let wildcards = &unit.program.wildcards;
            wildcards.partition_point(|start| *start < span.start)
        });
        let mut parts = text.split(WILDCARD);
        let mut out = parts.next().unwrap_or_default().to_owned();
        for (number, part) in (first..).zip(parts) {
            out.push_str("_v");
            out.push_str(&number.to_string());
            out.push_str(part);
        }
        out
    }
}

impl HirVisitor for Finder<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::Match { cases, .. } = &expr.kind {
            for case in cases {
                self.check(&case.pattern);
            }
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::Match { cases, .. } = &stmt.kind {
            for case in cases {
                self.check(&case.pattern);
            }
        }
        if let TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } = &stmt.kind
        {
            // Dafny visits the specification of a loop first.
            self.clauses(invariants);
            for d in decreases {
                self.visit_decreases(d);
            }
            for e in modifies.iter().chain(cond) {
                self.visit_expr(e);
            }
            body.iter().flatten().for_each(|s| self.visit_stmt(s));
            return;
        }
        walk_stmt(self, stmt);
    }
}

/// Stands for a `_` that has no number yet. Source text cannot contain this character.
const WILDCARD: char = '\0';

fn pattern_text(pat: &Pattern) -> String {
    let call = |name: &str, args: &[Pattern]| {
        if args.is_empty() {
            return name.to_owned();
        }
        let args: Vec<String> = args.iter().map(pattern_text).collect();
        format!("{name}({})", args.join(", "))
    };
    match pat {
        Pattern::Wildcard(_) => WILDCARD.to_string(),
        Pattern::Ident(ident) => ident.name.clone(),
        Pattern::Lit(expr) => literal_text(expr),
        Pattern::Ctor { path, args, .. } => {
            let path: Vec<&str> = path.iter().map(|ident| ident.name.as_str()).collect();
            call(&path.join("."), args)
        }
        Pattern::Tuple { elems, .. } => call(&format!("_#Make{}", elems.len()), elems),
        Pattern::Or { left, right, .. } => {
            format!("{} | {}", pattern_text(left), pattern_text(right))
        }
        Pattern::Typed { inner, .. } => pattern_text(inner),
    }
}

fn literal_text(expr: &Expr) -> String {
    match expr {
        Expr::BoolLit(value, _) => value.to_string(),
        Expr::IntLit(digits, _) => {
            let digits = digits.replace('_', "");
            let hex = digits
                .strip_prefix("0x")
                .map(|h| u128::from_str_radix(h, 16));
            match hex {
                Some(Ok(value)) => value.to_string(),
                _ => digits,
            }
        }
        Expr::RealLit(digits, _) => {
            let digits = digits.replace('_', "");
            let Some((whole, fraction)) = digits.split_once('.') else {
                return digits;
            };
            let fraction = fraction.trim_end_matches('0');
            let fraction = if fraction.is_empty() { "0" } else { fraction };
            format!("{whole}.{fraction}")
        }
        Expr::StringLit(text, ..) => format!("\"{}\"", escaped(text, '"')),
        Expr::CharLit(text, ..) => format!("'{}'", escaped(text, '\'')),
        Expr::Null(_) => "null".to_owned(),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
            ..
        } => format!("-{}", literal_text(expr)),
        _ => String::new(),
    }
}

fn escaped(text: &str, quote: char) -> String {
    let mut out = String::new();
    for ch in text.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            '\\' => out.push_str("\\\\"),
            _ if ch == quote => {
                out.push('\\');
                out.push(ch);
            }
            _ => out.push(ch),
        }
    }
    out
}
