//! Finds the cases of a match statement in which Dafny checks that no case is missing.
//!
//! Dafny compiles a match into tests of one position at a time. If the cases have only literals
//! at a position, the last literal gets a check, and the state after it has the end of the match
//! as its position.

use std::collections::HashSet;

use bayleaf_syntax::{Expr, LoadedUnit, MatchCaseStmt, Pattern, TopDecl};

/// The names of the datatype constructors, which a pattern can use without parentheses.
pub(super) fn constructor_names(units: &[LoadedUnit]) -> HashSet<String> {
    fn collect(decls: &[TopDecl], out: &mut HashSet<String>) {
        for decl in decls {
            match decl {
                TopDecl::Module(m) => collect(&m.decls, out),
                TopDecl::Datatype(d) => out.extend(d.ctors.iter().map(|c| c.name.name.clone())),
                _ => {}
            }
        }
    }
    let mut out = HashSet::new();
    for unit in units {
        collect(&unit.program.decls, &mut out);
    }
    out
}

/// The indices of the cases in the order of Dafny's tests, and whether the body of a case is in a
/// block that starts with the state after such a check.
///
/// A case can have more than one test, and Dafny has a copy of the body for each. This program has
/// only one. If a copy is in a block without the check, Dafny shows the states of the body anyway.
pub(super) fn compile_cases(
    cases: &[MatchCaseStmt],
    constructors: &HashSet<String>,
) -> Vec<(usize, bool)> {
    let mut rows = Vec::new();
    for (index, case) in cases.iter().enumerate() {
        for pattern in alternatives(&case.pattern) {
            rows.push(Row {
                case: index,
                columns: vec![Some(pattern)],
            });
        }
    }
    let mut copies = Vec::new();
    visit(&rows, constructors, false, &mut copies);
    let last_checked = copies.iter().rev().find(|c| c.1).map(|c| c.0);
    let mut order: Vec<usize> = (0..cases.len()).collect();
    for &(case, _) in &copies {
        order.retain(|&c| c != case);
        order.push(case);
    }
    let is_checked = |case| {
        let mut own = copies.iter().filter(|c| c.0 == case).peekable();
        last_checked == Some(case) || (own.peek().is_some() && own.all(|c| c.1))
    };
    order.into_iter().map(|c| (c, is_checked(c))).collect()
}

fn alternatives(pattern: &Pattern) -> Vec<&Pattern> {
    match pattern {
        Pattern::Or { left, right, .. } => {
            let mut all = alternatives(left);
            all.extend(alternatives(right));
            all
        }
        other => vec![other],
    }
}

#[derive(Clone)]
struct Row<'a> {
    case: usize,
    /// The patterns that are not tested yet. `None` matches everything.
    columns: Vec<Option<&'a Pattern>>,
}

impl<'a> Row<'a> {
    fn first(&self) -> Option<&'a Pattern> {
        self.columns.first().copied().flatten()
    }

    fn rest(&self) -> Vec<Option<&'a Pattern>> {
        self.columns.iter().skip(1).copied().collect()
    }
}

enum Head<'a> {
    Any,
    Literal(String),
    /// The name of a constructor, empty for a tuple, and its arguments.
    Constructor(&'a str, &'a [Pattern]),
}

fn head<'a>(pattern: Option<&'a Pattern>, constructors: &HashSet<String>) -> Head<'a> {
    match pattern {
        Some(Pattern::Lit(literal)) => Head::Literal(literal_text(literal)),
        Some(Pattern::Ctor { path, args, .. }) => {
            Head::Constructor(path.last().map_or("", |n| &n.name), args)
        }
        Some(Pattern::Tuple { elems, .. }) => Head::Constructor("", elems),
        Some(Pattern::Ident(name)) if constructors.contains(&name.name) => {
            Head::Constructor(&name.name, &[])
        }
        Some(Pattern::Typed { inner, .. }) => head(Some(inner), constructors),
        _ => Head::Any,
    }
}

fn literal_text(literal: &Expr) -> String {
    match literal {
        Expr::BoolLit(value, _) => value.to_string(),
        Expr::IntLit(text, _)
        | Expr::RealLit(text, _)
        | Expr::StringLit(text, ..)
        | Expr::CharLit(text, ..) => text.clone(),
        Expr::Unary { expr, .. } => format!("-{}", literal_text(expr)),
        Expr::Approximate(expr, _) => format!("~{}", literal_text(expr)),
        _ => String::new(),
    }
}

/// Add the case of each test to `copies`. `is_checked` tells whether the current block starts with
/// the state after a check.
fn visit(
    rows: &[Row<'_>],
    constructors: &HashSet<String>,
    is_checked: bool,
    copies: &mut Vec<(usize, bool)>,
) {
    if rows.iter().all(|r| r.columns.is_empty()) {
        copies.extend(rows.first().map(|row| (row.case, is_checked)));
        return;
    }
    let mut keys: Vec<(String, usize)> = Vec::new();
    let mut has_any = false;
    let mut has_literal = false;
    for row in rows {
        let key = match head(row.first(), constructors) {
            Head::Any => {
                has_any = true;
                continue;
            }
            Head::Literal(text) => {
                has_literal = true;
                (text, 0)
            }
            Head::Constructor(name, args) => (name.to_owned(), args.len()),
        };
        if !keys.iter().any(|(name, _)| *name == key.0) {
            keys.push(key);
        }
    }
    let last = keys.len().checked_sub(1);
    for (at, (key, arity)) in keys.iter().enumerate() {
        let mut branch = Vec::new();
        for row in rows {
            let mut columns = match head(row.first(), constructors) {
                Head::Any => vec![None; *arity],
                Head::Literal(text) if text == *key => Vec::new(),
                Head::Constructor(name, args) if name == key => args.iter().map(Some).collect(),
                _ => continue,
            };
            columns.extend(row.rest());
            branch.push(Row {
                case: row.case,
                columns,
            });
        }
        let is_last_literal = has_literal && !has_any && last == Some(at);
        visit(&branch, constructors, is_last_literal, copies);
    }
    if has_any {
        let default: Vec<Row<'_>> = rows
            .iter()
            .filter(|r| matches!(head(r.first(), constructors), Head::Any))
            .map(|r| Row {
                case: r.case,
                columns: r.rest(),
            })
            .collect();
        visit(
            &default,
            constructors,
            is_checked && keys.is_empty(),
            copies,
        );
    }
}
