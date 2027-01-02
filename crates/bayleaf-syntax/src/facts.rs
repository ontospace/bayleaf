//! What a program declares, assumes and claims, as JSON for tools that audit Dafny sources.
//!
//! All facts come from the syntax tree, before name resolution.
#![allow(clippy::too_many_lines)]

use bayleaf_core::{
    DafnyOptions, Diagnostic, SourceMap, Span, diagnostics_to_rich_json, json_string,
};

use crate::lexer::lex;
use crate::loader::has_errors;
use crate::model::ast::{
    AssignRhs, Attribute, BinOp, BlockStmt, BoundVar, CalcLine, ClassDecl, ConstDecl, DatatypeCtor,
    DatatypeDecl, DecreasesItem, ExpectKind, Expr, FrameExpr, FunctionDecl, FunctionKind, Ident,
    IteratorDecl, MatchCaseExpr, MatchCaseStmt, MethodDecl, MethodKind, ModuleDecl, NewtypeDecl,
    Param, Pattern, Program, SpecClause, Stmt, TopDecl, TraitDecl, TypeDecl, TypeSynonymRhs, UnOp,
    VarInit, Witness,
};
use crate::model::token::Token;
use crate::parser::{expr_span, parse_file};

/// Parse `source` and describe its members, specifications, proof statements and attributes.
///
/// Returns JSON. A source with errors gives only `{"ok":false,"diagnostics":[...]}`, so that it
/// cannot look like a program without assumptions. Otherwise, the result is
/// `{"ok":true,"diagnostics":[...],"members":[...],"statements":[...],"loops":[...],"blocks":[...],"attributes":[...]}`:
///
/// - `members`: `{name,kind,span,has_body,attributes,requires,ensures,decreases}` for each method,
///   lemma, constructor, function, predicate and iterator.
/// - `statements`: `{kind,member,span,expression}` for each `assert`, `assume` and `expect`, also
///   inside expressions, after `:-`, and for `:| assume`.
/// - `loops`: `{member,span,has_body,invariants,decreases}`.
/// - `blocks`: `{kind,member,span,has_body,ensures}` for each `forall` statement and `opaque` block.
/// - `attributes`: `{name,at,args,member,span}` for each attribute in the source. `at` is true for
///   the form `@Name`.
///
/// `member` is the full name of the innermost enclosing declaration, or `null`. An expression is
/// `{text,span,literal,tree}`. `text` has the tokens of the expression with uniform spaces and no
/// comments. `literal` is the value of `true` or `false`, also with parentheses or `!`, and `null`
/// for all other expressions. `tree` has the logical, relational and arithmetic operators, without
/// parentheses; each other expression is a leaf `{"kind":"term","text":string}`.
///
/// This function does not resolve names and does not read included files.
#[must_use]
pub fn program_facts(source: &str, filename: &str, unicode_char: bool) -> String {
    let opts = DafnyOptions {
        unicode_char,
        unicode_char_explicit_false: !unicode_char,
        ..DafnyOptions::default()
    };
    let mut sources = SourceMap::new();
    let file = sources.add_file(filename, false, source.to_owned());
    let (tokens, mut diagnostics) = lex(file, source, unicode_char);
    let (program, parse_diagnostics) = parse_file(&mut sources, file, &tokens, &opts);
    diagnostics.extend(parse_diagnostics);
    if has_errors(&diagnostics) {
        return format!(
            "{{\"ok\":false,\"diagnostics\":{}}}",
            diagnostics_to_rich_json(&sources, &diagnostics)
        );
    }
    let mut facts = Facts {
        sources: &sources,
        source,
        tokens: &tokens,
        scope: Vec::new(),
        member: None,
        spans: Vec::new(),
        members: Vec::new(),
        statements: Vec::new(),
        loops: Vec::new(),
        blocks: Vec::new(),
        attributes: Vec::new(),
    };
    facts.program(&program);
    facts.into_json(&diagnostics)
}

struct Facts<'a> {
    sources: &'a SourceMap,
    source: &'a str,
    tokens: &'a [Token],
    /// The names of the enclosing modules and types.
    scope: Vec<String>,
    /// The full name of the innermost enclosing declaration.
    member: Option<String>,
    /// The ranges of all declarations that [`Self::member`] can name, outer ones first.
    spans: Vec<(Span, String)>,
    members: Vec<String>,
    statements: Vec<String>,
    loops: Vec<String>,
    blocks: Vec<String>,
    attributes: Vec<String>,
}

fn array(items: impl IntoIterator<Item = String>) -> String {
    let items: Vec<_> = items.into_iter().collect();
    format!("[{}]", items.join(","))
}

/// The value of `true` or `false`, also in parentheses or after `!`.
fn literal(expr: &Expr) -> Option<bool> {
    match expr {
        Expr::BoolLit(value, _) => Some(*value),
        Expr::Paren(inner, _) => literal(inner),
        Expr::Unary {
            op: UnOp::Not,
            expr,
            ..
        } => literal(expr).map(|value| !value),
        _ => None,
    }
}

const fn op_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Equiv => "<==>",
        BinOp::Implies => "==>",
        BinOp::Explies => "<==",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::Eq => "==",
        BinOp::Neq => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::In => "in",
        BinOp::NotIn => "!in",
        BinOp::Disjoint => "!!",
        BinOp::ShiftLeft => "<<",
        BinOp::ShiftRight => ">>",
        BinOp::BvRotateLeft => "RotateLeft",
        BinOp::BvRotateRight => "RotateRight",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::DecreasesTo => "decreases to",
        BinOp::NonincreasesTo => "nonincreases to",
    }
}

const fn function_kind(kind: FunctionKind) -> &'static str {
    match kind {
        FunctionKind::Function | FunctionKind::FunctionMethod => "function",
        FunctionKind::Predicate | FunctionKind::PredicateMethod => "predicate",
        FunctionKind::LeastPredicate => "least predicate",
        FunctionKind::GreatestPredicate => "greatest predicate",
        FunctionKind::TwostateFunction => "twostate function",
        FunctionKind::TwostatePredicate => "twostate predicate",
    }
}

const fn method_kind(kind: MethodKind) -> &'static str {
    match kind {
        MethodKind::Method => "method",
        MethodKind::Lemma => "lemma",
        MethodKind::Constructor => "constructor",
        MethodKind::LeastLemma => "least lemma",
        MethodKind::GreatestLemma => "greatest lemma",
        MethodKind::TwostateLemma => "twostate lemma",
    }
}

impl Facts<'_> {
    fn into_json(self, diagnostics: &[Diagnostic]) -> String {
        format!(
            "{{\"ok\":true,\"diagnostics\":{},\"members\":{},\"statements\":{},\"loops\":{},\"blocks\":{},\"attributes\":{}}}",
            diagnostics_to_rich_json(self.sources, diagnostics),
            array(self.members),
            array(self.statements),
            array(self.loops),
            array(self.blocks),
            array(self.attributes),
        )
    }

    fn program(&mut self, program: &Program) {
        program.decls.walk(self);
        for attr in &program.unused_attrs {
            self.member = (self.spans.iter().rev())
                .find(|(span, _)| span.start <= attr.span.start && attr.span.end <= span.end)
                .map(|(_, name)| name.clone());
            attr.walk(self);
        }
    }

    /// The tokens of `span`, with spaces that do not depend on the layout of the source.
    fn text(&self, span: Span) -> String {
        let first = (self.tokens).partition_point(|token| token.span.start < span.start);
        let mut text = String::new();
        let mut previous = "";
        for token in self.tokens.iter().skip(first) {
            if token.span.start >= span.end {
                break;
            }
            let range = token.span.start as usize..token.span.end as usize;
            let part = self.source.get(range).unwrap_or_default();
            let closes = matches!(part, ")" | "]" | "," | "." | ";");
            let opens = matches!(previous, "(" | "[" | "." | "!");
            let applies = matches!(part, "(" | "[")
                && previous.ends_with(|c: char| {
                    c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | ')' | ']')
                });
            if !text.is_empty() && !closes && !opens && !applies {
                text.push(' ');
            }
            text.push_str(part);
            previous = part;
        }
        text
    }

    fn tree(&self, expr: &Expr) -> String {
        match expr {
            Expr::Paren(inner, _) => self.tree(inner),
            Expr::BoolLit(value, _) => format!("{{\"kind\":\"bool\",\"value\":{value}}}"),
            Expr::IntLit(value, _) => {
                format!("{{\"kind\":\"int\",\"value\":{}}}", json_string(value))
            }
            Expr::RealLit(value, _) => {
                format!("{{\"kind\":\"real\",\"value\":{}}}", json_string(value))
            }
            Expr::Unary {
                op: op @ (UnOp::Not | UnOp::Neg),
                expr,
                ..
            } => format!(
                "{{\"kind\":\"{}\",\"operand\":{}}}",
                if *op == UnOp::Not { "not" } else { "neg" },
                self.tree(expr)
            ),
            Expr::Binary {
                op, left, right, ..
            } => format!(
                "{{\"kind\":\"binary\",\"op\":\"{}\",\"left\":{},\"right\":{}}}",
                op_text(*op),
                self.tree(left),
                self.tree(right)
            ),
            Expr::ChainedRel { first, ops, .. } => format!(
                "{{\"kind\":\"chain\",\"first\":{},\"rest\":{}}}",
                self.tree(first),
                array(ops.iter().map(|(op, operand)| {
                    format!(
                        "{{\"op\":\"{}\",\"operand\":{}}}",
                        op_text(*op),
                        self.tree(operand)
                    )
                }))
            ),
            _ => format!(
                "{{\"kind\":\"term\",\"text\":{}}}",
                json_string(&self.text(expr_span(expr)))
            ),
        }
    }

    fn expression(&self, expr: &Expr) -> String {
        let span = expr_span(expr);
        format!(
            "{{\"text\":{},\"span\":{},\"literal\":{},\"tree\":{}}}",
            json_string(&self.text(span)),
            span_to_range(self.sources, span),
            literal(expr).map_or_else(|| "null".to_owned(), |value| value.to_string()),
            self.tree(expr)
        )
    }

    fn member_json(&self) -> String {
        (self.member.as_deref()).map_or_else(|| "null".to_owned(), json_string)
    }

    fn attribute(&self, attr: &Attribute) -> String {
        format!(
            "{{\"name\":{},\"at\":{},\"args\":{},\"member\":{},\"span\":{}}}",
            json_string(&attr.name),
            attr.is_at_attr,
            array(attr.args.iter().map(|arg| self.expression(arg))),
            self.member_json(),
            span_to_range(self.sources, attr.span)
        )
    }

    fn requires(&self, specs: &[SpecClause]) -> String {
        array(specs.iter().filter_map(|spec| match spec {
            SpecClause::Requires { expr, .. } => Some(self.expression(expr)),
            _ => None,
        }))
    }

    fn ensures(&self, specs: &[SpecClause]) -> String {
        array(specs.iter().filter_map(|spec| match spec {
            SpecClause::Ensures { expr, .. } => Some(self.expression(expr)),
            _ => None,
        }))
    }

    fn invariants(&self, specs: &[SpecClause]) -> String {
        array(specs.iter().filter_map(|spec| match spec {
            SpecClause::Invariant { expr, .. } => Some(self.expression(expr)),
            _ => None,
        }))
    }

    fn decreases(&self, specs: &[SpecClause]) -> String {
        let items = specs.iter().filter_map(|spec| match spec {
            SpecClause::Decreases { items, .. } => Some(items),
            _ => None,
        });
        array(items.flatten().map(|item| match item {
            DecreasesItem::Star(span) => self.expression(&Expr::Wildcard(*span)),
            DecreasesItem::Expr(expr) => self.expression(expr),
        }))
    }

    /// Record the facts that `walk` finds as facts of the declaration `name`.
    fn in_declaration(&mut self, name: &str, span: Span, walk: impl FnOnce(&mut Self)) {
        let mut path = self.scope.join(".");
        if !path.is_empty() {
            path.push('.');
        }
        path.push_str(name);
        self.spans.push((span, path.clone()));
        let outer = self.member.replace(path);
        walk(self);
        self.member = outer;
    }

    /// Like [`Self::in_declaration`], for a module or a type with `decls`.
    fn in_scope(
        &mut self,
        name: &str,
        span: Span,
        decls: &[TopDecl],
        walk: impl FnOnce(&mut Self),
    ) {
        self.in_declaration(name, span, |facts| {
            walk(facts);
            facts.scope.push(name.to_owned());
            for decl in decls {
                decl.walk(facts);
            }
            facts.scope.pop();
        });
    }

    fn push_member(
        &mut self,
        kind: &str,
        span: Span,
        has_body: bool,
        attrs: &[Attribute],
        specs: &[SpecClause],
    ) {
        let member = format!(
            "{{\"name\":{},\"kind\":\"{kind}\",\"span\":{},\"has_body\":{has_body},\"attributes\":{},\"requires\":{},\"ensures\":{},\"decreases\":{}}}",
            self.member_json(),
            span_to_range(self.sources, span),
            array(attrs.iter().map(|attr| self.attribute(attr))),
            self.requires(specs),
            self.ensures(specs),
            self.decreases(specs)
        );
        self.members.push(member);
    }

    fn push_statement(&mut self, kind: &str, span: Span, expr: &Expr) {
        let statement = format!(
            "{{\"kind\":\"{kind}\",\"member\":{},\"span\":{},\"expression\":{}}}",
            self.member_json(),
            span_to_range(self.sources, span),
            self.expression(expr)
        );
        self.statements.push(statement);
    }

    fn push_loop(&mut self, span: Span, has_body: bool, specs: &[SpecClause]) {
        let item = format!(
            "{{\"member\":{},\"span\":{},\"has_body\":{has_body},\"invariants\":{},\"decreases\":{}}}",
            self.member_json(),
            span_to_range(self.sources, span),
            self.invariants(specs),
            self.decreases(specs)
        );
        self.loops.push(item);
    }

    fn push_block(&mut self, kind: &str, span: Span, has_body: bool, ensures: &str) {
        let block = format!(
            "{{\"kind\":\"{kind}\",\"member\":{},\"span\":{},\"has_body\":{has_body},\"ensures\":{ensures}}}",
            self.member_json(),
            span_to_range(self.sources, span)
        );
        self.blocks.push(block);
    }
}

/// The exact range of `span`. Messages have another position, such as the name of a declaration.
fn span_to_range(sources: &SourceMap, span: Span) -> String {
    let (Some(start), Some(end)) = (
        position(sources, span, span.start),
        position(sources, span, span.end.max(span.start)),
    ) else {
        return "null".to_owned();
    };
    let file = (sources.get(span.file)).map_or_else(String::new, |file| file.display_path(false));
    format!(
        "{{\"file\":{},\"line\":{},\"column\":{},\"end_line\":{},\"end_column\":{}}}",
        json_string(&file),
        start.0,
        start.1,
        end.0,
        end.1
    )
}

fn position(sources: &SourceMap, span: Span, offset: u32) -> Option<(u32, u32)> {
    let position = sources.get(span.file)?.line_col(offset);
    Some((position.line, position.col_one_based))
}

/// A part of the syntax tree that can contain attributes, statements or expressions.
trait Walk {
    fn walk(&self, facts: &mut Facts<'_>);
}

impl<T: Walk> Walk for [T] {
    fn walk(&self, facts: &mut Facts<'_>) {
        for item in self {
            item.walk(facts);
        }
    }
}

impl<T: Walk> Walk for Vec<T> {
    fn walk(&self, facts: &mut Facts<'_>) {
        self.as_slice().walk(facts);
    }
}

impl<T: Walk> Walk for Option<T> {
    fn walk(&self, facts: &mut Facts<'_>) {
        if let Some(item) = self {
            item.walk(facts);
        }
    }
}

impl<T: Walk> Walk for Box<T> {
    fn walk(&self, facts: &mut Facts<'_>) {
        (**self).walk(facts);
    }
}

impl<A: Walk, B: Walk> Walk for (A, B) {
    fn walk(&self, facts: &mut Facts<'_>) {
        self.0.walk(facts);
        self.1.walk(facts);
    }
}

/// Walks the named fields. The `skip` fields have no expressions; the compiler finds a new field
/// that is in neither list.
macro_rules! walk_struct {
    ($name:ident { $($field:ident),* } skip { $($skip:ident),* }) => {
        impl Walk for $name {
            fn walk(&self, facts: &mut Facts<'_>) {
                let Self { $($field,)* $($skip: _,)* } = self;
                $($field.walk(facts);)*
            }
        }
    };
}

walk_struct!(Param { attrs, default } skip { is_ghost, is_new, is_older, name, ty, span });
walk_struct!(DatatypeCtor { attrs, params } skip { is_ghost, name, span });
walk_struct!(BlockStmt { stmts } skip { span });
walk_struct!(MatchCaseStmt { attrs, pattern, body } skip { span });
walk_struct!(MatchCaseExpr { attrs, pattern, body } skip { span });
walk_struct!(CalcLine { expr, op_k, hints } skip { op });
walk_struct!(BoundVar { attrs, domain, range } skip { name, ty, destruct_path, span });

impl Walk for Attribute {
    fn walk(&self, facts: &mut Facts<'_>) {
        let attribute = facts.attribute(self);
        facts.attributes.push(attribute);
        self.args.walk(facts);
    }
}

fn path_text(path: &[Ident]) -> String {
    let names: Vec<_> = path.iter().map(|ident| ident.name.as_str()).collect();
    names.join(".")
}

impl Walk for TopDecl {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Module(ModuleDecl {
                attrs,
                name,
                decls,
                span,
                ..
            }) => facts.in_scope(&path_text(name), *span, decls, |f| attrs.walk(f)),
            Self::Import(import) => import.attrs.walk(facts),
            Self::Export(export) => export.attrs.walk(facts),
            Self::Datatype(DatatypeDecl {
                attrs,
                name,
                ctors,
                members,
                span,
                ..
            }) => facts.in_scope(&name.name, *span, members, |f| {
                attrs.walk(f);
                ctors.walk(f);
            }),
            Self::Class(ClassDecl {
                attrs,
                name,
                members,
                span,
                ..
            })
            | Self::Trait(TraitDecl {
                attrs,
                name,
                members,
                span,
                ..
            }) => facts.in_scope(&name.name, *span, members, |f| attrs.walk(f)),
            Self::TypeDecl(TypeDecl {
                attrs,
                name,
                rhs,
                members,
                span,
                ..
            }) => facts.in_scope(&name.name, *span, members, |f| {
                attrs.walk(f);
                match rhs {
                    Some(TypeSynonymRhs::Subset {
                        constraint,
                        witness,
                        ..
                    }) => {
                        constraint.walk(f);
                        witness.walk(f);
                    }
                    Some(TypeSynonymRhs::Synonym(_)) | None => {}
                }
            }),
            Self::Newtype(NewtypeDecl {
                attrs,
                name,
                constraint,
                witness,
                members,
                span,
                ..
            }) => facts.in_scope(&name.name, *span, members, |f| {
                attrs.walk(f);
                constraint.walk(f);
                witness.walk(f);
            }),
            Self::Const(ConstDecl {
                attrs,
                name,
                init,
                span,
                ..
            }) => facts.in_declaration(&name.name, *span, |f| {
                attrs.walk(f);
                init.walk(f);
            }),
            Self::Field(field) => field.attrs.walk(facts),
            Self::Function(FunctionDecl {
                attrs,
                kind,
                name,
                params,
                specs,
                body,
                by_method,
                span,
                ..
            }) => facts.in_declaration(&name.name, *span, |f| {
                f.push_member(function_kind(*kind), *span, body.is_some(), attrs, specs);
                attrs.walk(f);
                params.walk(f);
                specs.walk(f);
                body.walk(f);
                by_method.walk(f);
            }),
            Self::Method(MethodDecl {
                attrs,
                kind,
                name,
                params,
                returns,
                specs,
                body,
                span,
                ..
            }) => {
                let name = name.as_ref().map_or("_ctor", |name| name.name.as_str());
                facts.in_declaration(name, *span, |f| {
                    f.push_member(method_kind(*kind), *span, body.is_some(), attrs, specs);
                    attrs.walk(f);
                    params.walk(f);
                    returns.walk(f);
                    specs.walk(f);
                    body.walk(f);
                });
            }
            Self::Iterator(IteratorDecl {
                attrs,
                name,
                params,
                yields,
                specs,
                body,
                span,
                ..
            }) => facts.in_declaration(&name.name, *span, |f| {
                f.push_member("iterator", *span, body.is_some(), attrs, specs);
                attrs.walk(f);
                params.walk(f);
                yields.walk(f);
                specs.walk(f);
                body.walk(f);
            }),
        }
    }
}

impl Walk for Witness {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Expr { expr, .. } => expr.walk(facts),
            Self::Star => {}
        }
    }
}

impl Walk for SpecClause {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Requires { attrs, expr, .. }
            | Self::Ensures { attrs, expr, .. }
            | Self::Invariant { attrs, expr, .. } => {
                attrs.walk(facts);
                expr.walk(facts);
            }
            Self::Reads { attrs, frames, .. } | Self::Modifies { attrs, frames, .. } => {
                attrs.walk(facts);
                frames.walk(facts);
            }
            Self::Decreases { attrs, items, .. } => {
                attrs.walk(facts);
                items.walk(facts);
            }
        }
    }
}

impl Walk for FrameExpr {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Star(_) | Self::StarStar(_) | Self::Backtick(_) => {}
            Self::Expr(expr) => expr.walk(facts),
        }
    }
}

impl Walk for DecreasesItem {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Star(_) => {}
            Self::Expr(expr) => expr.walk(facts),
        }
    }
}

impl Walk for Stmt {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Block(block) => block.walk(facts),
            Self::VarDecl {
                attrs, vars, init, ..
            } => {
                attrs.walk(facts);
                vars.walk(facts);
                init.walk(facts);
            }
            Self::Assign { lhs, rhs, .. } => {
                lhs.walk(facts);
                rhs.walk(facts);
            }
            Self::ByProof { stmt, proof } => {
                stmt.walk(facts);
                proof.walk(facts);
            }
            Self::AssignSuchThat {
                lhs,
                attrs,
                assume,
                predicate,
                op_span,
                ..
            } => {
                if assume.is_some() {
                    facts.push_statement("assume", *op_span, predicate);
                }
                lhs.walk(facts);
                attrs.walk(facts);
                predicate.walk(facts);
            }
            Self::CallOrExpr { expr, by_block, .. } => {
                expr.walk(facts);
                by_block.walk(facts);
            }
            Self::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                guard_vars.walk(facts);
                cond.walk(facts);
                then_branch.walk(facts);
                else_branch.walk(facts);
            }
            Self::IfCase { cases, .. } => {
                for (vars, guard, body, _) in cases {
                    vars.walk(facts);
                    guard.walk(facts);
                    body.walk(facts);
                }
            }
            Self::While {
                cond,
                specs,
                body,
                span,
            } => {
                facts.push_loop(*span, body.is_some(), specs);
                cond.walk(facts);
                specs.walk(facts);
                body.walk(facts);
            }
            Self::For {
                var,
                start,
                end,
                specs,
                body,
                span,
                ..
            } => {
                facts.push_loop(*span, body.is_some(), specs);
                var.walk(facts);
                start.walk(facts);
                end.walk(facts);
                specs.walk(facts);
                body.walk(facts);
            }
            Self::Match {
                scrutinee, cases, ..
            } => {
                scrutinee.walk(facts);
                cases.walk(facts);
            }
            Self::Assert {
                attrs,
                expr,
                by_block,
                span,
                ..
            } => {
                facts.push_statement("assert", *span, expr);
                attrs.walk(facts);
                expr.walk(facts);
                by_block.walk(facts);
            }
            Self::Assume { attrs, expr, span } => {
                facts.push_statement("assume", *span, expr);
                attrs.walk(facts);
                expr.walk(facts);
            }
            Self::Expect {
                attrs,
                expr,
                msg,
                by_block,
                span,
            } => {
                facts.push_statement("expect", *span, expr);
                attrs.walk(facts);
                expr.walk(facts);
                msg.walk(facts);
                by_block.walk(facts);
            }
            Self::Reveal { targets: exprs, .. }
            | Self::Hide { targets: exprs, .. }
            | Self::Return { values: exprs, .. }
            | Self::Yield { values: exprs, .. }
            | Self::Print { args: exprs, .. } => exprs.walk(facts),
            Self::Calc { op_k, lines, .. } => {
                op_k.walk(facts);
                lines.walk(facts);
            }
            Self::Forall {
                attrs,
                binders,
                range,
                ensures,
                body,
                span,
            } => {
                let claims = array(ensures.iter().map(|(_, expr)| facts.expression(expr)));
                facts.push_block("forall", *span, body.is_some(), &claims);
                attrs.walk(facts);
                binders.walk(facts);
                range.walk(facts);
                ensures.walk(facts);
                body.walk(facts);
            }
            Self::Label { stmt, .. } => stmt.walk(facts),
            Self::Modify {
                attrs,
                frames,
                body,
                ..
            } => {
                attrs.walk(facts);
                frames.walk(facts);
                body.walk(facts);
            }
            Self::Opaque { specs, body, span } => {
                let claims = facts.ensures(specs);
                facts.push_block("opaque", *span, true, &claims);
                specs.walk(facts);
                body.walk(facts);
            }
            Self::Break { .. } | Self::Continue { .. } | Self::New(_) | Self::Skeleton(_) => {}
        }
    }
}

impl Walk for VarInit {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Assign(values) => values.walk(facts),
            Self::SuchThat {
                attrs,
                assume,
                pred,
                op_span,
                ..
            } => {
                if assume.is_some() {
                    facts.push_statement("assume", *op_span, pred);
                }
                attrs.walk(facts);
                pred.walk(facts);
            }
        }
    }
}

impl Walk for AssignRhs {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Expr(expr) | Self::BindOrReturn(expr, _) => expr.walk(facts),
            Self::Havoc(_) => {}
            Self::New {
                attrs, dims, init, ..
            } => {
                attrs.walk(facts);
                dims.walk(facts);
                init.walk(facts);
            }
            Self::Expect {
                attrs,
                kind,
                expr,
                msg,
                span,
                ..
            } => {
                let kind = match kind {
                    ExpectKind::Expect => "expect",
                    ExpectKind::Assert => "assert",
                    ExpectKind::Assume => "assume",
                };
                facts.push_statement(kind, *span, expr);
                attrs.walk(facts);
                expr.walk(facts);
                msg.walk(facts);
            }
        }
    }
}

impl Walk for Pattern {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::Wildcard(_) | Self::Ident(_) => {}
            Self::Lit(expr) => expr.walk(facts),
            Self::Ctor { args, .. } => args.walk(facts),
            Self::Tuple { elems, .. } => elems.walk(facts),
            Self::Or { left, right, .. } => {
                left.walk(facts);
                right.walk(facts);
            }
            Self::Typed { inner, .. } => inner.walk(facts),
        }
    }
}

impl Walk for Expr {
    fn walk(&self, facts: &mut Facts<'_>) {
        match self {
            Self::BoolLit(..)
            | Self::IntLit(..)
            | Self::RealLit(..)
            | Self::StringLit(..)
            | Self::CharLit(..)
            | Self::Null(_)
            | Self::This(_)
            | Self::Ident(_)
            | Self::Wildcard(_)
            | Self::TypeAppliedIdent { .. } => {}
            Self::Approximate(expr, _)
            | Self::Ghost(expr, _)
            | Self::Paren(expr, _)
            | Self::Cardinality(expr, _)
            | Self::Allocated(expr, _)
            | Self::Unary { expr, .. }
            | Self::As { expr, .. }
            | Self::Is { expr, .. }
            | Self::Old { expr, .. }
            | Self::Fresh { expr, .. }
            | Self::Member { receiver: expr, .. }
            | Self::TupleIndex { receiver: expr, .. }
            | Self::NamedArg { value: expr, .. } => expr.walk(facts),
            Self::Tuple(elems, _)
            | Self::SeqDisplay(elems, _)
            | Self::SetDisplay { elems, .. }
            | Self::MultisetDisplay { elems, .. } => elems.walk(facts),
            Self::SeqComprehension { len, init, .. } => {
                len.walk(facts);
                init.walk(facts);
            }
            Self::MapDisplay { entries, .. } => entries.walk(facts),
            Self::SetComprehension {
                attrs,
                binders,
                range,
                term,
                map_val,
                ..
            } => {
                attrs.walk(facts);
                binders.walk(facts);
                range.walk(facts);
                term.walk(facts);
                map_val.walk(facts);
            }
            Self::Binary { left, right, .. } => {
                left.walk(facts);
                right.walk(facts);
            }
            Self::ChainedRel { first, ops, .. } => {
                first.walk(facts);
                for (_, operand) in ops {
                    operand.walk(facts);
                }
            }
            Self::MemLoc {
                receiver, indices, ..
            } => {
                receiver.walk(facts);
                indices.walk(facts);
            }
            Self::Call { callee, args, .. } | Self::Apply { callee, args, .. } => {
                callee.walk(facts);
                args.walk(facts);
            }
            Self::Index {
                receiver, indices, ..
            }
            | Self::SubseqLengths {
                receiver,
                lengths: indices,
                ..
            } => {
                receiver.walk(facts);
                indices.walk(facts);
            }
            Self::IndexUpdate {
                receiver,
                index,
                value,
                ..
            } => {
                receiver.walk(facts);
                index.walk(facts);
                value.walk(facts);
            }
            Self::MultiIndexUpdate {
                receiver,
                indices,
                value,
                ..
            } => {
                receiver.walk(facts);
                indices.walk(facts);
                value.walk(facts);
            }
            Self::Slice {
                receiver,
                start,
                end,
                ..
            } => {
                receiver.walk(facts);
                start.walk(facts);
                end.walk(facts);
            }
            Self::DatatypeUpdate {
                receiver, updates, ..
            } => {
                receiver.walk(facts);
                for (_, value) in updates {
                    value.walk(facts);
                }
            }
            Self::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                guard_vars.walk(facts);
                cond.walk(facts);
                then_branch.walk(facts);
                else_branch.walk(facts);
            }
            Self::Let {
                attrs,
                vars,
                rhs,
                body,
                ..
            } => {
                attrs.walk(facts);
                vars.walk(facts);
                rhs.walk(facts);
                body.walk(facts);
            }
            Self::Match {
                scrutinee, cases, ..
            } => {
                scrutinee.walk(facts);
                cases.walk(facts);
            }
            Self::Quantifier {
                attrs,
                binders,
                range,
                body,
                ..
            } => {
                attrs.walk(facts);
                binders.walk(facts);
                range.walk(facts);
                body.walk(facts);
            }
            Self::Lambda {
                params,
                specs,
                body,
                ..
            } => {
                params.walk(facts);
                specs.walk(facts);
                body.walk(facts);
            }
            Self::Unchanged { frames, .. } => frames.walk(facts),
            Self::StmtExpr { stmt, expr, .. } => {
                stmt.walk(facts);
                expr.walk(facts);
            }
            Self::PrefixEq { k, left, right, .. } => {
                k.walk(facts);
                left.walk(facts);
                right.walk(facts);
            }
            Self::PrefixCall {
                callee, k, args, ..
            } => {
                callee.walk(facts);
                k.walk(facts);
                args.walk(facts);
            }
            Self::New {
                attrs, dims, init, ..
            } => {
                attrs.walk(facts);
                dims.walk(facts);
                init.walk(facts);
            }
        }
    }
}
