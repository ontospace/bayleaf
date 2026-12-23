pub mod decl;
pub mod expr;
pub mod stmt;
pub mod ty;

use bayleaf_core::{DafnyOptions, Diagnostic, Span};

use crate::model::ast::{Attribute, Ident, Include, Program};
use crate::model::token::{Token, TokenKind};

const MAX_PARSER_DEPTH: usize = 256;

static EOF_TOKEN: Token = Token {
    kind: TokenKind::Eof,
    span: Span::dummy(),
};

#[derive(Debug, Clone, Copy)]
#[allow(clippy::struct_excessive_bools)]
pub(crate) struct SavedState {
    pos: usize,
    diag_len: usize,
    allow_pipe_binop: bool,
    pending_gt: bool,
    allow_stmt_expr_semi: bool,
    allow_unparen_lambda: bool,
    allow_top_level_new: bool,
}

/// Parse a token stream into a [`Program`] and any syntax diagnostics.
#[must_use]
pub fn parse(tokens: &[Token], opts: &DafnyOptions) -> (Program, Vec<Diagnostic>) {
    let mut parser = Parser::new(tokens, opts.clone());
    let program = parser.parse_program();
    (program, parser.diagnostics)
}

#[allow(clippy::struct_excessive_bools)]
pub(crate) struct Parser<'a> {
    pub(crate) tokens: &'a [Token],
    pub(crate) pos: usize,
    pub(crate) depth: usize,
    pub(crate) opts: DafnyOptions,
    pub(crate) allow_pipe_binop: bool,
    pub(crate) pending_gt: bool,
    pub(crate) allow_stmt_expr_semi: bool,
    pub(crate) allow_unparen_lambda: bool,
    pub(crate) allow_top_level_new: bool,
    pub(crate) diagnostics: Vec<Diagnostic>,
}

impl<'a> Parser<'a> {
    pub(crate) fn new(tokens: &'a [Token], opts: DafnyOptions) -> Self {
        Self {
            tokens,
            pos: 0,
            depth: 0,
            opts,
            allow_pipe_binop: true,
            pending_gt: false,
            allow_stmt_expr_semi: false,
            allow_unparen_lambda: true,
            allow_top_level_new: false,
            diagnostics: Vec::new(),
        }
    }

    pub(crate) fn enter_depth(&mut self) -> bool {
        if self.depth >= MAX_PARSER_DEPTH {
            let sp = self.current().span;
            self.error(
                sp,
                "expression/statement nesting exceeds parser depth limit",
            );
            return false;
        }
        self.depth += 1;
        true
    }

    pub(crate) fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    pub(crate) fn save(&self) -> SavedState {
        SavedState {
            pos: self.pos,
            diag_len: self.diagnostics.len(),
            allow_pipe_binop: self.allow_pipe_binop,
            pending_gt: self.pending_gt,
            allow_stmt_expr_semi: self.allow_stmt_expr_semi,
            allow_unparen_lambda: self.allow_unparen_lambda,
            allow_top_level_new: self.allow_top_level_new,
        }
    }

    pub(crate) fn restore(&mut self, state: SavedState) {
        self.pos = state.pos;
        self.diagnostics.truncate(state.diag_len);
        self.allow_pipe_binop = state.allow_pipe_binop;
        self.pending_gt = state.pending_gt;
        self.allow_stmt_expr_semi = state.allow_stmt_expr_semi;
        self.allow_unparen_lambda = state.allow_unparen_lambda;
        self.allow_top_level_new = state.allow_top_level_new;
    }

    pub(crate) fn current(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .or_else(|| self.tokens.last())
            .unwrap_or(&EOF_TOKEN)
    }

    pub(crate) fn prev_span(&self) -> Span {
        if self.pos > 0
            && let Some(tok) = self.tokens.get(self.pos - 1)
        {
            return tok.span;
        }
        self.current().span
    }

    pub(crate) fn peek_kind(&self, offset: usize) -> &TokenKind {
        if self.pending_gt {
            if offset == 0 {
                return &TokenKind::Gt;
            }
            return self
                .tokens
                .get(self.pos + offset - 1)
                .or_else(|| self.tokens.last())
                .map_or(&TokenKind::Eof, |t| &t.kind);
        }
        self.tokens
            .get(self.pos + offset)
            .or_else(|| self.tokens.last())
            .map_or(&TokenKind::Eof, |t| &t.kind)
    }

    pub(crate) fn at(&self, kind: &TokenKind) -> bool {
        self.peek_kind(0) == kind
    }

    pub(crate) fn at_gt(&self) -> bool {
        self.pending_gt || self.at(&TokenKind::Gt) || self.at(&TokenKind::ShiftRight)
    }

    pub(crate) fn expect_gt(&mut self, msg: &str) -> Span {
        if self.pending_gt {
            self.pending_gt = false;
            return self.current().span;
        }
        if self.at(&TokenKind::Gt) {
            return self.advance().span;
        }
        if self.at(&TokenKind::ShiftRight) {
            let sp = self.advance().span;
            self.pending_gt = true;
            return sp;
        }
        let sp = self.current().span;
        self.error(sp, msg);
        sp
    }

    pub(crate) fn at_eof(&self) -> bool {
        !self.pending_gt && matches!(self.current().kind, TokenKind::Eof)
    }

    pub(crate) fn advance(&mut self) -> Token {
        if self.pending_gt {
            self.pending_gt = false;
            return Token {
                kind: TokenKind::Gt,
                span: self.current().span,
            };
        }
        let tok = self.current().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub(crate) fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.at(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    pub(crate) fn expect(&mut self, kind: &TokenKind, msg: &str) -> Span {
        if self.at(kind) {
            self.advance().span
        } else {
            let sp = self.current().span;
            self.error(sp, msg);
            sp
        }
    }

    pub(crate) fn error(&mut self, span: Span, msg: impl Into<String>) {
        // Avoid spamming cascading diagnostics at the exact same token offset.
        if let Some(last) = self.diagnostics.last()
            && last.span.start == span.start
        {
            return;
        }
        self.diagnostics.push(Diagnostic::error(span, msg));
    }

    pub(crate) fn check_declared_ident(&mut self, ident: &Ident, allow_wildcard: bool) {
        if ident.name.starts_with('_') && !(allow_wildcard && ident.name == "_") {
            self.error(
                ident.span,
                "cannot declare identifier beginning with underscore",
            );
        }
    }

    pub(crate) fn parse_ident(&mut self, expected_msg: &str) -> Ident {
        let tok = self.current().clone();
        if let Some(name) = ident_name(&tok.kind) {
            self.advance();
            return Ident {
                name,
                span: tok.span,
            };
        }
        self.error(tok.span, expected_msg);
        Ident {
            name: "<error>".to_owned(),
            span: tok.span,
        }
    }

    pub(crate) fn parse_ident_or_int(&mut self, expected_msg: &str) -> Ident {
        if let TokenKind::IntLit(s) = self.peek_kind(0).clone() {
            let sp = self.advance().span;
            return Ident { name: s, span: sp };
        }
        self.parse_ident(expected_msg)
    }

    pub(crate) fn try_parse_colon_label(&mut self) -> Option<Ident> {
        if (is_ident_like(self.peek_kind(0)) || matches!(self.peek_kind(0), TokenKind::IntLit(_)))
            && matches!(self.peek_kind(1), TokenKind::Colon)
        {
            let label = self.parse_ident_or_int("label expected");
            self.advance();
            Some(label)
        } else {
            None
        }
    }

    pub(crate) fn parse_qualified_ident(&mut self, expected_msg: &str) -> Vec<Ident> {
        let mut parts = vec![self.parse_ident(expected_msg)];
        while self.at(&TokenKind::Dot)
            && (is_ident_like(self.peek_kind(1))
                || matches!(self.peek_kind(1), TokenKind::IntLit(_)))
        {
            self.advance();
            parts.push(self.parse_ident_or_int(expected_msg));
        }
        parts
    }

    fn parse_attribute_name(&mut self) -> String {
        let tok = self.current().clone();
        if let Some(name) = ident_name(&tok.kind) {
            self.advance();
            return name;
        }
        let kw = match &tok.kind {
            TokenKind::KwPrint => Some("print"),
            TokenKind::KwAssert => Some("assert"),
            TokenKind::KwAssume => Some("assume"),
            TokenKind::KwExpect => Some("expect"),
            TokenKind::KwReveal => Some("reveal"),
            TokenKind::KwFunction => Some("function"),
            TokenKind::KwMethod => Some("method"),
            TokenKind::KwLemma => Some("lemma"),
            TokenKind::KwGhost => Some("ghost"),
            TokenKind::KwRequires => Some("requires"),
            TokenKind::KwEnsures => Some("ensures"),
            TokenKind::KwReads => Some("reads"),
            TokenKind::KwModifies => Some("modifies"),
            TokenKind::KwDecreases => Some("decreases"),
            _ => None,
        };
        if let Some(name) = kw {
            self.advance();
            return name.to_owned();
        }
        self.parse_ident("attribute name expected").name
    }

    pub(crate) fn parse_attributes(&mut self) -> Vec<Attribute> {
        let mut attrs = Vec::new();
        loop {
            if self.at(&TokenKind::LBraceColon) {
                let start = self.advance().span;
                let name = self.parse_attribute_name();
                let mut args = Vec::new();
                while !self.at(&TokenKind::RBrace) && !self.at_eof() {
                    args.push(self.parse_expr());
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RBrace, "'}' expected to close attribute");
                attrs.push(Attribute {
                    name,
                    is_at_attr: false,
                    args,
                    span: start.merge(end),
                });
            } else if self.at(&TokenKind::At) {
                let start = self.advance().span;
                let name = self.parse_ident("attribute name expected").name;
                let mut args = Vec::new();
                let end = if self.eat(&TokenKind::LParen) {
                    while !self.at(&TokenKind::RParen) && !self.at_eof() {
                        if is_ident_like(self.peek_kind(0))
                            && matches!(self.peek_kind(1), TokenKind::ColonEq)
                        {
                            let n_start = self.current().span;
                            let arg_name = self.parse_ident("attribute argument name expected");
                            self.advance(); // :=
                            let val = self.parse_expr();
                            let sp = n_start.merge(crate::parser::expr::expr_span(&val));
                            args.push(crate::model::ast::Expr::NamedArg {
                                name: arg_name,
                                value: Box::new(val),
                                span: sp,
                            });
                        } else {
                            args.push(self.parse_expr());
                        }
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "')' expected after @attribute args")
                } else {
                    start
                };
                attrs.push(Attribute {
                    name,
                    is_at_attr: true,
                    args,
                    span: start.merge(end),
                });
            } else {
                break;
            }
        }
        attrs
    }

    pub(crate) fn synchronize_decl(&mut self) {
        while !self.at_eof() {
            match self.peek_kind(0) {
                TokenKind::KwInclude
                | TokenKind::KwModule
                | TokenKind::KwAbstract
                | TokenKind::KwImport
                | TokenKind::KwExport
                | TokenKind::KwDatatype
                | TokenKind::KwCodatatype
                | TokenKind::KwClass
                | TokenKind::KwTrait
                | TokenKind::KwType
                | TokenKind::KwOpaque
                | TokenKind::KwNewtype
                | TokenKind::KwConst
                | TokenKind::KwFunction
                | TokenKind::KwPredicate
                | TokenKind::KwMethod
                | TokenKind::KwLemma
                | TokenKind::KwConstructor
                | TokenKind::KwTwostate
                | TokenKind::KwLeast
                | TokenKind::KwGreatest
                | TokenKind::KwIterator
                | TokenKind::RBrace => break,
                _ => {
                    self.advance();
                }
            }
        }
    }

    fn parse_program(&mut self) -> Program {
        let start = self.current().span;
        let mut includes = Vec::new();
        while self.at(&TokenKind::KwInclude) {
            let inc_start = self.advance().span;
            match &self.current().kind {
                TokenKind::StringLit(s, _) | TokenKind::VerbatimStringLit(s) => {
                    let p = s.clone();
                    let end = self.advance().span;
                    includes.push(Include {
                        path: p,
                        span: inc_start.merge(end),
                    });
                }
                _ => {
                    self.error(
                        self.current().span,
                        "string literal expected after 'include'",
                    );
                }
            }
        }

        let mut decls = Vec::new();
        while !self.at_eof() {
            let prev_pos = self.pos;
            if let Some(d) = self.parse_top_decl(false) {
                decls.push(d);
            } else if self.pos == prev_pos {
                let sp = self.current().span;
                self.error(sp, "unexpected token at top level");
                self.advance();
                self.synchronize_decl();
            }
        }
        let end = self.current().span;
        Program {
            includes,
            decls,
            span: start.merge(end),
        }
    }
}

pub(crate) fn is_reserved_type_ident(name: &str) -> bool {
    if let Some(rest) = name.strip_prefix("bv") {
        return rest == "0"
            || (!rest.is_empty()
                && !rest.starts_with('0')
                && rest.chars().all(|c| c.is_ascii_digit()));
    }
    if let Some(rest) = name.strip_prefix("array") {
        return !rest.is_empty()
            && !rest.starts_with('0')
            && rest != "1"
            && rest.chars().all(|c| c.is_ascii_digit());
    }
    false
}

pub(crate) fn is_ident_like(kind: &TokenKind) -> bool {
    ident_name(kind).is_some()
}

pub(crate) fn ident_name(kind: &TokenKind) -> Option<String> {
    match kind {
        TokenKind::Ident(s) => Some(s.clone()),
        TokenKind::KwTo => Some("to".to_owned()),
        TokenKind::KwBy => Some("by".to_owned()),
        TokenKind::KwOpened => Some("opened".to_owned()),
        TokenKind::KwProvides => Some("provides".to_owned()),
        TokenKind::KwReveals => Some("reveals".to_owned()),
        TokenKind::KwWitness => Some("witness".to_owned()),
        TokenKind::KwLabel => Some("label".to_owned()),
        TokenKind::KwOpaque => Some("opaque".to_owned()),
        TokenKind::KwStatic => Some("static".to_owned()),
        TokenKind::KwAbstract => Some("abstract".to_owned()),
        TokenKind::KwExtends => Some("extends".to_owned()),
        TokenKind::KwRefines => Some("refines".to_owned()),
        TokenKind::KwConstructor => Some("constructor".to_owned()),
        TokenKind::KwIterator => Some("iterator".to_owned()),
        TokenKind::KwLeast => Some("least".to_owned()),
        TokenKind::KwGreatest => Some("greatest".to_owned()),
        TokenKind::KwOrdinal => Some("ORDINAL".to_owned()),
        _ => None,
    }
}
