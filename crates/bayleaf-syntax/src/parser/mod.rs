pub mod decl;
pub mod expr;
pub mod recover;
pub mod spec;
pub mod stmt;
pub mod ty;

use bayleaf_core::{DafnyOptions, Diagnostic, Span};

use crate::model::ast::{Attribute, Ident, Include, Program};
use crate::model::token::{Token, TokenKind};
use crate::parser::recover::token_name;

const MAX_PARSER_DEPTH: usize = 256;

static EOF_TOKEN: Token = Token {
    kind: TokenKind::Eof,
    span: Span::dummy(),
    after_newline: false,
};

/// Parse a token stream into a [`Program`] and the parser's errors and warnings, in
/// report order.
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
    pub(crate) diagnostics: Vec<Diagnostic>,
    /// Position of the last syntax error, reported or not (Coco's `errDist`).
    pub(crate) last_syn_err: Option<usize>,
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
            diagnostics: Vec::new(),
            last_syn_err: None,
        }
    }

    pub(crate) fn enter_depth(&mut self) -> bool {
        if self.depth >= MAX_PARSER_DEPTH {
            self.syn_err("expression/statement nesting exceeds parser depth limit");
            // The rest of the file cannot be parsed in a useful way.
            self.pending_gt = false;
            self.pos = self.tokens.len().saturating_sub(1);
            return false;
        }
        self.depth += 1;
        true
    }

    pub(crate) fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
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
        // A pending `>` (second half of `>>`) occupies offset 0.
        if self.pending_gt && offset == 0 {
            return &TokenKind::Gt;
        }
        self.tokens
            .get(self.pos + offset - usize::from(self.pending_gt))
            .or_else(|| self.tokens.last())
            .map_or(&TokenKind::Eof, |t| &t.kind)
    }

    pub(crate) fn at(&self, kind: &TokenKind) -> bool {
        self.peek_kind(0) == kind
    }

    pub(crate) fn at_gt(&self) -> bool {
        self.pending_gt || self.at(&TokenKind::Gt) || self.at(&TokenKind::ShiftRight)
    }

    pub(crate) fn expect_gt(&mut self) -> Span {
        if self.pending_gt {
            self.pending_gt = false;
            return self.prev_span();
        }
        if self.at(&TokenKind::Gt) {
            return self.advance().span;
        }
        if self.at(&TokenKind::ShiftRight) {
            let sp = self.advance().span;
            self.pending_gt = true;
            return sp;
        }
        self.syn_err("closeAngleBracket expected");
        self.la_span()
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
                after_newline: false,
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

    pub(crate) fn expect(&mut self, kind: &TokenKind) -> Span {
        if self.at(kind) {
            self.advance().span
        } else {
            self.syn_err(format!("{} expected", token_name(kind)));
            self.la_span()
        }
    }

    pub(crate) fn check_declared_ident(&mut self, ident: &Ident, allow_wildcard: bool) {
        if ident.name.starts_with('_') && !(allow_wildcard && ident.name == "_") {
            self.sem_err(
                ident.span,
                "cannot declare identifier beginning with underscore",
            );
        }
    }

    fn try_parse_ident(&mut self) -> Option<Ident> {
        let tok = self.current().clone();
        let name = match &tok.kind {
            TokenKind::KwReveal => "reveal".to_owned(),
            kind => ident_name(kind)?,
        };
        self.advance();
        if tok.kind == TokenKind::KwOpaque {
            self.deprecated(
                tok.span,
                "opaque is deprecated as an identifier. It will soon become a reserved word. Use a different name.",
            );
        }
        Some(Ident {
            name,
            span: tok.span,
        })
    }

    fn missing_ident(&mut self, production: &str) -> Ident {
        self.invalid(production);
        Ident {
            name: "<error>".to_owned(),
            span: self.la_span(),
        }
    }

    pub(crate) fn parse_ident(&mut self) -> Ident {
        self.try_parse_ident()
            .unwrap_or_else(|| self.missing_ident("Ident"))
    }

    /// Dafny's `NoUSIdent`: an identifier that may not start with an underscore.
    pub(crate) fn parse_declared_ident(&mut self) -> Ident {
        let ident = self.parse_ident();
        self.check_declared_ident(&ident, false);
        ident
    }

    fn try_parse_digits(&mut self) -> Option<Ident> {
        let TokenKind::IntLit(name) = self.peek_kind(0).clone() else {
            return None;
        };
        let span = self.advance().span;
        Some(Ident { name, span })
    }

    pub(crate) fn parse_ident_or_int(&mut self) -> Ident {
        self.try_parse_digits()
            .or_else(|| self.try_parse_ident())
            .unwrap_or_else(|| self.missing_ident("IdentOrDigits"))
    }

    /// Dafny's `NoUSIdentOrDigits`.
    pub(crate) fn parse_declared_ident_or_int(&mut self) -> Ident {
        if let Some(digits) = self.try_parse_digits() {
            return digits;
        }
        if let Some(ident) = self.try_parse_ident() {
            self.check_declared_ident(&ident, false);
            return ident;
        }
        self.missing_ident("NoUSIdentOrDigits")
    }

    pub(crate) fn try_parse_colon_label(&mut self) -> Option<Ident> {
        if is_ident_or_int(self.peek_kind(0)) && matches!(self.peek_kind(1), TokenKind::Colon) {
            let label = self.parse_declared_ident_or_int();
            self.advance();
            Some(label)
        } else {
            None
        }
    }

    fn parse_attribute_name(&mut self) -> String {
        let tok = self.current().clone();
        if let Some(name) = ident_name(&tok.kind) {
            self.advance();
            return name;
        }
        let kw = match &tok.kind {
            TokenKind::KwPrint => Some("print"),
            TokenKind::KwAbstract => Some("abstract"),
            TokenKind::KwBy => Some("by"),
            TokenKind::KwConstructor => Some("constructor"),
            TokenKind::KwExtends => Some("extends"),
            TokenKind::KwIterator => Some("iterator"),
            TokenKind::KwLabel => Some("label"),
            TokenKind::KwOpened => Some("opened"),
            TokenKind::KwOrdinal => Some("ORDINAL"),
            TokenKind::KwProvides => Some("provides"),
            TokenKind::KwRefines => Some("refines"),
            TokenKind::KwReveals => Some("reveals"),
            TokenKind::KwStatic => Some("static"),
            TokenKind::KwWitness => Some("witness"),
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
        self.parse_declared_ident().name
    }

    /// `{ "{:" name args "}" }`
    pub(crate) fn parse_attributes(&mut self) -> Vec<Attribute> {
        let mut attrs = Vec::new();
        while self.at(&TokenKind::LBraceColon) {
            let start = self.advance().span;
            let name = self.parse_attribute_name();
            let args = self.parse_optional_exprs();
            let end = self.expect(&TokenKind::RBrace);
            attrs.push(Attribute {
                name,
                is_at_attr: false,
                args,
                span: start.merge(end),
            });
        }
        attrs
    }

    /// `{ "@" Name [ "(" args ")" ] }`; only declarations take these.
    pub(crate) fn parse_at_attributes(&mut self) -> Vec<Attribute> {
        let mut attrs = Vec::new();
        while self.at(&TokenKind::At) {
            let start = self.advance().span;
            let name = self.parse_ident().name;
            let mut args = Vec::new();
            let end = if self.eat(&TokenKind::LParen) {
                args = self.parse_optional_args();
                self.expect(&TokenKind::RParen)
            } else {
                start
            };
            attrs.push(Attribute {
                name,
                is_at_attr: true,
                args,
                span: start.merge(end),
            });
        }
        attrs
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
                _ => self.syn_err("stringToken expected"),
            }
        }

        let mut decls = Vec::new();
        self.parse_module_decls(&mut decls, true);
        self.sync("Dafny", |_| false);
        let end = self.current().span;
        Program {
            includes,
            decls,
            span: start.merge(end),
        }
    }
}

/// Is `name` a bitvector type, an array type or `object?`? Dafny gives these names their own
/// tokens.
pub(crate) fn is_reserved_type_ident(name: &str) -> bool {
    let is_number = |s: &str| !s.starts_with('0') && s.bytes().all(|c| c.is_ascii_digit());
    if let Some(width) = name.strip_prefix("bv") {
        return width == "0" || (!width.is_empty() && is_number(width));
    }
    if let Some(dims) = name.strip_prefix("array") {
        let dims = dims.strip_suffix('?').unwrap_or(dims);
        return dims != "1" && is_number(dims);
    }
    name == "object?"
}

/// Can `kind` name a variable? (`reveal` can be a name too, but it usually starts a statement;
/// see [`recover::starts_ident`].)
pub(crate) fn is_ident_like(kind: &TokenKind) -> bool {
    match kind {
        TokenKind::Ident(name) => name != "nonincreases" && !is_reserved_type_ident(name),
        TokenKind::KwTo | TokenKind::KwOpaque | TokenKind::KwLeast | TokenKind::KwGreatest => true,
        _ => false,
    }
}

pub(crate) fn is_ident_or_int(kind: &TokenKind) -> bool {
    is_ident_like(kind) || matches!(kind, TokenKind::IntLit(_))
}

fn ident_name(kind: &TokenKind) -> Option<String> {
    let name = match kind {
        TokenKind::Ident(name) if is_ident_like(kind) => name,
        TokenKind::KwTo => "to",
        TokenKind::KwOpaque => "opaque",
        TokenKind::KwLeast => "least",
        TokenKind::KwGreatest => "greatest",
        _ => return None,
    };
    Some(name.to_owned())
}
