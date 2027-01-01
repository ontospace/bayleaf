pub mod decl;
pub mod expr;
pub mod options;
pub mod precedence;
pub mod recover;
pub mod spec;
pub mod stmt;
pub mod ty;

use bayleaf_core::{
    DafnyOptions, Diagnostic, FileId, FunctionSyntax, GeneralTraits, QuantifierSyntax,
    ReportedTokens, Severity, SourceMap, Span,
};

pub use expr::{expr_span, frame_span};
pub use precedence::lint_precedence;
pub use ty::type_to_string;

use std::sync::atomic::{AtomicUsize, Ordering};

use crate::model::ast::{Attribute, Expr, Ident, Include, Program};
use crate::model::token::{Token, TokenKind};
use crate::parser::recover::{keyword_text, token_name, token_text};

/// The limit for nested expressions, statements and types, which protects a stack of 2 MiB.
static MAX_PARSER_DEPTH: AtomicUsize = AtomicUsize::new(256);

/// The stack that [`allow_deep_nesting`] needs.
pub const DEEP_NESTING_STACK_BYTES: usize = 1 << 30;

/// Accept the nesting that Dafny accepts. All threads that parse or resolve a program must then
/// have a stack of [`DEEP_NESTING_STACK_BYTES`].
pub fn allow_deep_nesting() {
    MAX_PARSER_DEPTH.store(4096, Ordering::Relaxed);
}

/// The number of nested expressions, statements and types that the parser accepts.
pub(crate) fn max_parser_depth() -> usize {
    MAX_PARSER_DEPTH.load(Ordering::Relaxed)
}

/// Limit for operators and prefixes that the parser handles in a loop, such as `==>`, `!` and
/// `var x := e;`. They need no stack here, but the passes after the parser recurse on them.
const MAX_CHAIN_LENGTH: usize = 2048;

static EOF_TOKEN: Token = Token {
    kind: TokenKind::Eof,
    span: Span::dummy(),
    after_newline: false,
};

/// The 6 option fields that [`Parser`] actually reads (`Copy`, avoiding `DafnyOptions` clones).
#[derive(Debug, Clone, Copy)]
#[allow(clippy::struct_excessive_bools)]
pub(crate) struct ParserOptions {
    pub(crate) allow_deprecation: bool,
    pub(crate) function_syntax: FunctionSyntax,
    pub(crate) general_traits: GeneralTraits,
    pub(crate) quantifier_syntax: QuantifierSyntax,
    pub(crate) referrers: bool,
    pub(crate) unicode_char: bool,
}

impl ParserOptions {
    fn from_dafny(opts: &DafnyOptions) -> Self {
        Self {
            allow_deprecation: opts.allow_deprecation,
            function_syntax: opts.function_syntax,
            general_traits: opts.general_traits,
            quantifier_syntax: opts.quantifier_syntax,
            referrers: opts.referrers,
            unicode_char: opts.unicode_char,
        }
    }
}

/// Parse a token stream into a [`Program`] and the parser's errors and warnings, in
/// report order.
#[must_use]
pub fn parse(tokens: &[Token], opts: &DafnyOptions) -> (Program, Vec<Diagnostic>) {
    let mut parser = Parser::new(tokens, ParserOptions::from_dafny(opts));
    let program = parser.parse_program();
    (program, parser.diagnostics)
}

/// Like [`parse`], and tells `sources` where the messages about the expressions of `file` are.
#[must_use]
pub fn parse_file(
    sources: &mut SourceMap,
    file: FileId,
    tokens: &[Token],
    opts: &DafnyOptions,
) -> (Program, Vec<Diagnostic>) {
    let mut parser = Parser::new(tokens, ParserOptions::from_dafny(opts));
    parser.source = sources.get(file).map(|file| file.text.as_str());
    let mut program = parser.parse_program();
    let diagnostics = parser.diagnostics;
    let mut reported_tokens = std::mem::take(&mut program.reported_tokens);
    // The parser gives the exact position of its own errors.
    let is_error = |d: &&Diagnostic| d.severity == Severity::Error;
    for error in diagnostics.iter().filter(is_error) {
        reported_tokens.record_start(error.span);
    }
    sources.set_reported_tokens(file, reported_tokens);
    (program, diagnostics)
}

#[allow(clippy::struct_excessive_bools)]
pub(crate) struct Parser<'a> {
    pub(crate) tokens: &'a [Token],
    source: Option<&'a str>,
    pub(crate) pos: usize,
    pub(crate) depth: usize,
    /// The number of enclosing operators and prefixes that a loop parsed.
    pub(crate) chain: usize,
    pub(crate) opts: ParserOptions,
    pub(crate) allow_pipe_binop: bool,
    pub(crate) pending_gt: bool,
    pub(crate) allow_stmt_expr_semi: bool,
    pub(crate) allow_unparen_lambda: bool,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) assign_ops: std::collections::HashMap<bayleaf_core::Span, bayleaf_core::Span>,
    /// Position of the last syntax error, reported or not (Coco's `errDist`).
    pub(crate) last_syn_err: Option<usize>,
    pub(crate) reported_tokens: ReportedTokens,
    unused_attrs: Vec<Attribute>,
}

impl<'a> Parser<'a> {
    pub(crate) fn new(tokens: &'a [Token], opts: ParserOptions) -> Self {
        Self {
            tokens,
            source: None,
            pos: 0,
            depth: 0,
            chain: 0,
            opts,
            allow_pipe_binop: true,
            pending_gt: false,
            allow_stmt_expr_semi: false,
            allow_unparen_lambda: true,
            diagnostics: Vec::new(),
            assign_ops: std::collections::HashMap::new(),
            last_syn_err: None,
            reported_tokens: ReportedTokens::default(),
            unused_attrs: Vec::new(),
        }
    }

    pub(crate) fn enter_depth(&mut self) -> bool {
        if self.depth >= max_parser_depth() {
            self.stop_at_depth_limit();
            return false;
        }
        self.depth += 1;
        true
    }

    /// Count one more link of a chain. The caller restores [`Self::chain`] after the chain.
    pub(crate) fn enter_chain(&mut self) -> bool {
        if self.chain >= MAX_CHAIN_LENGTH {
            self.stop_at_depth_limit();
            return false;
        }
        self.chain += 1;
        true
    }

    /// Report the limit and skip the rest of the file, which cannot be parsed in a useful way.
    fn stop_at_depth_limit(&mut self) {
        self.syn_err("expression/statement nesting exceeds parser depth limit");
        self.pending_gt = false;
        self.pos = self.tokens.len().saturating_sub(1);
        self.last_syn_err = Some(self.pos);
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

    pub(crate) fn bump(&mut self) -> Span {
        if self.pending_gt {
            self.pending_gt = false;
            return self.current().span;
        }
        let span = self.current().span;
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        span
    }

    pub(crate) fn expect_gt(&mut self) -> Span {
        if self.pending_gt {
            self.pending_gt = false;
            return self.prev_span();
        }
        if self.at(&TokenKind::Gt) {
            return self.bump();
        }
        if self.at(&TokenKind::ShiftRight) {
            let sp = self.bump();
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
            self.bump();
            true
        } else {
            false
        }
    }

    pub(crate) fn expect(&mut self, kind: &TokenKind) -> Span {
        if self.at(kind) {
            self.bump()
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
            if allow_wildcard {
                self.identify_last("p_no_leading_underscore");
            }
        }
    }

    /// The name of a parameter. Dafny's grammar gives its errors another identifier than those of
    /// other declarations.
    pub(crate) fn parse_formal_name(&mut self) -> Ident {
        let count = self.diagnostics.len();
        let ident = self.parse_declared_ident();
        if self.diagnostics.len() > count && ident.name.starts_with('_') {
            self.identify_last("p_no_leading_underscore");
        }
        ident
    }

    fn try_parse_ident(&mut self) -> Option<Ident> {
        let (name, span, is_opaque) = {
            let tok = self.current();
            let name = match &tok.kind {
                TokenKind::KwReveal => "reveal".to_owned(),
                kind => ident_name(kind)?,
            };
            (name, tok.span, tok.kind == TokenKind::KwOpaque)
        };
        self.bump();
        if is_opaque {
            self.deprecated(
                span,
                "opaque is deprecated as an identifier. It will soon become a reserved word. Use a different name.",
            );
        }
        Some(Ident { name, span })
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
        let name = match self.peek_kind(0) {
            TokenKind::IntLit(name) if is_digits(self.peek_kind(0)) => name.clone(),
            _ => return None,
        };
        let span = self.bump();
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

    /// Dafny's `AttributeName`: a declared identifier or any keyword.
    fn parse_attribute_name(&mut self) -> String {
        if let Some(keyword) = keyword_text(self.peek_kind(0)) {
            self.advance();
            return keyword;
        }
        self.parse_declared_ident().name
    }

    /// `{ "{:" name args "}" }`
    pub(crate) fn parse_attributes(&mut self) -> Vec<Attribute> {
        let mut attrs = Vec::new();
        while self.at(&TokenKind::LBraceColon) {
            let start = self.advance().span;
            let name_span = self.la_span();
            let name = self.parse_attribute_name();
            let args = self.parse_optional_exprs();
            let end = self.expect(&TokenKind::RBrace);
            let span = start.merge(end);
            self.reported_tokens.record(span, name_span);
            // Dafny prints the spelling between the quotes, not the decoded string.
            // Keep the normal argument intact for all other uses of the AST.
            let error_message = match (name.as_str(), args.first()) {
                ("error", Some(Expr::StringLit(text, _, loc))) => {
                    let spelling = self
                        .source
                        .and_then(|source| source.get(loc.start as usize..loc.end as usize))
                        .and_then(|s| s.strip_prefix("@\"").or_else(|| s.strip_prefix('"')))
                        .and_then(|s| s.strip_suffix('"'));
                    Some(spelling.unwrap_or(text).to_owned())
                }
                _ => None,
            };
            attrs.push(Attribute {
                name,
                error_message,
                is_at_attr: false,
                args,
                span,
            });
        }
        attrs
    }

    /// Attributes in a place where Dafny accepts them, but where they have no effect.
    pub(crate) fn parse_unused_attributes(&mut self) {
        let attrs = self.parse_attributes();
        self.unused_attrs.extend(attrs);
    }

    /// `{ "@" Expression }`, where the expression must be a name or a call of a name; only
    /// declarations take these.
    pub(crate) fn parse_at_attributes(&mut self) -> Vec<Attribute> {
        let mut attrs = Vec::new();
        while self.at(&TokenKind::At) {
            let start = self.advance().span;
            let first_pos = self.pos;
            let first = self.la_span();
            let is_parenthesized = self.at(&TokenKind::LParen);
            let last_syn_err = self.last_syn_err;
            let expr = self.parse_at_attribute_expr();
            let span = start.merge(self.prev_span());
            match split_attribute_call(expr) {
                Some((name, args)) if !is_parenthesized => {
                    self.reported_tokens.record(span, first);
                    attrs.push(Attribute {
                        name,
                        is_at_attr: true,
                        error_message: None,
                        args,
                        span,
                    });
                }
                _ if self.last_syn_err == last_syn_err => {
                    let text = self.text_from(first_pos);
                    self.sem_err(span, format!("Attribute not recognized: @{text}"));
                }
                _ => {}
            }
        }
        attrs
    }

    /// The text of the tokens from `first_pos` to the current one, with one space for each gap.
    fn text_from(&self, first_pos: usize) -> String {
        let tokens = self.tokens.get(first_pos..self.pos).unwrap_or_default();
        let mut text = String::new();
        let mut prev_end = None;
        for token in tokens {
            if prev_end.is_some_and(|end| end != token.span.start) {
                text.push(' ');
            }
            text.push_str(&token_text(&token.kind));
            prev_end = Some(token.span.end);
        }
        text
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
        let wildcards = (self.tokens.iter())
            .filter(|token| matches!(&token.kind, TokenKind::Ident(name) if name == "_"))
            .map(|token| token.span.start)
            .collect();
        Program {
            includes,
            decls,
            assign_ops: std::mem::take(&mut self.assign_ops),
            wildcards,
            null_operators: self.null_operators(),
            precedence_warnings: Vec::new(),
            unused_attrs: std::mem::take(&mut self.unused_attrs),
            reported_tokens: std::mem::take(&mut self.reported_tokens),
            span: start.merge(end),
        }
    }
}

impl Parser<'_> {
    fn null_operators(&self) -> Vec<Span> {
        let mut operators = Vec::new();
        for (at, token) in self.tokens.iter().enumerate() {
            if token.kind != TokenKind::KwNull {
                continue;
            }
            if let Some(operator) = at.checked_sub(1).and_then(|at| self.tokens.get(at))
                && matches!(operator.kind, TokenKind::EqEq | TokenKind::Neq)
            {
                operators.push(operator.span);
            }
            if let Some(operator) = self.tokens.get(at + 1)
                && matches!(
                    operator.kind,
                    TokenKind::EqEq | TokenKind::Neq | TokenKind::KwIn | TokenKind::BangIn
                )
            {
                operators.push(operator.span);
            }
        }
        operators
    }
}

/// The name and the arguments of an `@`-attribute.
fn split_attribute_call(expr: Expr) -> Option<(String, Vec<Expr>)> {
    match expr {
        Expr::Ident(ident) | Expr::TypeAppliedIdent { ident, .. } => Some((ident.name, Vec::new())),
        Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } => match *callee {
            Expr::Ident(ident) | Expr::TypeAppliedIdent { ident, .. } => Some((ident.name, args)),
            _ => None,
        },
        _ => None,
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
        TokenKind::Ident(name) => {
            name != "nonincreases" && name != "replaceable" && !is_reserved_type_ident(name)
        }
        TokenKind::KwTo | TokenKind::KwOpaque | TokenKind::KwLeast | TokenKind::KwGreatest => true,
        _ => false,
    }
}

pub(crate) fn is_ident_or_int(kind: &TokenKind) -> bool {
    is_ident_like(kind) || is_digits(kind)
}

/// Is `kind` a decimal number? Only these can be names; a hexadecimal number cannot.
pub(crate) fn is_digits(kind: &TokenKind) -> bool {
    matches!(kind, TokenKind::IntLit(digits) if !digits.starts_with("0x"))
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
