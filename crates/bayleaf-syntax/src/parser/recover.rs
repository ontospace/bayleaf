//! Error reporting and token sets that mirror Dafny's generated Coco/R parser.
//!
//! Coco/R distinguishes *syntax* errors, which are reported at the lookahead token and
//! suppressed until two tokens were consumed since the previous one, from *semantic* errors
//! and warnings, which a production reports itself and which are never suppressed.

use bayleaf_core::{Diagnostic, Span};

use crate::model::token::{TokenKind, operator_text};
use crate::parser::{Parser, is_ident_like, is_reserved_type_ident};

/// Tokens that must be consumed after a syntax error before the next one is reported.
const MIN_ERROR_DISTANCE: usize = 2;

impl Parser<'_> {
    /// Span of the lookahead token.
    pub(crate) fn la_span(&self) -> Span {
        if self.pending_gt {
            self.prev_span()
        } else {
            self.current().span
        }
    }

    /// Coco's `SynErr`: report at the lookahead token unless the previous error is too close.
    pub(crate) fn syn_err(&mut self, msg: impl Into<String>) {
        let is_far = self
            .last_syn_err
            .is_none_or(|p| self.pos.saturating_sub(p) >= MIN_ERROR_DISTANCE);
        if is_far {
            let sp = self.la_span();
            // Coco reports a syntax error at the lookahead position, even
            // when the entire token spans a longer identifier.
            let position = Span::new(sp.file, sp.start, sp.start);
            self.diagnostics.push(Diagnostic::error(position, msg));
        }
        self.last_syn_err = Some(self.pos);
    }

    /// No alternative of `production` starts with the lookahead token.
    pub(crate) fn invalid(&mut self, production: &str) {
        self.syn_err(format!("invalid {production}"));
    }

    /// Coco's `SemErr`: always reported.
    pub(crate) fn sem_err(&mut self, span: Span, msg: impl Into<String>) {
        self.diagnostics.push(Diagnostic::error(span, msg));
    }

    /// Gives an identifier to the last diagnostic, if its message is not enough to find it.
    pub(crate) fn identify_last(&mut self, id: &'static str) {
        if let Some(last) = self.diagnostics.last_mut() {
            last.id = Some(id);
        }
    }

    pub(crate) fn warn(&mut self, span: Span, msg: impl Into<String>) {
        self.diagnostics.push(Diagnostic::warning(span, msg));
    }

    /// A warning that `--allow-deprecation` silences.
    pub(crate) fn deprecated(&mut self, span: Span, msg: impl Into<String>) {
        if !self.opts.allow_deprecation {
            self.warn(span, msg);
        }
    }

    /// Coco's `SYNC`: skip tokens until one satisfies `may_follow`.
    pub(crate) fn sync(&mut self, production: &str, may_follow: impl Fn(&TokenKind) -> bool) {
        while !self.at_eof() && !may_follow(self.peek_kind(0)) {
            self.syn_err(format!("this symbol not expected in {production}"));
            self.advance();
        }
    }

    /// `OldSemi`: an optional, deprecated `;`.
    pub(crate) fn eat_old_semi(&mut self) {
        if self.at(&TokenKind::Semi) {
            let sp = self.advance().span;
            self.deprecated(sp, "deprecated style: a semi-colon is not needed here");
        }
    }
}

/// The name Dafny's grammar gives to a token, as used in "... expected" messages.
pub(crate) fn token_name(kind: &TokenKind) -> &'static str {
    match kind {
        TokenKind::LParen => "openparen",
        TokenKind::RParen => "closeparen",
        TokenKind::LBrace => "lbrace",
        TokenKind::LBraceColon => "lbracecolon",
        TokenKind::RBrace => "rbrace",
        TokenKind::LBracket => "lbracket",
        TokenKind::RBracket => "rbracket",
        TokenKind::Comma => "comma",
        TokenKind::Colon => "colon",
        TokenKind::ColonColon => "doublecolon",
        TokenKind::ColonEq => "gets",
        TokenKind::Semi => "semicolon",
        TokenKind::Dot => "dot",
        TokenKind::DotDot => "\"..\"",
        TokenKind::Pipe => "verticalbar",
        TokenKind::FatArrow => "darrow",
        TokenKind::Gt => "closeAngleBracket",
        TokenKind::Star => "star",
        TokenKind::Eq => "singleeq",
        TokenKind::KwBy => "by",
        TokenKind::KwCase => "case",
        TokenKind::KwElse => "else",
        TokenKind::KwIn => "in",
        TokenKind::KwLemma => "lemma",
        TokenKind::KwMethod => "method",
        TokenKind::KwNew => "new",
        TokenKind::KwPredicate => "predicate",
        TokenKind::KwThen => "then",
        TokenKind::KwVar => "var",
        _ => "ident",
    }
}

pub(crate) fn is_replaceable(kind: &TokenKind) -> bool {
    matches!(kind, TokenKind::Ident(s) if s == "replaceable")
}

fn starts_decl_modifier(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwAbstract | TokenKind::KwGhost | TokenKind::KwStatic | TokenKind::KwOpaque
    ) || is_replaceable(kind)
}

fn starts_function(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwFunction
            | TokenKind::KwPredicate
            | TokenKind::KwCopredicate
            | TokenKind::KwLeast
            | TokenKind::KwGreatest
            | TokenKind::KwInductive
            | TokenKind::KwTwostate
    )
}

pub(crate) fn starts_method(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwMethod
            | TokenKind::KwLemma
            | TokenKind::KwColemma
            | TokenKind::KwLeast
            | TokenKind::KwGreatest
            | TokenKind::KwInductive
            | TokenKind::KwTwostate
            | TokenKind::KwConstructor
    )
}

/// Can `kind` follow a statement?
pub(crate) fn may_follow_stmt(kind: &TokenKind) -> bool {
    starts_stmt(kind)
        || matches!(
            kind,
            TokenKind::KwCase | TokenKind::RBrace | TokenKind::KwNew
        )
}

/// Can `kind` follow a name in an expression? Dafny's grammar gives almost every token this
/// role, because an expression can be the last part of most declarations.
pub(crate) fn may_follow_name(kind: &TokenKind) -> bool {
    match kind {
        TokenKind::Ident(name) => !is_reserved_type_ident(name),
        _ => !matches!(
            kind,
            TokenKind::Invalid
                | TokenKind::PartialArrow
                | TokenKind::Arrow
                | TokenKind::TotalArrow
                | TokenKind::Eq
                | TokenKind::KwOrdinal
                | TokenKind::KwBool
                | TokenKind::KwChar
                | TokenKind::KwExtends
                | TokenKind::KwInclude
                | TokenKind::KwInt
                | TokenKind::KwNameonly
                | TokenKind::KwNat
                | TokenKind::KwObject
                | TokenKind::KwOpened
                | TokenKind::KwProvides
                | TokenKind::KwReal
                | TokenKind::KwRefines
                | TokenKind::KwReplaces
                | TokenKind::KwReturns
                | TokenKind::KwReveals
                | TokenKind::KwString
                | TokenKind::KwYields
        ),
    }
}

/// Can `kind` start a member of a class, trait, or other type body?
pub(crate) fn starts_member(kind: &TokenKind) -> bool {
    matches!(kind, TokenKind::At | TokenKind::KwVar | TokenKind::KwConst)
        || starts_decl_modifier(kind)
        || starts_function(kind)
        || starts_method(kind)
}

/// Can `kind` start a declaration of a module?
pub(crate) fn starts_top_decl(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwModule
            | TokenKind::KwImport
            | TokenKind::KwExport
            | TokenKind::KwClass
            | TokenKind::KwTrait
            | TokenKind::KwDatatype
            | TokenKind::KwCodatatype
            | TokenKind::KwNewtype
            | TokenKind::KwType
            | TokenKind::KwIterator
    ) || starts_member(kind)
}

/// Can `kind` start an identifier? Unlike [`is_ident_like`] this includes `reveal`, which
/// Dafny accepts wherever only a name is possible.
pub(crate) fn starts_ident(kind: &TokenKind) -> bool {
    is_ident_like(kind) || matches!(kind, TokenKind::KwReveal)
}

/// Can `kind` start a type?
pub(crate) fn starts_type(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::LParen
            | TokenKind::KwBool
            | TokenKind::KwChar
            | TokenKind::KwInt
            | TokenKind::KwNat
            | TokenKind::KwReal
            | TokenKind::KwString
            | TokenKind::KwObject
            | TokenKind::KwOrdinal
            | TokenKind::KwSeq
            | TokenKind::KwSet
            | TokenKind::KwIset
            | TokenKind::KwMultiset
            | TokenKind::KwMap
            | TokenKind::KwImap
    ) || matches!(kind, TokenKind::Ident(name) if is_reserved_type_ident(name))
        || starts_ident(kind)
}

/// Can `kind` start an atom that is neither an identifier nor a display?
fn starts_const_atom(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwTrue
            | TokenKind::KwFalse
            | TokenKind::KwNull
            | TokenKind::IntLit(_)
            | TokenKind::RealLit(_)
            | TokenKind::Dot
            | TokenKind::StringLit(..)
            | TokenKind::VerbatimStringLit(_)
            | TokenKind::CharLit(..)
            | TokenKind::KwThis
            | TokenKind::KwAllocated
            | TokenKind::KwFresh
            | TokenKind::KwUnchanged
            | TokenKind::KwOld
            | TokenKind::Pipe
            | TokenKind::KwAssigned
            | TokenKind::Backtick
            | TokenKind::LParen
    )
}

/// Can `kind` start an expression?
pub(crate) fn starts_expr(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwNew
            | TokenKind::AndAnd
            | TokenKind::OrOr
            | TokenKind::Minus
            | TokenKind::Bang
            | TokenKind::BangBang
            | TokenKind::Tilde
            | TokenKind::KwMap
            | TokenKind::KwImap
            | TokenKind::LBrace
            | TokenKind::KwIset
            | TokenKind::KwMultiset
            | TokenKind::KwIf
            | TokenKind::KwMatch
            | TokenKind::KwForall
            | TokenKind::KwExists
            | TokenKind::KwSet
            | TokenKind::KwAssert
            | TokenKind::KwAssume
            | TokenKind::KwExpect
            | TokenKind::KwCalc
            | TokenKind::KwGhost
            | TokenKind::KwVar
            | TokenKind::ColonMinus
            | TokenKind::KwSeq
            | TokenKind::LBracket
    ) || starts_const_atom(kind)
        || starts_ident(kind)
}

/// Can `kind` start a statement?
pub(crate) fn starts_stmt(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::LBrace
            | TokenKind::ColonMinus
            | TokenKind::KwGhost
            | TokenKind::KwVar
            | TokenKind::KwReturn
            | TokenKind::KwIf
            | TokenKind::KwWhile
            | TokenKind::KwFor
            | TokenKind::KwAssert
            | TokenKind::KwAssume
            | TokenKind::KwBreak
            | TokenKind::KwContinue
            | TokenKind::KwCalc
            | TokenKind::KwExpect
            | TokenKind::KwForall
            | TokenKind::KwLabel
            | TokenKind::KwMatch
            | TokenKind::KwModify
            | TokenKind::KwPrint
            | TokenKind::Ellipsis
            | TokenKind::KwYield
    ) || starts_const_atom(kind)
        || starts_ident(kind)
}

/// The text of a keyword.
pub(crate) fn keyword_text(kind: &TokenKind) -> Option<String> {
    let is_keyword = match kind {
        TokenKind::Ident(name) => {
            matches!(name.as_str(), "nonincreases" | "object?" | "replaceable")
        }
        _ => format!("{kind:?}").starts_with("Kw"),
    };
    is_keyword.then(|| token_text(kind))
}

/// The source text of a token, for messages that quote it.
pub(crate) fn token_text(kind: &TokenKind) -> String {
    match kind {
        TokenKind::Ident(s) | TokenKind::IntLit(s) | TokenKind::RealLit(s) => s.clone(),
        TokenKind::StringLit(s, _) => format!("\"{s}\""),
        TokenKind::VerbatimStringLit(s) => format!("@\"{s}\""),
        TokenKind::CharLit(s, _) => format!("'{s}'"),
        TokenKind::KwOrdinal => "ORDINAL".to_owned(),
        _ => operator_text(kind).map_or_else(
            // Every other keyword is the lowercase name of its variant.
            || {
                let name = format!("{kind:?}");
                name.strip_prefix("Kw").unwrap_or(&name).to_lowercase()
            },
            str::to_owned,
        ),
    }
}
