use bayleaf_core::Span;

use crate::model::ast::{ArrowKind, Ident, TypeCharacteristic, TypeExpr, TypeParam, TypeVariance};
use crate::model::token::TokenKind;
use crate::parser::recover::{starts_ident, starts_type, token_text};
use crate::parser::{Parser, is_ident_like, is_reserved_type_ident};

/// Position in a lookahead scan. A `>>` token counts as two `>`.
#[derive(Clone, Copy)]
struct Cursor {
    pos: usize,
    in_shift: bool,
}

/// Where a type occurs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeMode {
    Plain,
    /// After `as` or `is`, where `<` may also be a comparison.
    Cast,
    /// After `new`, where a name after type arguments is a constructor.
    New,
}

impl Parser<'_> {
    pub(crate) fn at_type(&self) -> bool {
        starts_type(self.peek_kind(0))
    }

    /// `[ "<" TypeParameter { "," TypeParameter } ">" ]`
    pub(crate) fn parse_type_params(&mut self, allow_variance: bool) -> Vec<TypeParam> {
        if !self.eat(&TokenKind::Lt) {
            return Vec::new();
        }
        let mut params = vec![self.parse_type_param(allow_variance)];
        while self.eat(&TokenKind::Comma) {
            params.push(self.parse_type_param(allow_variance));
        }
        self.expect_gt();
        params
    }

    fn parse_type_param(&mut self, allow_variance: bool) -> TypeParam {
        let start = self.la_span();
        let explicit = match self.peek_kind(0) {
            TokenKind::Plus => Some(TypeVariance::Covariant),
            TokenKind::Minus => Some(TypeVariance::Contravariant),
            TokenKind::Star => Some(TypeVariance::Nonvariant),
            TokenKind::Bang => Some(TypeVariance::Invariant),
            _ => None,
        };
        if explicit.is_some() {
            self.advance();
            if !allow_variance {
                self.sem_err(
                    start,
                    "type-parameter variance is not allowed to be specified in this context",
                );
            }
        }
        let name = self.parse_declared_ident();
        let characteristics = self.parse_type_characteristics();
        let mut bounds = Vec::new();
        while self.eat(&TokenKind::KwExtends) {
            bounds.push(self.parse_type());
        }
        TypeParam {
            variance: explicit.unwrap_or(TypeVariance::Invariant),
            name,
            characteristics,
            bounds,
            span: start.merge(self.prev_span()),
        }
    }

    /// `{ "(" characteristic { "," characteristic } ")" }`
    pub(crate) fn parse_type_characteristics(&mut self) -> Vec<TypeCharacteristic> {
        let mut chars = Vec::new();
        while self.eat(&TokenKind::LParen) {
            self.parse_type_characteristic(&mut chars);
            while self.eat(&TokenKind::Comma) {
                self.parse_type_characteristic(&mut chars);
            }
            self.expect(&TokenKind::RParen);
        }
        chars
    }

    fn parse_type_characteristic(&mut self, chars: &mut Vec<TypeCharacteristic>) {
        const ONE_OF: &str = "should be one of == or 0 or 00 or !new";
        if self.at_eof() {
            self.invalid("TPCharOption");
            return;
        }
        let tok = self.advance();
        match &tok.kind {
            TokenKind::EqEq => chars.push(TypeCharacteristic::Equality),
            TokenKind::Bang => {
                self.expect(&TokenKind::KwNew);
                chars.push(TypeCharacteristic::NoReference);
            }
            TokenKind::IntLit(s) if s == "0" => chars.push(TypeCharacteristic::AutoInit),
            TokenKind::IntLit(s) if s == "00" => chars.push(TypeCharacteristic::NonEmpty),
            TokenKind::IntLit(s) if !s.starts_with("0x") => self.sem_err(
                tok.span,
                format!("unexpected type characteristic: '{s}' {ONE_OF}"),
            ),
            TokenKind::RParen | TokenKind::Comma => self.sem_err(
                tok.span,
                format!("extra comma or missing type characteristic: {ONE_OF}"),
            ),
            kind => self.sem_err(
                tok.span,
                format!(
                    "illegal type characteristic: '{}' {ONE_OF}",
                    token_text(kind)
                ),
            ),
        }
    }

    pub(crate) fn parse_type(&mut self) -> TypeExpr {
        self.parse_type_in(TypeMode::Plain)
    }

    pub(crate) fn parse_new_type(&mut self) -> TypeExpr {
        self.parse_type_in(TypeMode::New)
    }

    pub(crate) fn parse_cast_type(&mut self) -> TypeExpr {
        self.parse_type_in(TypeMode::Cast)
    }

    fn parse_type_in(&mut self, mode: TypeMode) -> TypeExpr {
        if !self.enter_depth() {
            return TypeExpr::Infer(self.la_span());
        }
        let start = self.la_span();
        // Only the outer parentheses separate the parameters of an arrow type: the parameter
        // of `((A, B)) -> C` is one tuple.
        let (first, paren_params) = if self.at(&TokenKind::LParen) {
            self.parse_paren_type()
        } else {
            (self.parse_atom_type(mode), None)
        };
        let ty = if let Some(kind) = self.try_parse_arrow_kind() {
            let ret = self.parse_type();
            let params = match paren_params {
                Some((params, ghosts)) => {
                    for ghost in ghosts.into_iter().flatten() {
                        self.sem_err(ghost, "arrow-type arguments may not be declared as 'ghost'");
                    }
                    params
                }
                None => vec![first],
            };
            TypeExpr::Arrow {
                kind,
                params,
                ret: Box::new(ret),
                span: start.merge(self.prev_span()),
            }
        } else {
            first
        };
        self.leave_depth();
        ty
    }

    fn try_parse_arrow_kind(&mut self) -> Option<ArrowKind> {
        let kind = match self.peek_kind(0) {
            TokenKind::Arrow => ArrowKind::Pure,
            TokenKind::PartialArrow => ArrowKind::Partial,
            TokenKind::TotalArrow => ArrowKind::Total,
            _ => return None,
        };
        self.advance();
        Some(kind)
    }

    /// `"(" [ [ "ghost" ] Type { "," [ "ghost" ] Type } ] ")"`: the type it denotes by itself,
    /// and its elements with the position of each `ghost`.
    #[allow(clippy::type_complexity)]
    fn parse_paren_type(&mut self) -> (TypeExpr, Option<(Vec<TypeExpr>, Vec<Option<Span>>)>) {
        let start = self.advance().span;
        let mut elems = Vec::new();
        let mut ghosts = Vec::new();
        if self.at(&TokenKind::KwGhost) || self.at_type() {
            loop {
                ghosts.push(self.at(&TokenKind::KwGhost).then(|| self.advance().span));
                elems.push(self.parse_type());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        let end = self.expect(&TokenKind::RParen);
        let ty = match (elems.as_slice(), ghosts.as_slice()) {
            ([only], [None]) => only.clone(),
            _ => TypeExpr::Tuple {
                elems: elems.clone(),
                ghost_elems: ghosts.iter().map(Option::is_some).collect(),
                span: start.merge(end),
            },
        };
        (ty, Some((elems, ghosts)))
    }

    fn parse_atom_type(&mut self, mode: TypeMode) -> TypeExpr {
        let start = self.la_span();
        let prim = match self.peek_kind(0) {
            TokenKind::KwBool => Some("bool"),
            TokenKind::KwInt => Some("int"),
            TokenKind::KwNat => Some("nat"),
            TokenKind::KwReal => Some("real"),
            TokenKind::KwChar => Some("char"),
            TokenKind::KwString => Some("string"),
            TokenKind::KwOrdinal => Some("ORDINAL"),
            TokenKind::KwObject => Some("object"),
            _ => None,
        };
        if let Some(name) = prim {
            self.advance();
            return TypeExpr::Primitive(name.to_owned(), start);
        }

        let builtin = match self.peek_kind(0) {
            TokenKind::KwSeq => Some("seq".to_owned()),
            TokenKind::KwSet => Some("set".to_owned()),
            TokenKind::KwIset => Some("iset".to_owned()),
            TokenKind::KwMultiset => Some("multiset".to_owned()),
            TokenKind::KwMap => Some("map".to_owned()),
            TokenKind::KwImap => Some("imap".to_owned()),
            TokenKind::Ident(name) if is_reserved_type_ident(name) => Some(name.clone()),
            _ => None,
        };
        if let Some(name) = builtin {
            self.advance();
            self.check_type_size(&name, start);
            let args_start = self.la_span();
            let args = self.parse_named_type_args(mode);
            self.check_type_arg_count(&name, args.len(), args_start);
            return TypeExpr::Named {
                path: vec![Ident { name, span: start }],
                args,
                span: start.merge(self.prev_span()),
            };
        }

        if starts_ident(self.peek_kind(0)) {
            let mut path = vec![self.parse_ident()];
            let mut args = self.parse_named_type_args(mode);
            while (mode != TypeMode::New || args.is_empty()) && self.eat(&TokenKind::Dot) {
                path.push(self.parse_ident_or_int());
                let segment_args = self.parse_named_type_args(mode);
                if !segment_args.is_empty() {
                    args = segment_args;
                }
            }
            return TypeExpr::Named {
                path,
                args,
                span: start.merge(self.prev_span()),
            };
        }

        self.invalid("TypeAndToken");
        TypeExpr::Infer(start)
    }

    /// Report a bitvector width or a number of array dimensions that does not fit in an `i32`.
    fn check_type_size(&mut self, name: &str, span: Span) {
        let (digits, what) = if let Some(width) = name.strip_prefix("bv") {
            (width, "bitvectors that wide")
        } else if let Some(dims) = name.strip_prefix("array") {
            (
                dims.strip_suffix('?').unwrap_or(dims),
                "arrays of that many dimensions",
            )
        } else {
            return;
        };
        if !digits.is_empty() && digits.parse::<i32>().is_err() {
            self.sem_err(span, format!("sorry, {what} ({digits}) are not supported"));
        }
    }

    /// Report a wrong number of type arguments for a collection type. `count` is 0 if there are
    /// none, which is permitted.
    fn check_type_arg_count(&mut self, name: &str, count: usize, args_start: Span) {
        let (expected, message) = match name {
            "map" | "imap" => (2, "expects two type arguments"),
            "set" | "iset" | "multiset" | "seq" => (1, "expects only one type argument"),
            _ => return,
        };
        if count != 0 && count != expected {
            let span = args_start.merge(self.prev_span());
            self.sem_err(span, format!("{name} type {message}"));
        }
    }

    fn parse_named_type_args(&mut self, mode: TypeMode) -> Vec<TypeExpr> {
        let is_instantiation = if mode == TypeMode::Cast {
            self.looks_like_type_args()
        } else {
            self.scan_type_args().is_some()
        };
        if is_instantiation || (mode != TypeMode::Cast && self.at_empty_type_args()) {
            self.parse_type_args()
        } else {
            Vec::new()
        }
    }

    fn at_empty_type_args(&self) -> bool {
        self.at(&TokenKind::Lt) && matches!(self.peek_kind(1), TokenKind::Gt)
    }

    /// `"<" Type { "," Type } ">"`
    pub(crate) fn parse_type_args(&mut self) -> Vec<TypeExpr> {
        self.expect(&TokenKind::Lt);
        if self.at_gt() {
            let sp = self.expect_gt();
            self.sem_err(sp, "empty type parameter lists are not permitted");
            return Vec::new();
        }
        let mut args = vec![self.parse_type()];
        while self.eat(&TokenKind::Comma) {
            args.push(self.parse_type());
        }
        self.expect_gt();
        args
    }

    /// In an expression, is the `<` that follows a name the start of type arguments? Like
    /// Dafny, decide from the token after the matching `>`.
    pub(crate) fn looks_like_type_args(&self) -> bool {
        self.scan_type_args().is_some_and(|end| {
            matches!(
                self.scan_kind(end),
                TokenKind::Equiv
                    | TokenKind::Implies
                    | TokenKind::Explies
                    | TokenKind::AndAnd
                    | TokenKind::OrOr
                    | TokenKind::Dot
                    | TokenKind::LParen
                    | TokenKind::LBracket
                    | TokenKind::LBrace
                    | TokenKind::At
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
                    | TokenKind::Comma
                    | TokenKind::Semi
                    | TokenKind::KwThen
                    | TokenKind::KwElse
                    | TokenKind::KwCase
                    | TokenKind::EqEq
                    | TokenKind::Neq
                    | TokenKind::KwAs
                    | TokenKind::KwIs
                    | TokenKind::FatArrow
                    | TokenKind::KwBy
                    | TokenKind::KwIn
                    | TokenKind::Lt
                    | TokenKind::Gt
                    | TokenKind::Eof
                    | TokenKind::KwDecreases
                    | TokenKind::KwModifies
                    | TokenKind::KwReads
                    | TokenKind::KwRequires
                    | TokenKind::KwEnsures
                    | TokenKind::KwInvariant
                    | TokenKind::KwWitness
                    | TokenKind::KwFunction
                    | TokenKind::KwPredicate
                    | TokenKind::KwLeast
                    | TokenKind::KwGreatest
                    | TokenKind::KwInductive
                    | TokenKind::KwTwostate
                    | TokenKind::KwLemma
                    | TokenKind::KwCopredicate
                    | TokenKind::KwGhost
                    | TokenKind::KwStatic
                    | TokenKind::KwImport
                    | TokenKind::KwExport
                    | TokenKind::KwClass
                    | TokenKind::KwTrait
                    | TokenKind::KwDatatype
                    | TokenKind::KwCodatatype
                    | TokenKind::KwVar
                    | TokenKind::KwConst
                    | TokenKind::KwNewtype
                    | TokenKind::KwType
                    | TokenKind::KwIterator
                    | TokenKind::KwMethod
                    | TokenKind::KwColemma
                    | TokenKind::KwConstructor
            )
        })
    }

    fn scan_kind(&self, at: Cursor) -> &TokenKind {
        match self.tokens.get(at.pos).map(|t| &t.kind) {
            Some(TokenKind::ShiftRight) => &TokenKind::Gt,
            Some(kind) => kind,
            None => &TokenKind::Eof,
        }
    }

    fn scan_next(&self, at: Cursor) -> Cursor {
        let is_first_half = !at.in_shift
            && self
                .tokens
                .get(at.pos)
                .is_some_and(|t| t.kind == TokenKind::ShiftRight);
        Cursor {
            pos: at.pos + usize::from(!is_first_half),
            in_shift: is_first_half,
        }
    }

    /// If `"<" Type { "," Type } ">"` is next, the position after it.
    fn scan_type_args(&self) -> Option<Cursor> {
        if self.pending_gt {
            return None;
        }
        self.scan_type_list(
            Cursor {
                pos: self.pos,
                in_shift: false,
            },
            0,
        )
    }

    fn scan_type_list(&self, at: Cursor, depth: usize) -> Option<Cursor> {
        if *self.scan_kind(at) != TokenKind::Lt {
            return None;
        }
        self.scan_type_sequence(self.scan_next(at), &TokenKind::Gt, depth)
    }

    fn scan_type_sequence(
        &self,
        mut at: Cursor,
        close: &TokenKind,
        depth: usize,
    ) -> Option<Cursor> {
        loop {
            if *self.scan_kind(at) == TokenKind::KwGhost {
                at = self.scan_next(at);
            }
            at = self.scan_type(at, depth)?;
            let kind = self.scan_kind(at);
            if kind == close {
                return Some(self.scan_next(at));
            }
            if *kind != TokenKind::Comma {
                return None;
            }
            at = self.scan_next(at);
        }
    }

    fn scan_type(&self, at: Cursor, depth: usize) -> Option<Cursor> {
        let mut at = self.scan_non_arrow_type(at, depth)?;
        while matches!(
            self.scan_kind(at),
            TokenKind::Arrow | TokenKind::PartialArrow | TokenKind::TotalArrow
        ) {
            at = self.scan_non_arrow_type(self.scan_next(at), depth)?;
        }
        Some(at)
    }

    fn scan_non_arrow_type(&self, at: Cursor, depth: usize) -> Option<Cursor> {
        if depth >= super::MAX_PARSER_DEPTH {
            return None;
        }
        let mut next = self.scan_next(at);
        match self.scan_kind(at) {
            TokenKind::KwBool
            | TokenKind::KwChar
            | TokenKind::KwNat
            | TokenKind::KwInt
            | TokenKind::KwReal
            | TokenKind::KwOrdinal
            | TokenKind::KwString
            | TokenKind::KwObject => Some(next),
            TokenKind::KwSet
            | TokenKind::KwIset
            | TokenKind::KwMultiset
            | TokenKind::KwSeq
            | TokenKind::KwMap
            | TokenKind::KwImap => self.scan_optional_type_list(next, depth),
            TokenKind::Ident(name) if is_reserved_type_ident(name) => {
                self.scan_optional_type_list(next, depth)
            }
            TokenKind::LParen => {
                if *self.scan_kind(next) == TokenKind::RParen {
                    Some(self.scan_next(next))
                } else {
                    self.scan_type_sequence(next, &TokenKind::RParen, depth + 1)
                }
            }
            kind if is_ident_like(kind) => loop {
                next = self.scan_optional_type_list(next, depth)?;
                if *self.scan_kind(next) != TokenKind::Dot {
                    return Some(next);
                }
                next = self.scan_next(next);
                if !is_ident_like(self.scan_kind(next)) {
                    return None;
                }
                next = self.scan_next(next);
            },
            _ => None,
        }
    }

    fn scan_optional_type_list(&self, at: Cursor, depth: usize) -> Option<Cursor> {
        if *self.scan_kind(at) == TokenKind::Lt {
            self.scan_type_list(at, depth + 1)
        } else {
            Some(at)
        }
    }
}

pub(crate) fn type_span(ty: &TypeExpr) -> Span {
    match ty {
        TypeExpr::Primitive(_, sp) | TypeExpr::Infer(sp) => *sp,
        TypeExpr::Named { span, .. }
        | TypeExpr::Tuple { span, .. }
        | TypeExpr::Arrow { span, .. } => *span,
    }
}

/// The type as Dafny writes it in messages.
#[must_use]
pub fn type_to_string(ty: &TypeExpr) -> String {
    let join = |types: &[TypeExpr]| {
        types
            .iter()
            .map(type_to_string)
            .collect::<Vec<_>>()
            .join(", ")
    };
    match ty {
        TypeExpr::Primitive(name, _) => name.clone(),
        TypeExpr::Infer(_) => "?".to_owned(),
        TypeExpr::Named { path, args, .. } => {
            let name = path
                .iter()
                .map(|id| id.name.as_str())
                .collect::<Vec<_>>()
                .join(".");
            if args.is_empty() {
                name
            } else {
                format!("{name}<{}>", join(args))
            }
        }
        TypeExpr::Tuple { elems, .. } => format!("({})", join(elems)),
        TypeExpr::Arrow {
            kind, params, ret, ..
        } => {
            let arrow = match kind {
                ArrowKind::Total => "~>",
                ArrowKind::Partial => "-->",
                ArrowKind::Pure => "->",
            };
            let params = match params.as_slice() {
                [only] if !matches!(only, TypeExpr::Tuple { .. } | TypeExpr::Arrow { .. }) => {
                    type_to_string(only)
                }
                many => format!("({})", join(many)),
            };
            format!("{params} {arrow} {}", type_to_string(ret))
        }
    }
}
