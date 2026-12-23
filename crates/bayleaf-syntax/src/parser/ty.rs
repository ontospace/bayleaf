use bayleaf_core::Span;

use crate::model::ast::{ArrowKind, TypeCharacteristic, TypeExpr, TypeParam, TypeVariance};
use crate::model::token::TokenKind;
use crate::parser::{Parser, ident_name, is_ident_like};

impl Parser<'_> {
    pub(crate) fn parse_type_params(&mut self) -> Vec<TypeParam> {
        if !self.eat(&TokenKind::Lt) {
            return Vec::new();
        }
        let mut params = Vec::new();
        while !self.at_gt() && !self.at_eof() {
            let start = self.current().span;
            let variance = if self.eat(&TokenKind::Plus) {
                TypeVariance::Covariant
            } else if self.eat(&TokenKind::Minus) {
                TypeVariance::Contravariant
            } else if self.eat(&TokenKind::Star) {
                TypeVariance::Nonvariant
            } else {
                let _ = self.eat(&TokenKind::Bang);
                TypeVariance::Invariant
            };
            let name = self.parse_ident("type parameter name expected");
            self.check_declared_ident(&name, false);
            let characteristics = self.parse_type_characteristics();
            let mut bounds = Vec::new();
            if self.eat(&TokenKind::KwExtends) {
                bounds.push(self.parse_type());
                while self.eat(&TokenKind::Plus) || self.eat(&TokenKind::KwExtends) {
                    bounds.push(self.parse_type());
                }
            }
            let end = self.prev_span();
            params.push(TypeParam {
                variance,
                name,
                characteristics,
                bounds,
                span: start.merge(end),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect_gt("'>' expected after type parameters");
        params
    }

    pub(crate) fn parse_type_characteristics(&mut self) -> Vec<TypeCharacteristic> {
        if !self.at(&TokenKind::LParen) {
            return Vec::new();
        }
        let looks_like_char = matches!(
            self.peek_kind(1),
            TokenKind::EqEq | TokenKind::Bang | TokenKind::IntLit(_)
        );
        if !looks_like_char {
            return Vec::new();
        }
        self.advance(); // (
        let mut chars = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at_eof() {
            if self.eat(&TokenKind::EqEq) {
                chars.push(TypeCharacteristic::Equality);
            } else if self.eat(&TokenKind::Bang) {
                if self.eat(&TokenKind::KwNew) {
                    chars.push(TypeCharacteristic::NoReference);
                } else {
                    self.error(
                        self.current().span,
                        "'new' expected after '!' in type characteristic",
                    );
                }
            } else if let TokenKind::IntLit(s) = self.peek_kind(0).clone() {
                let sp = self.advance().span;
                match s.as_str() {
                    "0" => chars.push(TypeCharacteristic::AutoInit),
                    "00" => chars.push(TypeCharacteristic::NonEmpty),
                    _ => self.error(sp, "invalid type characteristic (expected '0' or '00')"),
                }
            } else {
                let sp = self.current().span;
                self.error(sp, "invalid type characteristic");
                self.advance();
                break;
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(
            &TokenKind::RParen,
            "')' expected after type characteristics",
        );
        chars
    }

    pub(crate) fn parse_type(&mut self) -> TypeExpr {
        self.parse_type_with_cast_mode(false)
    }

    pub(crate) fn parse_cast_type(&mut self) -> TypeExpr {
        self.parse_type_with_cast_mode(true)
    }

    fn parse_type_with_cast_mode(&mut self, in_cast: bool) -> TypeExpr {
        if !self.enter_depth() {
            return TypeExpr::Infer(self.current().span);
        }
        let start = self.current().span;
        let first = self.parse_single_type(in_cast);
        let res = if let Some(arrow) = self.try_parse_arrow_kind() {
            let ret = self.parse_type_with_cast_mode(in_cast);
            let end = type_span(&ret);
            let params = match first {
                TypeExpr::Tuple { elems, .. } => elems,
                other => vec![other],
            };
            TypeExpr::Arrow {
                kind: arrow,
                params,
                ret: Box::new(ret),
                span: start.merge(end),
            }
        } else {
            first
        };
        self.leave_depth();
        res
    }

    fn try_parse_arrow_kind(&mut self) -> Option<ArrowKind> {
        if self.eat(&TokenKind::Arrow) {
            Some(ArrowKind::Pure)
        } else if self.eat(&TokenKind::PartialArrow) {
            Some(ArrowKind::Partial)
        } else if self.eat(&TokenKind::TotalArrow) {
            Some(ArrowKind::Total)
        } else {
            None
        }
    }

    fn parse_single_type(&mut self, in_cast: bool) -> TypeExpr {
        let start = self.current().span;
        if self.eat(&TokenKind::LParen) {
            if self.eat(&TokenKind::RParen) {
                return TypeExpr::Tuple {
                    elems: Vec::new(),
                    ghost_elems: Vec::new(),
                    span: start.merge(self.prev_span()),
                };
            }
            let mut ghost_elems = vec![self.eat(&TokenKind::KwGhost)];
            let mut elems = vec![self.parse_type()];
            let mut is_tuple = false;
            while self.eat(&TokenKind::Comma) {
                is_tuple = true;
                if self.at(&TokenKind::RParen) {
                    break;
                }
                ghost_elems.push(self.eat(&TokenKind::KwGhost));
                elems.push(self.parse_type());
            }
            let end = self.expect(&TokenKind::RParen, "')' expected in type");
            if !is_tuple && !ghost_elems[0] && elems.len() == 1 {
                return elems.pop().unwrap_or(TypeExpr::Infer(start));
            }
            return TypeExpr::Tuple {
                elems,
                ghost_elems,
                span: start.merge(end),
            };
        }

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
            let sp = self.advance().span;
            return TypeExpr::Primitive(name.to_owned(), sp);
        }

        let coll = match self.peek_kind(0) {
            TokenKind::KwSeq => Some("seq"),
            TokenKind::KwSet => Some("set"),
            TokenKind::KwIset => Some("iset"),
            TokenKind::KwMultiset => Some("multiset"),
            TokenKind::KwMap => Some("map"),
            TokenKind::KwImap => Some("imap"),
            _ => None,
        };
        if let Some(name) = coll {
            let ident_sp = self.advance().span;
            let args = if !in_cast || self.looks_like_balanced_type_args() {
                self.parse_optional_type_args()
            } else {
                Vec::new()
            };
            let end = args.last().map_or(ident_sp, type_span);
            return TypeExpr::Named {
                path: vec![crate::model::ast::Ident {
                    name: name.to_owned(),
                    span: ident_sp,
                }],
                args,
                span: ident_sp.merge(end),
            };
        }

        if is_ident_like(self.peek_kind(0)) {
            let path = self.parse_qualified_ident("type name expected");
            let args = if !in_cast || self.looks_like_balanced_type_args() {
                self.parse_optional_type_args()
            } else {
                Vec::new()
            };
            let end = args
                .last()
                .map_or_else(|| path.last().map_or(start, |i| i.span), type_span);
            return TypeExpr::Named {
                path,
                args,
                span: start.merge(end),
            };
        }

        let sp = self.current().span;
        self.error(sp, "type expected");
        TypeExpr::Infer(sp)
    }

    fn looks_like_balanced_type_args(&self) -> bool {
        self.scan_type_args_end().is_some()
    }

    pub(crate) fn parse_optional_type_args(&mut self) -> Vec<TypeExpr> {
        if !self.at(&TokenKind::Lt) || matches!(self.peek_kind(1), TokenKind::Minus) {
            return Vec::new();
        }
        self.advance(); // <
        let mut args = Vec::new();
        while !self.at_gt() && !self.at_eof() {
            args.push(self.parse_type());
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect_gt("'>' expected after type arguments");
        args
    }

    pub(crate) fn looks_like_type_args(&self) -> bool {
        let Some((end_idx, has_trailing_gt)) = self.scan_type_args_end() else {
            return false;
        };
        let next = if has_trailing_gt {
            Some(&TokenKind::Gt)
        } else {
            self.tokens.get(end_idx + 1).map(|t| &t.kind)
        };
        matches!(
            next,
            Some(
                TokenKind::LParen
                    | TokenKind::LBracket
                    | TokenKind::At
                    | TokenKind::Hash
                    | TokenKind::Dot
                    | TokenKind::Comma
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
                    | TokenKind::Semi
                    | TokenKind::Colon
                    | TokenKind::ColonColon
                    | TokenKind::EqEq
                    | TokenKind::Neq
            )
        )
    }

    fn scan_type_args_end(&self) -> Option<(usize, bool)> {
        if !self.at(&TokenKind::Lt) {
            return None;
        }
        let mut i = self.pos + 1;
        let mut angle_depth = 1_usize;
        let mut paren_depth = 0_usize;
        while let Some(tok) = self.tokens.get(i) {
            match &tok.kind {
                TokenKind::Lt => angle_depth += 1,
                TokenKind::Gt | TokenKind::ShiftRight => {
                    let close_count = if matches!(tok.kind, TokenKind::ShiftRight) {
                        2
                    } else {
                        1
                    };
                    if angle_depth <= close_count && paren_depth == 0 {
                        let has_trailing_gt =
                            matches!(tok.kind, TokenKind::ShiftRight) && angle_depth == 1;
                        return Some((i, has_trailing_gt));
                    }
                    angle_depth = angle_depth.saturating_sub(close_count);
                }
                TokenKind::LParen => paren_depth += 1,
                TokenKind::RParen => {
                    if paren_depth == 0 {
                        return None;
                    }
                    paren_depth -= 1;
                }
                TokenKind::Comma
                | TokenKind::Dot
                | TokenKind::Arrow
                | TokenKind::PartialArrow
                | TokenKind::TotalArrow
                | TokenKind::KwBool
                | TokenKind::KwInt
                | TokenKind::KwNat
                | TokenKind::KwReal
                | TokenKind::KwChar
                | TokenKind::KwString
                | TokenKind::KwOrdinal
                | TokenKind::KwObject
                | TokenKind::KwSeq
                | TokenKind::KwSet
                | TokenKind::KwIset
                | TokenKind::KwMultiset
                | TokenKind::KwMap
                | TokenKind::KwImap
                | TokenKind::KwGhost => {}
                kind if ident_name(kind).is_some() => {}
                _ => return None,
            }
            i += 1;
        }
        None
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
