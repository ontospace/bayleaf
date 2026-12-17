use bayleaf_core::Span;

use crate::ast::{BinOp, CompKind, Expr, Ident, MatchCaseExpr, QuantKind, Stmt, UnOp};
use crate::parser::{Parser, ident_name, is_ident_like};
use crate::token::TokenKind;

impl Parser<'_> {
    pub(crate) fn parse_expr(&mut self) -> Expr {
        // Check unparenthesized single-identifier lambda `x [requires/reads ...] => body`
        // at the lowest expression precedence so `requires d < obj => ...` stops before `=>`.
        if self.allow_unparen_lambda
            && is_ident_like(self.peek_kind(0))
            && matches!(
                self.peek_kind(1),
                TokenKind::FatArrow | TokenKind::KwRequires | TokenKind::KwReads
            )
        {
            let start = self.current().span;
            let saved = self.save();
            let id = self.parse_ident("lambda parameter expected");
            let specs = self.parse_lambda_spec_clauses();
            if self.eat(&TokenKind::FatArrow) {
                let body = self.parse_expr();
                let sp = start.merge(expr_span(&body));
                return Expr::Lambda {
                    params: vec![crate::ast::BoundVar {
                        attrs: Vec::new(),
                        name: id,
                        ty: None,
                        domain: None,
                        range: None,
                        destruct_path: None,
                        span: start,
                    }],
                    specs,
                    body: Box::new(body),
                    span: sp,
                };
            }
            self.restore(saved);
        }

        let first = self.parse_equiv_expr();
        if self.allow_stmt_expr_semi
            && self.at(&TokenKind::Semi)
            && !matches!(
                self.peek_kind(1),
                TokenKind::LBrace
                    | TokenKind::RBrace
                    | TokenKind::Semi
                    | TokenKind::Comma
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::KwCase
                    | TokenKind::KwElse
                    | TokenKind::KwThen
                    | TokenKind::KwInvariant
                    | TokenKind::KwDecreases
                    | TokenKind::KwModifies
                    | TokenKind::Eof
            )
        {
            self.advance();
            let sp = expr_span(&first);
            let rest = self.parse_expr();
            let full = sp.merge(expr_span(&rest));
            return Expr::StmtExpr {
                stmt: Box::new(Stmt::CallOrExpr {
                    expr: first,
                    by_block: None,
                    span: sp,
                }),
                expr: Box::new(rest),
                span: full,
            };
        }
        first
    }

    fn parse_equiv_expr(&mut self) -> Expr {
        let mut left = self.parse_implies_expr();
        while self.eat(&TokenKind::Equiv) {
            let right = self.parse_implies_expr();
            let sp = expr_span(&left).merge(expr_span(&right));
            left = Expr::Binary {
                op: BinOp::Equiv,
                left: Box::new(left),
                right: Box::new(right),
                span: sp,
            };
        }
        left
    }

    fn parse_implies_expr(&mut self) -> Expr {
        let left = self.parse_logical_expr();
        if self.eat(&TokenKind::Implies) {
            let right = self.parse_implies_expr();
            let sp = expr_span(&left).merge(expr_span(&right));
            return Expr::Binary {
                op: BinOp::Implies,
                left: Box::new(left),
                right: Box::new(right),
                span: sp,
            };
        }
        let mut acc = left;
        while self.eat(&TokenKind::Explies) {
            let right = self.parse_logical_expr();
            let sp = expr_span(&acc).merge(expr_span(&right));
            acc = Expr::Binary {
                op: BinOp::Explies,
                left: Box::new(acc),
                right: Box::new(right),
                span: sp,
            };
        }
        acc
    }

    fn parse_logical_expr(&mut self) -> Expr {
        // Leading-bullet `&&` / `||` expressions (e.g. `ensures && a && b`).
        if self.eat(&TokenKind::AndAnd) {
            let mut acc = self.parse_relational_expr();
            while self.eat(&TokenKind::AndAnd) {
                let right = self.parse_relational_expr();
                let sp = expr_span(&acc).merge(expr_span(&right));
                acc = Expr::Binary {
                    op: BinOp::And,
                    left: Box::new(acc),
                    right: Box::new(right),
                    span: sp,
                };
            }
            return acc;
        }
        if self.eat(&TokenKind::OrOr) {
            let mut acc = self.parse_relational_expr();
            while self.eat(&TokenKind::OrOr) {
                let right = self.parse_relational_expr();
                let sp = expr_span(&acc).merge(expr_span(&right));
                acc = Expr::Binary {
                    op: BinOp::Or,
                    left: Box::new(acc),
                    right: Box::new(right),
                    span: sp,
                };
            }
            return acc;
        }

        let mut acc = self.parse_relational_expr();
        loop {
            let op = if self.eat(&TokenKind::AndAnd) {
                BinOp::And
            } else if self.eat(&TokenKind::OrOr) {
                BinOp::Or
            } else {
                break;
            };
            let right = self.parse_relational_expr();
            let sp = expr_span(&acc).merge(expr_span(&right));
            acc = Expr::Binary {
                op,
                left: Box::new(acc),
                right: Box::new(right),
                span: sp,
            };
        }
        acc
    }

    fn parse_relational_expr(&mut self) -> Expr {
        let first = self.parse_shift_expr();
        if (self.at(&TokenKind::EqEq) || self.at(&TokenKind::Neq))
            && matches!(self.peek_kind(1), TokenKind::Hash)
        {
            let mut clauses = Vec::new();
            let mut prev = first;
            while (self.at(&TokenKind::EqEq) || self.at(&TokenKind::Neq))
                && matches!(self.peek_kind(1), TokenKind::Hash)
            {
                let is_neq = self.at(&TokenKind::Neq);
                self.advance(); // == or !=
                self.advance(); // #
                self.expect(
                    &TokenKind::LBracket,
                    "'[' expected after '#' in prefix equality",
                );
                let k = self.parse_expr();
                self.expect(
                    &TokenKind::RBracket,
                    "']' expected after prefix equality bound",
                );
                let right = self.parse_shift_expr();
                let sp = expr_span(&prev).merge(expr_span(&right));
                clauses.push(Expr::PrefixEq {
                    is_neq,
                    k: Box::new(k),
                    left: Box::new(prev),
                    right: Box::new(right.clone()),
                    span: sp,
                });
                prev = right;
            }
            let mut it = clauses.into_iter();
            let mut acc = it.next().expect("non-empty prefix eq chain");
            for next in it {
                let sp = expr_span(&acc).merge(expr_span(&next));
                acc = Expr::Binary {
                    op: BinOp::And,
                    left: Box::new(acc),
                    right: Box::new(next),
                    span: sp,
                };
            }
            return acc;
        }
        let mut chain = Vec::new();
        while let Some(op) = self.try_parse_rel_op() {
            let rhs = if matches!(op, BinOp::DecreasesTo | BinOp::NonincreasesTo)
                && matches!(
                    self.peek_kind(0),
                    TokenKind::RParen | TokenKind::Semi | TokenKind::Comma | TokenKind::Eof
                ) {
                Expr::Tuple(Vec::new(), self.current().span)
            } else {
                self.parse_shift_expr()
            };
            chain.push((op, rhs));
        }
        if chain.is_empty() {
            return first;
        }
        if chain.len() == 1 {
            let (op, rhs) = chain.pop().expect("len == 1");
            let sp = expr_span(&first).merge(expr_span(&rhs));
            return Expr::Binary {
                op,
                left: Box::new(first),
                right: Box::new(rhs),
                span: sp,
            };
        }
        let end = chain
            .last()
            .map_or_else(|| expr_span(&first), |(_, e)| expr_span(e));
        let sp = expr_span(&first).merge(end);
        Expr::ChainedRel {
            first: Box::new(first),
            ops: chain,
            span: sp,
        }
    }

    fn try_parse_rel_op(&mut self) -> Option<BinOp> {
        if matches!(self.peek_kind(0), TokenKind::KwDecreases)
            && matches!(self.peek_kind(1), TokenKind::KwTo)
        {
            self.advance();
            self.advance();
            return Some(BinOp::DecreasesTo);
        }
        if matches!(self.peek_kind(0), TokenKind::Ident(s) if s == "nonincreases")
            && matches!(self.peek_kind(1), TokenKind::KwTo)
        {
            self.advance();
            self.advance();
            return Some(BinOp::NonincreasesTo);
        }
        let op = match self.peek_kind(0) {
            TokenKind::EqEq => BinOp::Eq,
            TokenKind::Neq => BinOp::Neq,
            TokenKind::Lt => BinOp::Lt,
            TokenKind::Le => BinOp::Le,
            TokenKind::Gt => BinOp::Gt,
            TokenKind::Ge => BinOp::Ge,
            TokenKind::KwIn => BinOp::In,
            TokenKind::BangIn => BinOp::NotIn,
            TokenKind::BangBang => BinOp::Disjoint,
            _ => return None,
        };
        self.advance();
        Some(op)
    }

    fn parse_shift_expr(&mut self) -> Expr {
        let mut acc = self.parse_add_expr();
        loop {
            let op = if self.eat(&TokenKind::ShiftLeft) {
                BinOp::ShiftLeft
            } else if self.eat(&TokenKind::ShiftRight) {
                BinOp::ShiftRight
            } else {
                break;
            };
            let right = self.parse_add_expr();
            let sp = expr_span(&acc).merge(expr_span(&right));
            acc = Expr::Binary {
                op,
                left: Box::new(acc),
                right: Box::new(right),
                span: sp,
            };
        }
        acc
    }

    fn parse_add_expr(&mut self) -> Expr {
        let mut acc = self.parse_mul_expr();
        loop {
            let op = if self.eat(&TokenKind::Plus) {
                BinOp::Add
            } else if self.eat(&TokenKind::Minus) {
                BinOp::Sub
            } else {
                break;
            };
            let right = self.parse_mul_expr();
            let sp = expr_span(&acc).merge(expr_span(&right));
            acc = Expr::Binary {
                op,
                left: Box::new(acc),
                right: Box::new(right),
                span: sp,
            };
        }
        acc
    }

    fn parse_mul_expr(&mut self) -> Expr {
        let mut acc = self.parse_bit_expr();
        loop {
            let op = if self.eat(&TokenKind::Star) {
                BinOp::Mul
            } else if self.eat(&TokenKind::Slash) {
                BinOp::Div
            } else if self.eat(&TokenKind::Percent) {
                BinOp::Mod
            } else {
                break;
            };
            let right = self.parse_bit_expr();
            let sp = expr_span(&acc).merge(expr_span(&right));
            acc = Expr::Binary {
                op,
                left: Box::new(acc),
                right: Box::new(right),
                span: sp,
            };
        }
        acc
    }

    fn parse_bit_expr(&mut self) -> Expr {
        let mut acc = self.parse_as_is_expr();
        loop {
            let op = if self.eat(&TokenKind::Amp) {
                BinOp::BitAnd
            } else if self.allow_pipe_binop && self.eat(&TokenKind::Pipe) {
                BinOp::BitOr
            } else if self.eat(&TokenKind::Caret) {
                BinOp::BitXor
            } else {
                break;
            };
            let right = self.parse_as_is_expr();
            let sp = expr_span(&acc).merge(expr_span(&right));
            acc = Expr::Binary {
                op,
                left: Box::new(acc),
                right: Box::new(right),
                span: sp,
            };
        }
        acc
    }

    fn parse_as_is_expr(&mut self) -> Expr {
        let mut expr = self.parse_unary_expr();
        loop {
            if self.eat(&TokenKind::KwAs) {
                let ty = self.parse_cast_type();
                let sp = expr_span(&expr).merge(self.current().span);
                expr = Expr::As {
                    expr: Box::new(expr),
                    ty,
                    span: sp,
                };
            } else if self.eat(&TokenKind::KwIs) {
                let ty = self.parse_cast_type();
                let sp = expr_span(&expr).merge(self.current().span);
                expr = Expr::Is {
                    expr: Box::new(expr),
                    ty,
                    span: sp,
                };
            } else {
                break;
            }
        }
        expr
    }

    pub(crate) fn parse_unary_expr(&mut self) -> Expr {
        let start = self.current().span;
        if self.eat(&TokenKind::Bang) {
            let inner = self.parse_unary_expr();
            let sp = start.merge(expr_span(&inner));
            return Expr::Unary {
                op: UnOp::Not,
                expr: Box::new(inner),
                span: sp,
            };
        }
        if self.eat(&TokenKind::Minus) {
            let inner = self.parse_unary_expr();
            let sp = start.merge(expr_span(&inner));
            return Expr::Unary {
                op: UnOp::Neg,
                expr: Box::new(inner),
                span: sp,
            };
        }
        if self.eat(&TokenKind::BangBang) {
            let inner = self.parse_unary_expr();
            let sp = start.merge(expr_span(&inner));
            return Expr::Unary {
                op: UnOp::Not,
                expr: Box::new(Expr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(inner),
                    span: sp,
                }),
                span: sp,
            };
        }
        if self.eat(&TokenKind::Tilde) {
            let inner = self.parse_unary_expr();
            let sp = start.merge(expr_span(&inner));
            return Expr::Unary {
                op: UnOp::BitNot,
                expr: Box::new(inner),
                span: sp,
            };
        }
        self.parse_postfix_expr()
    }

    #[allow(clippy::too_many_lines)]
    fn parse_postfix_expr(&mut self) -> Expr {
        let mut expr = self.parse_primary_expr();
        loop {
            if self.eat(&TokenKind::Dot) {
                if self.eat(&TokenKind::LParen) {
                    // Datatype functional update `e.(f := v, g := w)`
                    let mut updates = Vec::new();
                    while !self.at(&TokenKind::RParen) && !self.at_eof() {
                        let field =
                            self.parse_ident_or_int("field name expected in datatype update");
                        self.expect(&TokenKind::ColonEq, "':=' expected in datatype update");
                        let val = self.parse_expr();
                        updates.push((field, val));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    let end = self.expect(&TokenKind::RParen, "')' expected in datatype update");
                    let sp = expr_span(&expr).merge(end);
                    expr = Expr::DatatypeUpdate {
                        receiver: Box::new(expr),
                        updates,
                        span: sp,
                    };
                } else if let TokenKind::IntLit(idx) = self.peek_kind(0).clone()
                    && !matches!(
                        self.peek_kind(1),
                        TokenKind::Hash | TokenKind::LParen | TokenKind::Lt
                    )
                {
                    let end = self.advance().span;
                    let sp = expr_span(&expr).merge(end);
                    expr = Expr::TupleIndex {
                        receiver: Box::new(expr),
                        index: idx,
                        span: sp,
                    };
                } else if let TokenKind::RealLit(pair) = self.peek_kind(0).clone()
                    && let Some((first_idx, second_idx)) = pair.split_once('.')
                    && !first_idx.is_empty()
                    && !second_idx.is_empty()
                    && first_idx.bytes().all(|b| b.is_ascii_digit())
                    && second_idx.bytes().all(|b| b.is_ascii_digit())
                {
                    let end = self.advance().span;
                    let sp = expr_span(&expr).merge(end);
                    let inner = Expr::TupleIndex {
                        receiver: Box::new(expr),
                        index: first_idx.to_owned(),
                        span: sp,
                    };
                    expr = Expr::TupleIndex {
                        receiver: Box::new(inner),
                        index: second_idx.to_owned(),
                        span: sp,
                    };
                } else {
                    let member = if matches!(self.peek_kind(0), TokenKind::IntLit(_)) {
                        self.parse_ident_or_int("member name expected after '.'")
                    } else {
                        self.parse_member_ident()
                    };
                    if self.eat(&TokenKind::At) {
                        let _label = self.parse_ident_or_int("label expected after '@'");
                    }
                    if self.eat(&TokenKind::Hash) {
                        let type_args = if self.looks_like_type_args() {
                            self.parse_optional_type_args()
                        } else {
                            Vec::new()
                        };
                        if self.eat(&TokenKind::At) {
                            let _label = self.parse_ident_or_int("label expected after '@'");
                        }
                        self.expect(&TokenKind::LBracket, "'[' expected after '#'");
                        let k = self.parse_expr();
                        self.expect(&TokenKind::RBracket, "']' expected after prefix bound");
                        let args = self.parse_call_arg_list();
                        let sp = expr_span(&expr).merge(self.current().span);
                        let callee = Expr::Member {
                            receiver: Box::new(expr),
                            member,
                            type_args: Vec::new(),
                            span: sp,
                        };
                        expr = Expr::PrefixCall {
                            callee: Box::new(callee),
                            type_args,
                            k: Box::new(k),
                            args,
                            span: sp,
                        };
                    } else {
                        let type_args = if self.looks_like_type_args() {
                            self.parse_optional_type_args()
                        } else {
                            Vec::new()
                        };
                        if self.eat(&TokenKind::At) {
                            let _label = self.parse_ident_or_int("label expected after '@'");
                        }
                        let sp = expr_span(&expr).merge(self.current().span);
                        expr = Expr::Member {
                            receiver: Box::new(expr),
                            member,
                            type_args,
                            span: sp,
                        };
                    }
                }
            } else if self.eat(&TokenKind::Backtick) {
                if self.eat(&TokenKind::LBrace) {
                    while !self.at(&TokenKind::RBrace) && !self.at_eof() {
                        let _ = self.parse_ident("field name expected");
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    let end = self.expect(&TokenKind::RBrace, "'}' expected in frame expression");
                    let sp = expr_span(&expr).merge(end);
                    expr = Expr::MemLoc {
                        receiver: Some(Box::new(expr)),
                        field: None,
                        indices: Vec::new(),
                        span: sp,
                    };
                } else if self.eat(&TokenKind::LBracket) {
                    let mut indices = Vec::new();
                    while !self.at(&TokenKind::RBracket) && !self.at_eof() {
                        indices.push(self.parse_expr());
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    let end = self.expect(&TokenKind::RBracket, "']' expected in frame expression");
                    let sp = expr_span(&expr).merge(end);
                    expr = Expr::MemLoc {
                        receiver: Some(Box::new(expr)),
                        field: None,
                        indices,
                        span: sp,
                    };
                } else {
                    let id = self.parse_ident("field name expected after '`'");
                    let sp = expr_span(&expr).merge(id.span);
                    expr = Expr::MemLoc {
                        receiver: Some(Box::new(expr)),
                        field: Some(id),
                        indices: Vec::new(),
                        span: sp,
                    };
                }
            } else if self.eat(&TokenKind::LParen) {
                let mut args = Vec::new();
                while !self.at(&TokenKind::RParen) && !self.at_eof() {
                    if (is_ident_like(self.peek_kind(0))
                        || matches!(self.peek_kind(0), TokenKind::IntLit(_)))
                        && matches!(self.peek_kind(1), TokenKind::ColonEq)
                    {
                        let n_start = self.current().span;
                        let name = self.parse_ident_or_int("argument name expected");
                        self.advance(); // :=
                        let value = self.parse_expr();
                        let sp = n_start.merge(expr_span(&value));
                        args.push(Expr::NamedArg {
                            name,
                            value: Box::new(value),
                            span: sp,
                        });
                    } else {
                        args.push(self.parse_expr());
                    }
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RParen, "')' expected after arguments");
                let sp = expr_span(&expr).merge(end);
                expr = match expr {
                    Expr::Member {
                        receiver,
                        member,
                        type_args,
                        ..
                    } => {
                        let callee = Expr::Member {
                            receiver,
                            member,
                            type_args: Vec::new(),
                            span: sp,
                        };
                        Expr::Call {
                            callee: Box::new(callee),
                            type_args,
                            args,
                            span: sp,
                        }
                    }
                    Expr::TypeAppliedIdent {
                        ident, type_args, ..
                    } => Expr::Call {
                        callee: Box::new(Expr::Ident(ident)),
                        type_args,
                        args,
                        span: sp,
                    },
                    other => Expr::Apply {
                        callee: Box::new(other),
                        args,
                        span: sp,
                    },
                };
            } else if self.eat(&TokenKind::LBracket) {
                expr = self.parse_bracket_postfix(expr);
            } else {
                break;
            }
        }
        expr
    }

    fn parse_bracket_postfix(&mut self, receiver: Expr) -> Expr {
        // Handles: `[..]`, `[..end]`, `[start..]`, `[start..end]`, `[i := v]`, `[i, j := v]`, `[i, j]`, `[a:b:c]`
        if self.eat(&TokenKind::DotDot) {
            let end_expr = if self.at(&TokenKind::RBracket) {
                None
            } else {
                Some(Box::new(self.parse_expr()))
            };
            let end = self.expect(&TokenKind::RBracket, "']' expected after slice");
            let sp = expr_span(&receiver).merge(end);
            return Expr::Slice {
                receiver: Box::new(receiver),
                start: None,
                end: end_expr,
                span: sp,
            };
        }

        let first = self.parse_expr();
        if self.eat(&TokenKind::DotDot) {
            let end_expr = if self.at(&TokenKind::RBracket) {
                None
            } else {
                Some(Box::new(self.parse_expr()))
            };
            let end = self.expect(&TokenKind::RBracket, "']' expected after slice");
            let sp = expr_span(&receiver).merge(end);
            return Expr::Slice {
                receiver: Box::new(receiver),
                start: Some(Box::new(first)),
                end: end_expr,
                span: sp,
            };
        }

        if self.eat(&TokenKind::Colon) {
            let mut lengths = vec![first];
            let mut has_tail = false;
            loop {
                if self.at(&TokenKind::RBracket) {
                    has_tail = true;
                    break;
                }
                lengths.push(self.parse_expr());
                if !self.eat(&TokenKind::Colon) {
                    break;
                }
            }
            let end = self.expect(
                &TokenKind::RBracket,
                "']' expected after subsequence lengths",
            );
            let sp = expr_span(&receiver).merge(end);
            return Expr::SubseqLengths {
                receiver: Box::new(receiver),
                lengths,
                has_tail,
                span: sp,
            };
        }

        if self.eat(&TokenKind::ColonEq) {
            let val = self.parse_expr();
            let end = self.expect(&TokenKind::RBracket, "']' expected after update");
            let sp = expr_span(&receiver).merge(end);
            return Expr::IndexUpdate {
                receiver: Box::new(receiver),
                index: Box::new(first),
                value: Box::new(val),
                span: sp,
            };
        }

        let mut indices = vec![first];
        while self.eat(&TokenKind::Comma) {
            indices.push(self.parse_expr());
        }
        if self.eat(&TokenKind::ColonEq) {
            let val = self.parse_expr();
            let end = self.expect(
                &TokenKind::RBracket,
                "']' expected after multi-index update",
            );
            let sp = expr_span(&receiver).merge(end);
            return Expr::MultiIndexUpdate {
                receiver: Box::new(receiver),
                indices,
                value: Box::new(val),
                span: sp,
            };
        }
        let end = self.expect(&TokenKind::RBracket, "']' expected after index");
        let sp = expr_span(&receiver).merge(end);
        Expr::Index {
            receiver: Box::new(receiver),
            indices,
            span: sp,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn parse_primary_expr(&mut self) -> Expr {
        let start = self.current().span;

        match self.peek_kind(0).clone() {
            TokenKind::Dot
                if matches!(
                    self.peek_kind(1),
                    TokenKind::IntLit(_) | TokenKind::RealLit(_)
                ) =>
            {
                self.advance();
                let tok = self.advance();
                let digits = match tok.kind {
                    TokenKind::IntLit(s) | TokenKind::RealLit(s) => s,
                    _ => String::new(),
                };
                Expr::RealLit(format!("0.{digits}"), start.merge(tok.span))
            }
            TokenKind::KwNew => self.parse_new_expr(),
            TokenKind::KwTrue => {
                self.advance();
                Expr::BoolLit(true, start)
            }
            TokenKind::KwFalse => {
                self.advance();
                Expr::BoolLit(false, start)
            }
            TokenKind::KwNull => {
                self.advance();
                Expr::Null(start)
            }
            TokenKind::KwThis => {
                self.advance();
                Expr::This(start)
            }
            TokenKind::IntLit(s) => {
                self.advance();
                Expr::IntLit(s, start)
            }
            TokenKind::RealLit(s) => {
                self.advance();
                Expr::RealLit(s, start)
            }
            TokenKind::StringLit(s, units) => {
                self.advance();
                Expr::StringLit(s, units, start)
            }
            TokenKind::VerbatimStringLit(s) => {
                self.advance();
                Expr::StringLit(s, None, start)
            }
            TokenKind::CharLit(s, unit) => {
                self.advance();
                if !self.opts.unicode_char && s.chars().any(|c| (c as u32) > 0xFFFF) {
                    self.error(start, "too many characters in character literal");
                }
                Expr::CharLit(s, unit, start)
            }
            TokenKind::Pipe => {
                self.advance();
                let prev_pipe = self.allow_pipe_binop;
                self.allow_pipe_binop = false;
                let inner = self.parse_expr();
                self.allow_pipe_binop = prev_pipe;
                let end = self.expect(&TokenKind::Pipe, "'|' expected to close cardinality");
                Expr::Cardinality(Box::new(inner), start.merge(end))
            }
            TokenKind::LParen => {
                let prev_pipe = self.allow_pipe_binop;
                self.allow_pipe_binop = true;
                let e = self.parse_paren_or_lambda();
                self.allow_pipe_binop = prev_pipe;
                e
            }
            TokenKind::LBracket => {
                self.advance();
                let mut elems = Vec::new();
                while !self.at(&TokenKind::RBracket) && !self.at_eof() {
                    elems.push(self.parse_expr());
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RBracket, "']' expected after sequence literal");
                Expr::SeqDisplay(elems, start.merge(end))
            }
            TokenKind::KwSeq => {
                self.advance();
                let _ = self.parse_optional_type_args();
                self.expect(&TokenKind::LParen, "'(' expected after 'seq'");
                let len = self.parse_expr();
                self.expect(&TokenKind::Comma, "',' expected in seq comprehension");
                let init = self.parse_expr();
                let end = self.expect(&TokenKind::RParen, "')' expected after seq comprehension");
                Expr::SeqComprehension {
                    len: Box::new(len),
                    init: Box::new(init),
                    span: start.merge(end),
                }
            }
            TokenKind::KwDecreases if matches!(self.peek_kind(1), TokenKind::KwTo) => {
                self.advance();
                self.advance();
                let rhs = if matches!(
                    self.peek_kind(0),
                    TokenKind::RParen | TokenKind::Semi | TokenKind::Comma | TokenKind::Eof
                ) {
                    Expr::Tuple(Vec::new(), start)
                } else {
                    self.parse_expr()
                };
                let sp = start.merge(expr_span(&rhs));
                Expr::Binary {
                    op: BinOp::DecreasesTo,
                    left: Box::new(Expr::Tuple(Vec::new(), start)),
                    right: Box::new(rhs),
                    span: sp,
                }
            }
            TokenKind::Ident(ref s)
                if s == "nonincreases" && matches!(self.peek_kind(1), TokenKind::KwTo) =>
            {
                self.advance();
                self.advance();
                let rhs = if matches!(
                    self.peek_kind(0),
                    TokenKind::RParen | TokenKind::Semi | TokenKind::Comma | TokenKind::Eof
                ) {
                    Expr::Tuple(Vec::new(), start)
                } else {
                    self.parse_expr()
                };
                let sp = start.merge(expr_span(&rhs));
                Expr::Binary {
                    op: BinOp::NonincreasesTo,
                    left: Box::new(Expr::Tuple(Vec::new(), start)),
                    right: Box::new(rhs),
                    span: sp,
                }
            }
            TokenKind::LBrace => self.parse_set_display(false),
            TokenKind::KwSet => self.parse_set_or_comprehension(false),
            TokenKind::KwIset => self.parse_set_or_comprehension(true),
            TokenKind::KwMultiset => self.parse_multiset_expr(),
            TokenKind::KwMap => self.parse_map_or_comprehension(false),
            TokenKind::KwImap => self.parse_map_or_comprehension(true),
            TokenKind::KwIf => {
                self.advance();
                let guard_vars = if self.looks_like_binding_guard() {
                    let vars = self.parse_bound_var_list(false);
                    let _guard_attrs = self.parse_attributes();
                    self.expect(&TokenKind::ColonBar, "':|' expected in if expression");
                    vars
                } else {
                    Vec::new()
                };
                let cond = self.parse_expr();
                self.expect(&TokenKind::KwThen, "'then' expected in if expression");
                let prev_semi = self.allow_stmt_expr_semi;
                self.allow_stmt_expr_semi = true;
                let then_branch = self.parse_expr();
                self.expect(&TokenKind::KwElse, "'else' expected in if expression");
                self.allow_stmt_expr_semi = prev_semi;
                let else_branch = self.parse_expr();
                let sp = start.merge(expr_span(&else_branch));
                Expr::If {
                    guard_vars,
                    cond: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                    span: sp,
                }
            }
            TokenKind::KwMatch => self.parse_match_expr(),
            TokenKind::KwGhost if matches!(self.peek_kind(1), TokenKind::KwVar) => {
                self.advance();
                self.parse_let_expr(true, start)
            }
            TokenKind::KwVar => self.parse_let_expr(false, start),
            TokenKind::KwForall if self.allow_stmt_expr_semi && self.looks_like_forall_stmt() => {
                let stmt = self.parse_stmt();
                let expr = self.parse_expr();
                let sp = start.merge(expr_span(&expr));
                Expr::StmtExpr {
                    stmt: Box::new(stmt),
                    expr: Box::new(expr),
                    span: sp,
                }
            }
            TokenKind::KwForall => self.parse_quantifier_expr(QuantKind::Forall),
            TokenKind::KwExists => self.parse_quantifier_expr(QuantKind::Exists),
            TokenKind::KwOld => self.parse_heap_unary_expr(HeapUnary::Old),
            TokenKind::KwFresh => self.parse_heap_unary_expr(HeapUnary::Fresh),
            TokenKind::KwAllocated => {
                self.advance();
                self.expect(&TokenKind::LParen, "'(' expected after 'allocated'");
                let inner = self.parse_expr();
                let end = self.expect(&TokenKind::RParen, "')' expected after 'allocated'");
                Expr::Allocated(Box::new(inner), start.merge(end))
            }
            TokenKind::KwUnchanged => {
                self.advance();
                let at_label = self.parse_optional_at_label();
                self.expect(&TokenKind::LParen, "'(' expected after 'unchanged'");
                let frames = self.parse_frame_list();
                let end = self.expect(&TokenKind::RParen, "')' expected after 'unchanged'");
                Expr::Unchanged {
                    at_label,
                    frames,
                    span: start.merge(end),
                }
            }
            TokenKind::KwAssert
            | TokenKind::KwAssume
            | TokenKind::KwExpect
            | TokenKind::KwReveal
            | TokenKind::KwCalc
            | TokenKind::KwLabel
            | TokenKind::ColonMinus => {
                let stmt = self.parse_stmt();
                let expr = self.parse_expr();
                let sp = start.merge(expr_span(&expr));
                Expr::StmtExpr {
                    stmt: Box::new(stmt),
                    expr: Box::new(expr),
                    span: sp,
                }
            }
            TokenKind::Ident(ref s) if s == "hide" && self.allow_stmt_expr_semi => {
                let stmt = self.parse_stmt();
                let expr = self.parse_expr();
                let sp = start.merge(expr_span(&expr));
                Expr::StmtExpr {
                    stmt: Box::new(stmt),
                    expr: Box::new(expr),
                    span: sp,
                }
            }
            TokenKind::Ident(ref s) if s == "_" => {
                self.advance();
                Expr::Wildcard(start)
            }
            TokenKind::Ellipsis => {
                self.advance();
                Expr::Wildcard(start)
            }
            TokenKind::Backtick => {
                self.advance();
                let id = self.parse_ident("field name expected after '`'");
                let sp = start.merge(id.span);
                Expr::MemLoc {
                    receiver: None,
                    field: Some(id),
                    indices: Vec::new(),
                    span: sp,
                }
            }
            kind if is_ident_like(&kind) => {
                if self.allow_unparen_lambda
                    && matches!(
                        self.peek_kind(1),
                        TokenKind::FatArrow | TokenKind::KwRequires | TokenKind::KwReads
                    )
                {
                    let saved = self.save();
                    let id = self.parse_ident("lambda parameter expected");
                    let specs = self.parse_lambda_spec_clauses();
                    if self.eat(&TokenKind::FatArrow) {
                        let body = self.parse_expr();
                        let sp = start.merge(expr_span(&body));
                        return Expr::Lambda {
                            params: vec![crate::ast::BoundVar {
                                attrs: Vec::new(),
                                name: id,
                                ty: None,
                                domain: None,
                                range: None,
                                destruct_path: None,
                                span: start,
                            }],
                            specs,
                            body: Box::new(body),
                            span: sp,
                        };
                    }
                    self.restore(saved);
                }
                let ident = self.parse_ident("identifier expected");
                if self.eat(&TokenKind::At) {
                    let _label = self.parse_ident_or_int("label expected after '@'");
                }
                if self.eat(&TokenKind::Hash) {
                    let type_args = if self.looks_like_type_args() {
                        self.parse_optional_type_args()
                    } else {
                        Vec::new()
                    };
                    self.expect(&TokenKind::LBracket, "'[' expected after '#'");
                    let k = self.parse_expr();
                    self.expect(&TokenKind::RBracket, "']' expected after prefix bound");
                    let args = self.parse_call_arg_list();
                    let sp = start.merge(self.current().span);
                    Expr::PrefixCall {
                        callee: Box::new(Expr::Ident(ident)),
                        type_args,
                        k: Box::new(k),
                        args,
                        span: sp,
                    }
                } else if self.looks_like_type_args() {
                    let type_args = self.parse_optional_type_args();
                    if self.eat(&TokenKind::At) {
                        let _label = self.parse_ident_or_int("label expected after '@'");
                    }
                    let sp = start.merge(self.current().span);
                    Expr::TypeAppliedIdent {
                        ident,
                        type_args,
                        span: sp,
                    }
                } else {
                    Expr::Ident(ident)
                }
            }
            _ => {
                self.error(start, "expression expected");
                self.advance();
                Expr::Wildcard(start)
            }
        }
    }

    fn parse_member_ident(&mut self) -> Ident {
        let tok = self.current().clone();
        if let Some(name) = ident_name(&tok.kind) {
            self.advance();
            return Ident {
                name,
                span: tok.span,
            };
        }
        let kw_name = match &tok.kind {
            TokenKind::KwRequires => Some("requires"),
            TokenKind::KwReads => Some("reads"),
            TokenKind::KwModifies => Some("modifies"),
            TokenKind::KwDecreases => Some("decreases"),
            _ => None,
        };
        if let Some(name) = kw_name {
            self.advance();
            return Ident {
                name: name.to_owned(),
                span: tok.span,
            };
        }
        self.error(tok.span, "member name expected after '.'");
        Ident {
            name: "<error>".to_owned(),
            span: tok.span,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn parse_paren_or_lambda(&mut self) -> Expr {
        let saved = self.save();
        let start = self.current().span;

        // Speculatively try lambda `(params) [reads ...] [requires ...] => body`
        self.advance(); // (
        let mut looks_lambda = true;
        let mut params = Vec::new();
        if !self.at(&TokenKind::RParen) {
            while !self.at(&TokenKind::RParen) && !self.at_eof() {
                if !is_ident_like(self.peek_kind(0)) && !self.at(&TokenKind::LBraceColon) {
                    looks_lambda = false;
                    break;
                }
                let b_start = self.current().span;
                let attrs = self.parse_attributes();
                if !is_ident_like(self.peek_kind(0)) {
                    looks_lambda = false;
                    break;
                }
                let name = self.parse_ident("parameter name expected");
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type())
                } else {
                    None
                };
                params.push(crate::ast::BoundVar {
                    attrs,
                    name,
                    ty,
                    domain: None,
                    range: None,
                    destruct_path: None,
                    span: b_start,
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        if looks_lambda && self.eat(&TokenKind::RParen) {
            let specs = self.parse_lambda_spec_clauses();
            if self.eat(&TokenKind::FatArrow) {
                let body = self.parse_expr();
                let sp = start.merge(expr_span(&body));
                return Expr::Lambda {
                    params,
                    specs,
                    body: Box::new(body),
                    span: sp,
                };
            }
        }

        // Not a lambda — restore and parse parenthesized expr or tuple.
        self.restore(saved);
        self.advance(); // (
        if self.eat(&TokenKind::RParen) {
            return Expr::Tuple(Vec::new(), start.merge(self.current().span));
        }
        let prev_semi = self.allow_stmt_expr_semi;
        let prev_unparen = self.allow_unparen_lambda;
        self.allow_stmt_expr_semi = true;
        self.allow_unparen_lambda = true;
        let (first, first_ghost, first_bind) = self.parse_paren_elem();
        let mut ghosts: Vec<Span> = first_ghost.into_iter().collect();
        let mut binds: Vec<Span> = first_bind.into_iter().collect();
        let res = if self.eat(&TokenKind::Comma) {
            let mut elems = vec![first];
            while !self.at(&TokenKind::RParen) && !self.at_eof() {
                let (e, g, b) = self.parse_paren_elem();
                if let Some(sp) = g {
                    ghosts.push(sp);
                }
                if let Some(sp) = b {
                    binds.push(sp);
                }
                elems.push(e);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RParen, "')' expected in tuple");
            let full_sp = start.merge(end);
            if let Some(pos) = elems.iter().position(|e| {
                matches!(
                    e,
                    Expr::Binary {
                        op: BinOp::DecreasesTo | BinOp::NonincreasesTo,
                        ..
                    }
                )
            }) {
                let tail = elems.split_off(pos + 1);
                let Some(Expr::Binary {
                    op, left, right, ..
                }) = elems.pop()
                else {
                    unreachable!();
                };
                if let Some(bsp) = binds.first().copied() {
                    self.error(
                        bsp,
                        "bindings are not allowed in `decreases to` expressions.",
                    );
                } else if let Some(gsp) = ghosts.first().copied() {
                    self.error(
                        gsp,
                        "'ghost' components are not allowed in `decreases to` expressions.",
                    );
                }
                let lhs = if elems.is_empty() {
                    *left
                } else {
                    elems.push(*left);
                    Expr::Tuple(elems, full_sp)
                };
                let rhs = if tail.is_empty() {
                    *right
                } else {
                    let mut r_elems = vec![*right];
                    r_elems.extend(tail);
                    Expr::Tuple(r_elems, full_sp)
                };
                Expr::Binary {
                    op,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                    span: full_sp,
                }
            } else {
                Expr::Tuple(elems, full_sp)
            }
        } else {
            let end = self.expect(&TokenKind::RParen, "')' expected");
            let inner_to_check = match &first {
                Expr::NamedArg { value, .. } => value.as_ref(),
                other => other,
            };
            if contains_decreases_to(inner_to_check) {
                if let Some(bsp) = binds.first().copied() {
                    self.error(
                        bsp,
                        "bindings are not allowed in `decreases to` expressions.",
                    );
                } else if let Some(gsp) = ghosts.first().copied() {
                    self.error(
                        gsp,
                        "'ghost' components are not allowed in `decreases to` expressions.",
                    );
                }
            }
            if !ghosts.is_empty() && !contains_decreases_to(inner_to_check) {
                Expr::Tuple(vec![first], start.merge(end))
            } else {
                Expr::Paren(Box::new(first), start.merge(end))
            }
        };
        self.allow_stmt_expr_semi = prev_semi;
        self.allow_unparen_lambda = prev_unparen;
        res
    }

    fn looks_like_forall_stmt(&self) -> bool {
        let mut i = self.pos + 1;
        let mut depth = 0_usize;
        let mut brace_depth = 0_usize;
        let mut saw_brace_at_zero = false;
        while let Some(tok) = self.tokens.get(i) {
            if brace_depth > 0 {
                match tok.kind {
                    TokenKind::LBrace => brace_depth += 1,
                    TokenKind::RBrace => {
                        brace_depth -= 1;
                        if brace_depth == 0 {
                            return !matches!(
                                self.tokens.get(i + 1).map(|t| &t.kind),
                                Some(TokenKind::ColonColon)
                            );
                        }
                    }
                    TokenKind::Semi => return true,
                    TokenKind::Eof => return false,
                    _ => {}
                }
                i += 1;
                continue;
            }
            match tok.kind {
                TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::LBrace => {
                    if depth == 0 {
                        saw_brace_at_zero = true;
                        brace_depth = 1;
                    } else {
                        depth += 1;
                    }
                }
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return saw_brace_at_zero;
                    }
                    depth -= 1;
                }
                TokenKind::ColonColon if depth == 0 => return false,
                TokenKind::KwEnsures | TokenKind::Semi if depth == 0 => return true,
                TokenKind::Eof => return saw_brace_at_zero,
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_paren_elem(&mut self) -> (Expr, Option<Span>, Option<Span>) {
        if self.at(&TokenKind::KwGhost) && matches!(self.peek_kind(1), TokenKind::KwVar) {
            let gsp = self.advance().span;
            return (self.parse_let_expr(true, gsp), None, None);
        }
        let ghost_sp = if self.at(&TokenKind::KwGhost) {
            Some(self.advance().span)
        } else {
            None
        };
        if (is_ident_like(self.peek_kind(0)) || matches!(self.peek_kind(0), TokenKind::IntLit(_)))
            && matches!(self.peek_kind(1), TokenKind::ColonEq)
        {
            let start = self.current().span;
            let tok = self.advance();
            let name = match tok.kind {
                TokenKind::IntLit(s) => Ident {
                    name: s,
                    span: tok.span,
                },
                other => Ident {
                    name: ident_name(&other).unwrap_or_default(),
                    span: tok.span,
                },
            };
            self.advance(); // :=
            let val = self.parse_expr();
            let sp = start.merge(expr_span(&val));
            let named = Expr::NamedArg {
                name,
                value: Box::new(val),
                span: sp,
            };
            let out = if let Some(gsp) = ghost_sp {
                Expr::Ghost(Box::new(named), gsp.merge(sp))
            } else {
                named
            };
            return (out, ghost_sp, Some(start));
        }
        let inner = self.parse_expr();
        let out = if let Some(gsp) = ghost_sp {
            let sp = gsp.merge(expr_span(&inner));
            Expr::Ghost(Box::new(inner), sp)
        } else {
            inner
        };
        (out, ghost_sp, None)
    }

    fn parse_call_arg_list(&mut self) -> Vec<Expr> {
        self.expect(&TokenKind::LParen, "'(' expected for arguments");
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at_eof() {
            if is_ident_like(self.peek_kind(0)) && matches!(self.peek_kind(1), TokenKind::ColonEq) {
                let n_start = self.current().span;
                let name = self.parse_ident("argument name expected");
                self.advance(); // :=
                let value = self.parse_expr();
                let sp = n_start.merge(expr_span(&value));
                args.push(Expr::NamedArg {
                    name,
                    value: Box::new(value),
                    span: sp,
                });
            } else {
                args.push(self.parse_expr());
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')' expected after arguments");
        args
    }

    fn parse_new_expr(&mut self) -> Expr {
        let allow_top_new = std::mem::replace(&mut self.allow_top_level_new, false);
        let parts = self.parse_new_parts();
        if !allow_top_new && parts.dims.is_empty() && (parts.ctor.is_some() || parts.init.is_some())
        {
            self.error(
                parts.span,
                "Calls with side-effects such as constructors are not allowed in expressions.",
            );
        }
        Expr::New {
            attrs: parts.attrs,
            ty: parts.ty,
            ctor: parts.ctor,
            dims: parts.dims,
            init: parts.init.map(Box::new),
            span: parts.span,
        }
    }

    pub(crate) fn parse_new_parts(&mut self) -> NewParts {
        let n_start = self.advance().span; // new
        let attrs = self.parse_attributes();
        let ty = if self.at(&TokenKind::LBracket) {
            None
        } else {
            Some(self.parse_type())
        };
        let ctor = if ty.is_some() && self.eat(&TokenKind::Dot) {
            let c = self.parse_ident("constructor name expected");
            let _ = self.parse_optional_type_args();
            Some(c)
        } else {
            None
        };
        let mut dims = Vec::new();
        let mut init = None;
        let has_brackets = self.eat(&TokenKind::LBracket);
        if has_brackets {
            while !self.at(&TokenKind::RBracket) && !self.at_eof() {
                dims.push(self.parse_expr());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket, "']' expected in array allocation");
        }
        if self.eat(&TokenKind::LParen) {
            if !self.at(&TokenKind::RParen) {
                let (first, _, _) = self.parse_paren_elem();
                if self.eat(&TokenKind::Comma) {
                    let mut elems = vec![first];
                    elems.push(self.parse_paren_elem().0);
                    while self.eat(&TokenKind::Comma) {
                        elems.push(self.parse_paren_elem().0);
                    }
                    init = Some(Expr::Tuple(elems, n_start));
                } else if !has_brackets
                    && dims.is_empty()
                    && matches!(first, Expr::SeqDisplay(_, _))
                {
                    init = Some(Expr::Paren(Box::new(first), n_start));
                } else {
                    init = Some(first);
                }
            }
            self.expect(&TokenKind::RParen, "')' expected in new expression");
        } else if self.eat(&TokenKind::LBracket) {
            let mut elems = Vec::new();
            while !self.at(&TokenKind::RBracket) && !self.at_eof() {
                elems.push(self.parse_expr());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket, "']' expected in array elements");
            init = Some(Expr::SeqDisplay(elems, n_start));
        }
        let n_end = self.current().span;
        NewParts {
            attrs,
            ty,
            ctor,
            dims,
            init,
            span: n_start.merge(n_end),
        }
    }

    fn parse_set_display(&mut self, is_iset: bool) -> Expr {
        let start = self.advance().span; // {
        let mut elems = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() {
            elems.push(self.parse_expr());
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}' expected in set display");
        Expr::SetDisplay {
            is_iset,
            elems,
            span: start.merge(end),
        }
    }

    fn parse_set_or_comprehension(&mut self, is_iset: bool) -> Expr {
        let start = self.advance().span; // set | iset
        if self.at(&TokenKind::LBrace) {
            let mut disp = self.parse_set_display(is_iset);
            if let Expr::SetDisplay { span, .. } = &mut disp {
                *span = start.merge(*span);
            }
            return disp;
        }
        let mut attrs = self.parse_attributes();
        let binders = self.parse_bound_var_list(true);
        attrs.extend(self.parse_attributes());
        let range = if self.eat(&TokenKind::Pipe) {
            Some(Box::new(self.parse_expr()))
        } else {
            None
        };
        let term = if self.eat(&TokenKind::ColonColon) {
            Some(Box::new(self.parse_expr()))
        } else {
            None
        };
        let end = term
            .as_ref()
            .map_or_else(|| self.current().span, |t| expr_span(t));
        Expr::SetComprehension {
            kind: if is_iset {
                CompKind::Iset
            } else {
                CompKind::Set
            },
            attrs,
            binders,
            range,
            term,
            map_val: None,
            span: start.merge(end),
        }
    }

    fn parse_multiset_expr(&mut self) -> Expr {
        let start = self.advance().span; // multiset
        if self.eat(&TokenKind::LBrace) {
            let mut elems = Vec::new();
            while !self.at(&TokenKind::RBrace) && !self.at_eof() {
                elems.push(self.parse_expr());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RBrace, "'}' expected in multiset display");
            Expr::MultisetDisplay {
                elems,
                span: start.merge(end),
            }
        } else {
            self.expect(&TokenKind::LParen, "'{' or '(' expected after 'multiset'");
            let inner = self.parse_expr();
            let end = self.expect(&TokenKind::RParen, "')' expected after multiset argument");
            Expr::Call {
                callee: Box::new(Expr::Ident(crate::ast::Ident {
                    name: "multiset".to_owned(),
                    span: start,
                })),
                type_args: Vec::new(),
                args: vec![inner],
                span: start.merge(end),
            }
        }
    }

    fn parse_map_or_comprehension(&mut self, is_imap: bool) -> Expr {
        let start = self.advance().span; // map | imap
        if self.eat(&TokenKind::LBracket) {
            let mut entries = Vec::new();
            while !self.at(&TokenKind::RBracket) && !self.at_eof() {
                let k = self.parse_expr();
                self.expect(&TokenKind::ColonEq, "':=' expected in map literal");
                let v = self.parse_expr();
                entries.push((k, v));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RBracket, "']' expected after map literal");
            return Expr::MapDisplay {
                is_imap,
                entries,
                span: start.merge(end),
            };
        }

        let mut attrs = self.parse_attributes();
        let binders = self.parse_bound_var_list(true);
        attrs.extend(self.parse_attributes());
        let range = if self.eat(&TokenKind::Pipe) {
            Some(Box::new(self.parse_expr()))
        } else {
            None
        };
        self.expect(&TokenKind::ColonColon, "'::' expected in map comprehension");
        let first = self.parse_expr();
        let (term, map_val) = if self.eat(&TokenKind::ColonEq) {
            (Some(Box::new(first)), Some(Box::new(self.parse_expr())))
        } else {
            (None, Some(Box::new(first)))
        };
        let end = map_val.as_ref().map_or(start, |e| expr_span(e));
        Expr::SetComprehension {
            kind: if is_imap {
                CompKind::Imap
            } else {
                CompKind::Map
            },
            attrs,
            binders,
            range,
            term,
            map_val,
            span: start.merge(end),
        }
    }

    fn parse_match_expr(&mut self) -> Expr {
        let start = self.advance().span; // match
        let _attrs = self.parse_attributes();
        let prev_semi = self.allow_stmt_expr_semi;
        self.allow_stmt_expr_semi = false;
        let scrutinee = self.parse_expr();
        self.allow_stmt_expr_semi = prev_semi;
        let braced = self.eat(&TokenKind::LBrace);
        let mut cases = Vec::new();
        while self.at(&TokenKind::KwCase) {
            let c_start = self.advance().span;
            let attrs = self.parse_attributes();
            let pattern = self.parse_pattern();
            self.expect(&TokenKind::FatArrow, "'=>' expected after case pattern");
            let prev_case_semi = self.allow_stmt_expr_semi;
            self.allow_stmt_expr_semi = prev_case_semi || braced;
            let body = self.parse_expr();
            self.allow_stmt_expr_semi = prev_case_semi;
            let sp = c_start.merge(expr_span(&body));
            cases.push(MatchCaseExpr {
                attrs,
                pattern,
                body,
                span: sp,
            });
        }
        let end = if braced {
            self.expect(&TokenKind::RBrace, "'}' expected after match expression")
        } else {
            cases
                .last()
                .map_or_else(|| expr_span(&scrutinee), |c| c.span)
        };
        Expr::Match {
            scrutinee: Box::new(scrutinee),
            cases,
            span: start.merge(end),
        }
    }

    fn parse_let_expr(&mut self, is_ghost: bool, start: Span) -> Expr {
        self.advance(); // var
        let mut attrs = self.parse_attributes();
        let vars = self.parse_bound_var_list(false);
        attrs.extend(self.parse_attributes());
        let (is_such_that, is_bind) = if self.eat(&TokenKind::ColonBar) {
            (true, false)
        } else if self.eat(&TokenKind::ColonEq) {
            (false, false)
        } else if self.eat(&TokenKind::ColonMinus) {
            (false, true)
        } else {
            self.expect(
                &TokenKind::ColonEq,
                "':=' or ':|' expected in let expression",
            );
            (false, false)
        };
        let prev_semi = self.allow_stmt_expr_semi;
        self.allow_stmt_expr_semi = false;
        if self.at(&TokenKind::KwExpect) {
            self.advance();
        }
        let mut rhs = vec![self.parse_expr()];
        while !is_such_that && self.eat(&TokenKind::Comma) {
            rhs.push(self.parse_expr());
        }
        self.expect(&TokenKind::Semi, "';' expected after let binding");
        self.allow_stmt_expr_semi = prev_semi;
        let body = self.parse_expr();
        let sp = start.merge(expr_span(&body));
        Expr::Let {
            attrs,
            is_ghost,
            vars,
            is_such_that,
            is_bind,
            rhs,
            body: Box::new(body),
            span: sp,
        }
    }

    fn parse_quantifier_expr(&mut self, kind: QuantKind) -> Expr {
        let start = self.advance().span; // forall | exists
        let mut attrs = self.parse_attributes();
        let binders = self.parse_bound_var_list(true);
        attrs.extend(self.parse_attributes());
        let range = if self.eat(&TokenKind::Pipe) {
            Some(Box::new(self.parse_expr()))
        } else {
            None
        };
        attrs.extend(self.parse_attributes());
        self.expect(&TokenKind::ColonColon, "'::' expected in quantifier");
        let body = self.parse_expr();
        let sp = start.merge(expr_span(&body));
        Expr::Quantifier {
            kind,
            attrs,
            binders,
            range,
            body: Box::new(body),
            span: sp,
        }
    }

    fn parse_optional_at_label(&mut self) -> Option<crate::ast::Ident> {
        if self.eat(&TokenKind::At) {
            Some(self.parse_ident_or_int("label expected after '@'"))
        } else {
            None
        }
    }

    fn parse_heap_unary_expr(&mut self, kind: HeapUnary) -> Expr {
        let start = self.advance().span;
        let at_label = self.parse_optional_at_label();
        self.expect(&TokenKind::LParen, "'(' expected");
        let prev_semi = self.allow_stmt_expr_semi;
        self.allow_stmt_expr_semi = true;
        let inner = self.parse_expr();
        self.allow_stmt_expr_semi = prev_semi;
        let end = self.expect(&TokenKind::RParen, "')' expected");
        let sp = start.merge(end);
        match kind {
            HeapUnary::Old => Expr::Old {
                at_label,
                expr: Box::new(inner),
                span: sp,
            },
            HeapUnary::Fresh => Expr::Fresh {
                at_label,
                expr: Box::new(inner),
                span: sp,
            },
        }
    }
}

fn contains_decreases_to(expr: &Expr) -> bool {
    match expr {
        Expr::Binary {
            op, left, right, ..
        } => {
            matches!(op, BinOp::DecreasesTo | BinOp::NonincreasesTo)
                || contains_decreases_to(left)
                || contains_decreases_to(right)
        }
        Expr::ChainedRel { first, ops, .. } => {
            contains_decreases_to(first)
                || ops
                    .iter()
                    .any(|(op, _)| matches!(op, BinOp::DecreasesTo | BinOp::NonincreasesTo))
        }
        Expr::Paren(inner, _) | Expr::Ghost(inner, _) | Expr::NamedArg { value: inner, .. } => {
            contains_decreases_to(inner)
        }
        _ => false,
    }
}

#[derive(Clone, Copy)]
enum HeapUnary {
    Old,
    Fresh,
}

pub(crate) struct NewParts {
    pub(crate) attrs: Vec<crate::ast::Attribute>,
    pub(crate) ty: Option<crate::ast::TypeExpr>,
    pub(crate) ctor: Option<Ident>,
    pub(crate) dims: Vec<Expr>,
    pub(crate) init: Option<Expr>,
    pub(crate) span: Span,
}

pub(crate) fn expr_span(expr: &Expr) -> Span {
    match expr {
        Expr::BoolLit(_, sp)
        | Expr::IntLit(_, sp)
        | Expr::RealLit(_, sp)
        | Expr::StringLit(_, _, sp)
        | Expr::CharLit(_, _, sp)
        | Expr::Null(sp)
        | Expr::This(sp)
        | Expr::Wildcard(sp)
        | Expr::Tuple(_, sp)
        | Expr::Ghost(_, sp)
        | Expr::Paren(_, sp)
        | Expr::SeqDisplay(_, sp)
        | Expr::SeqComprehension { span: sp, .. }
        | Expr::SetDisplay { span: sp, .. }
        | Expr::MultisetDisplay { span: sp, .. }
        | Expr::MapDisplay { span: sp, .. }
        | Expr::SetComprehension { span: sp, .. }
        | Expr::Cardinality(_, sp)
        | Expr::Unary { span: sp, .. }
        | Expr::Binary { span: sp, .. }
        | Expr::ChainedRel { span: sp, .. }
        | Expr::As { span: sp, .. }
        | Expr::Is { span: sp, .. }
        | Expr::Member { span: sp, .. }
        | Expr::MemLoc { span: sp, .. }
        | Expr::TupleIndex { span: sp, .. }
        | Expr::Call { span: sp, .. }
        | Expr::Apply { span: sp, .. }
        | Expr::Index { span: sp, .. }
        | Expr::IndexUpdate { span: sp, .. }
        | Expr::MultiIndexUpdate { span: sp, .. }
        | Expr::Slice { span: sp, .. }
        | Expr::SubseqLengths { span: sp, .. }
        | Expr::DatatypeUpdate { span: sp, .. }
        | Expr::If { span: sp, .. }
        | Expr::Let { span: sp, .. }
        | Expr::Match { span: sp, .. }
        | Expr::Quantifier { span: sp, .. }
        | Expr::Lambda { span: sp, .. }
        | Expr::Old { span: sp, .. }
        | Expr::Fresh { span: sp, .. }
        | Expr::Allocated(_, sp)
        | Expr::Unchanged { span: sp, .. }
        | Expr::StmtExpr { span: sp, .. }
        | Expr::NamedArg { span: sp, .. }
        | Expr::TypeAppliedIdent { span: sp, .. }
        | Expr::PrefixEq { span: sp, .. }
        | Expr::PrefixCall { span: sp, .. }
        | Expr::New { span: sp, .. } => *sp,
        Expr::Ident(id) => id.span,
    }
}
