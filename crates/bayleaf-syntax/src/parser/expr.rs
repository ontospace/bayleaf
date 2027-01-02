use bayleaf_core::{QuantifierSyntax, Span};

use crate::model::ast::{
    AssignRhs, Attribute, BinOp, BoundVar, CompKind, Expr, FrameExpr, Ident, MatchCaseExpr,
    QuantKind, Stmt, UnOp,
};
use crate::model::token::TokenKind;
use crate::parser::recover::{may_follow_name, starts_expr, starts_ident};
use crate::parser::spec::SpecContext;
use crate::parser::{Parser, is_ident_like, is_ident_or_int};

/// How a relational chain may continue.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ChainKind {
    Equality,
    Ascending,
    Descending,
    Disjoint,
    Illegal,
}

/// The variables, attributes, and range of a quantifier or comprehension.
pub(crate) struct QuantifierDomain {
    pub(crate) binders: Vec<BoundVar>,
    pub(crate) attrs: Vec<Attribute>,
    pub(crate) range: Option<Expr>,
}

const DOT_WHITESPACE: &str = "invalid real literal (no whitespace allowed after leading dot)";

/// Completes an expression with its last operand.
type Prefix = Box<dyn FnOnce(&mut Parser<'_>, Expr) -> Expr>;

fn stmt_expr(stmt: Stmt, expr: Expr, start: Span) -> Expr {
    let span = start.merge(expr_span(&expr));
    Expr::StmtExpr {
        stmt: Box::new(stmt),
        expr: Box::new(expr),
        span,
    }
}

impl Parser<'_> {
    /// The expression of an `@`-attribute.
    pub(crate) fn parse_at_attribute_expr(&mut self) -> Expr {
        self.parse_expr_flags(false, false, false)
    }

    pub(crate) fn at_expr(&self) -> bool {
        starts_expr(self.peek_kind(0))
    }

    /// `Expression` with the permissions of the enclosing expression.
    pub(crate) fn parse_expr(&mut self) -> Expr {
        self.parse_expr_top(true)
    }

    /// `Expression<allowLemma, allowLambda>`. `allow_lemma` permits `Lemma(); expr`, and
    /// `allow_lambda` permits a lambda expression without parentheses.
    pub(crate) fn parse_expr_with(&mut self, allow_lemma: bool, allow_lambda: bool) -> Expr {
        self.parse_expr_flags(allow_lemma, allow_lambda, true)
    }

    fn parse_expr_flags(&mut self, lemma: bool, lambda: bool, bitwise: bool) -> Expr {
        self.with_expr_flags(lemma, lambda, bitwise, Self::parse_expr)
    }

    fn with_expr_flags<T>(
        &mut self,
        lemma: bool,
        lambda: bool,
        bitwise: bool,
        parse: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let saved = (
            self.allow_stmt_expr_semi,
            self.allow_unparen_lambda,
            self.allow_pipe_binop,
        );
        self.allow_stmt_expr_semi = lemma;
        self.allow_unparen_lambda = lambda;
        self.allow_pipe_binop = bitwise;
        let res = parse(self);
        (
            self.allow_stmt_expr_semi,
            self.allow_unparen_lambda,
            self.allow_pipe_binop,
        ) = saved;
        res
    }

    fn parse_expr_top(&mut self, allow_decreases_to: bool) -> Expr {
        if !self.enter_depth() {
            return Expr::Wildcard(self.la_span());
        }
        if self.at(&TokenKind::KwNew) {
            let sp = self.advance().span;
            self.sem_err(
                sp,
                "Calls with side-effects such as constructors are not allowed in expressions.",
            );
        }
        let mut expr = self.parse_equiv_expr();
        if allow_decreases_to
            && let Some(op) = self.peek_decreases_to()
            && matches!(self.peek_kind(1), TokenKind::KwTo)
        {
            let token = self.advance().span;
            self.advance();
            let right = self.parse_equiv_expr();
            expr = self.binary(op, token, expr, right);
        }
        if self.allow_stmt_expr_semi && self.at(&TokenKind::Semi) && is_call(&expr) {
            self.advance();
            let stmt_span = expr_span(&expr);
            let rest = self.parse_expr_flags(true, self.allow_unparen_lambda, true);
            let span = stmt_span.merge(expr_span(&rest));
            self.report_like(span, &rest);
            expr = Expr::StmtExpr {
                stmt: Box::new(Stmt::CallOrExpr {
                    expr,
                    by_block: None,
                    span: stmt_span,
                }),
                expr: Box::new(rest),
                span,
            };
        }
        self.leave_depth();
        expr
    }

    /// `[ Expression { "," Expression } ]`
    pub(crate) fn parse_optional_exprs(&mut self) -> Vec<Expr> {
        if !self.at_expr() {
            return Vec::new();
        }
        let mut exprs = vec![self.parse_expr_with(true, true)];
        while self.eat(&TokenKind::Comma) {
            exprs.push(self.parse_expr_with(true, true));
        }
        exprs
    }

    /// `[ ActualBinding { "," ActualBinding } ]`
    pub(crate) fn parse_optional_args(&mut self) -> Vec<Expr> {
        if !self.at_expr() {
            return Vec::new();
        }
        let mut args = vec![self.parse_actual_binding(true)];
        while self.eat(&TokenKind::Comma) {
            args.push(self.parse_actual_binding(true));
        }
        args
    }

    /// `[ name ":=" ] Expression`
    fn parse_actual_binding(&mut self, allow_decreases_to: bool) -> Expr {
        let name = if is_ident_or_int(self.peek_kind(0))
            && matches!(self.peek_kind(1), TokenKind::ColonEq)
        {
            let name = self.parse_declared_ident_or_int();
            self.advance();
            Some(name)
        } else {
            None
        };
        let value =
            self.with_expr_flags(true, true, true, |p| p.parse_expr_top(allow_decreases_to));
        match name {
            Some(name) => {
                let span = name.span.merge(expr_span(&value));
                Expr::NamedArg {
                    name,
                    value: Box::new(value),
                    span,
                }
            }
            None => value,
        }
    }

    fn parse_equiv_expr(&mut self) -> Expr {
        let mut left = self.parse_implies_explies_expr();
        while self.eat(&TokenKind::Equiv) {
            let token = self.prev_span();
            let right = self.parse_implies_explies_expr();
            left = self.binary(BinOp::Equiv, token, left, right);
        }
        left
    }

    fn parse_implies_explies_expr(&mut self) -> Expr {
        let mut acc = self.parse_logical_expr();
        if self.eat(&TokenKind::Implies) {
            let token = self.prev_span();
            let right = self.parse_implies_expr();
            return self.binary(BinOp::Implies, token, acc, right);
        }
        if !self.at(&TokenKind::Explies) {
            return acc;
        }
        while self.eat(&TokenKind::Explies) {
            let token = self.prev_span();
            let right = self.parse_logical_expr();
            acc = self.binary(BinOp::Explies, token, acc, right);
        }
        if self.at(&TokenKind::Implies) {
            let sp = self.advance().span;
            self.report_ambiguous_implies(sp);
            // The rest of the chain is skipped without more reports.
            self.parse_logical_expr();
            while self.eat(&TokenKind::Implies) || self.eat(&TokenKind::Explies) {
                self.parse_logical_expr();
            }
        }
        acc
    }

    /// The right-associative operand of `==>`.
    fn parse_implies_expr(&mut self) -> Expr {
        let saved_chain = self.chain;
        let mut lefts = Vec::new();
        let mut last = self.parse_logical_expr();
        loop {
            if self.at(&TokenKind::Explies) {
                let sp = self.advance().span;
                self.report_ambiguous_implies(sp);
                self.identify_last("p_ambiguous_implies_2");
            } else if !self.eat(&TokenKind::Implies) {
                break;
            }
            let token = self.prev_span();
            if !self.enter_chain() {
                break;
            }
            lefts.push((last, token));
            last = self.parse_logical_expr();
        }
        self.chain = saved_chain;
        (lefts.into_iter().rev()).fold(last, |right, (left, token)| {
            self.binary(BinOp::Implies, token, left, right)
        })
    }

    fn report_ambiguous_implies(&mut self, sp: Span) {
        self.sem_err(
            sp,
            "Ambiguous use of ==> and <==. Use parentheses to disambiguate.",
        );
    }

    fn parse_logical_expr(&mut self) -> Expr {
        // Leading-bullet `&&` / `||` expressions (e.g. `ensures && a && b`).
        let mut first_op = if self.eat(&TokenKind::AndAnd) {
            Some(BinOp::And)
        } else if self.eat(&TokenKind::OrOr) {
            Some(BinOp::Or)
        } else {
            None
        };

        let mut acc = self.parse_relational_expr();
        loop {
            let op = match self.peek_kind(0) {
                TokenKind::AndAnd => BinOp::And,
                TokenKind::OrOr => BinOp::Or,
                _ => break,
            };
            let op_span = self.advance().span;
            let expected = *first_op.get_or_insert(op);
            if expected != op {
                self.sem_err(
                    op_span,
                    "Ambiguous use of && and ||. Use parentheses to disambiguate.",
                );
            }
            let right = self.parse_relational_expr();
            acc = self.binary(expected, op_span, acc, right);
        }
        acc
    }

    fn parse_relational_expr(&mut self) -> Expr {
        let start = self.la_span();
        let first = self.parse_shift_expr();
        let Some((token, op, k)) = self.parse_rel_op() else {
            // Dafny sets the center token here. A quantified operand below
            // this production retains its full range. Parentheses start
            // another expression and hence another relational expression.
            if let Expr::Quantifier { span, .. } | Expr::SetComprehension { span, .. } = &first {
                self.reported_tokens.record_range(*span, start);
            }
            return first;
        };
        let rhs = self.parse_shift_expr();
        let mut chain = vec![(token, op, k, rhs)];
        let mut kind = match op {
            BinOp::Eq | BinOp::Neq => ChainKind::Equality,
            BinOp::Lt | BinOp::Le => ChainKind::Ascending,
            BinOp::Gt | BinOp::Ge => ChainKind::Descending,
            BinOp::Disjoint => ChainKind::Disjoint,
            _ => ChainKind::Illegal,
        };
        let mut has_seen_neq = op == BinOp::Neq;
        while let Some((op_span, op, k)) = self.parse_rel_op() {
            kind = self.check_chain_op(op_span, op, kind, &mut has_seen_neq);
            let rhs = self.parse_shift_expr();
            chain.push((op_span, op, k, rhs));
        }
        self.build_relational_chain(first, chain)
    }

    /// Report `op` if it may not continue a chain of `kind`; return the kind of the longer chain.
    fn check_chain_op(
        &mut self,
        op_span: Span,
        op: BinOp,
        kind: ChainKind,
        has_seen_neq: &mut bool,
    ) -> ChainKind {
        let continues_equality = matches!(
            kind,
            ChainKind::Equality | ChainKind::Ascending | ChainKind::Descending
        );
        let (is_legal, next, msg) = match op {
            BinOp::Eq => (
                continues_equality,
                kind,
                "chaining not allowed from the previous operator",
            ),
            BinOp::Neq if std::mem::replace(has_seen_neq, true) => {
                (false, kind, "a chain cannot have more than one != operator")
            }
            BinOp::Neq => (
                continues_equality,
                kind,
                "this operator cannot continue this chain",
            ),
            BinOp::Lt | BinOp::Le => (
                matches!(kind, ChainKind::Equality | ChainKind::Ascending),
                ChainKind::Ascending,
                "this operator chain cannot continue with an ascending operator",
            ),
            BinOp::Gt | BinOp::Ge => (
                matches!(kind, ChainKind::Equality | ChainKind::Descending),
                ChainKind::Descending,
                "this operator chain cannot continue with a descending operator",
            ),
            BinOp::Disjoint => (
                kind == ChainKind::Disjoint,
                kind,
                "can only chain disjoint (!!) with itself",
            ),
            _ => (false, kind, "this operator cannot be part of a chain"),
        };
        if is_legal {
            next
        } else {
            self.sem_err(op_span, msg);
            ChainKind::Illegal
        }
    }

    /// `RelOp`: the operator with its position and the bound of `==#[k]` or `!=#[k]`.
    fn parse_rel_op(&mut self) -> Option<(Span, BinOp, Option<Expr>)> {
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
            TokenKind::Bang => {
                let sp = self.advance().span;
                if self.at(&TokenKind::Bang) {
                    let end = self.advance().span;
                    self.sem_err(
                        sp.merge(end),
                        "invalid relational operator (perhaps you intended \"!!\" with no intervening whitespace?)",
                    );
                } else {
                    self.sem_err(sp, "invalid relational operator");
                }
                return Some((sp, BinOp::Add, None));
            }
            _ => return None,
        };
        let sp = self.advance().span;
        let bound = if matches!(op, BinOp::Eq | BinOp::Neq) && self.eat(&TokenKind::Hash) {
            self.expect(&TokenKind::LBracket);
            let k = self.parse_expr_with(true, true);
            self.expect(&TokenKind::RBracket);
            Some(k)
        } else {
            None
        };
        Some((sp, op, bound))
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
            let token = self.prev_span();
            let right = self.parse_add_expr();
            acc = self.binary(op, token, acc, right);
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
            let token = self.prev_span();
            let right = self.parse_mul_expr();
            acc = self.binary(op, token, acc, right);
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
            let token = self.prev_span();
            let right = self.parse_bit_expr();
            acc = self.binary(op, token, acc, right);
        }
        acc
    }

    fn peek_bit_op(&self) -> Option<BinOp> {
        match self.peek_kind(0) {
            TokenKind::Amp => Some(BinOp::BitAnd),
            TokenKind::Pipe => Some(BinOp::BitOr),
            TokenKind::Caret => Some(BinOp::BitXor),
            _ => None,
        }
    }

    fn parse_bit_expr(&mut self) -> Expr {
        let mut acc = self.parse_as_is_expr();
        if !self.allow_pipe_binop {
            return acc;
        }
        let mut prev_op = None;
        let mut is_ambiguous = false;
        while let Some(op) = self.peek_bit_op() {
            let op_span = self.advance().span;
            if prev_op.is_some_and(|p| p != op) && !is_ambiguous {
                is_ambiguous = true;
                self.sem_err(
                    op_span,
                    "Ambiguous use of &, |, ^. Use parentheses to disambiguate.",
                );
            }
            prev_op = Some(op);
            let right = self.parse_as_is_expr();
            acc = self.binary(op, op_span, acc, right);
        }
        acc
    }

    fn parse_as_is_expr(&mut self) -> Expr {
        let mut expr = self.parse_unary_expr();
        loop {
            let is_cast = self.at(&TokenKind::KwAs);
            if !is_cast && !self.at(&TokenKind::KwIs) {
                break;
            }
            self.advance();
            let op_span = self.prev_span();
            let ty = self.parse_cast_type();
            let span = expr_span(&expr).merge(self.prev_span());
            self.reported_tokens.record(span, op_span);
            let expr_box = Box::new(expr);
            expr = if is_cast {
                Expr::As {
                    expr: expr_box,
                    ty,
                    op_span,
                    span,
                }
            } else {
                Expr::Is {
                    expr: expr_box,
                    ty,
                    op_span,
                    span,
                }
            };
        }
        expr
    }

    /// Reports `text` where a message about `expr`, which gives it its value, is.
    fn report_like(&mut self, text: Span, expr: &Expr) {
        self.reported_tokens.record_like(text, expr_span(expr));
    }

    /// Reports `(x)` at its parenthesis, for an invariant, a line of a calculation or a frame.
    pub(super) fn report_at_parenthesis(&mut self, expr: &Expr) {
        if let Expr::Paren(_, span) = expr {
            let open = Span::new(span.file, span.start, span.start + 1);
            self.reported_tokens.record_range(*span, open);
        }
    }

    /// A binary node spanning both operands.
    fn binary(&mut self, op: BinOp, token: Span, left: Expr, right: Expr) -> Expr {
        let span = expr_span(&left).merge(expr_span(&right));
        self.reported_tokens.record(span, token);
        Expr::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
            span,
        }
    }

    /// A comparison, or a chain of them. Dafny reports the whole chain at its first operator.
    fn build_relational_chain(
        &mut self,
        first: Expr,
        mut chain: Vec<(Span, BinOp, Option<Expr>, Expr)>,
    ) -> Expr {
        if chain.iter().all(|(_, _, bound, _)| bound.is_none()) {
            if chain.len() == 1 {
                let (token, op, _, rhs) = chain.remove(0);
                return self.binary(op, token, first, rhs);
            }
            // The operands lose their parentheses before the chain becomes a conjunction.
            let mut span = expr_span(&first);
            let mut left = expr_span(without_parens(&first));
            for (token, _, _, rhs) in &chain {
                let right = expr_span(without_parens(rhs));
                self.reported_tokens.record(left.merge(right), *token);
                left = right;
                span = span.merge(expr_span(rhs));
            }
            if let Some((token, ..)) = chain.first() {
                self.reported_tokens.record(span, *token);
            }
            return Expr::ChainedRel {
                span,
                first: Box::new(first),
                ops: (chain.into_iter())
                    .map(|(_, op, _, rhs)| (op, rhs))
                    .collect(),
            };
        }
        // `==#[k]` has its own node, so such a chain becomes a conjunction.
        let mut left = first;
        let mut conjunction: Option<Expr> = None;
        for (token, op, bound, rhs) in chain {
            let right = rhs.clone();
            let clause = match bound {
                Some(k) => {
                    let span = expr_span(&left).merge(expr_span(&right));
                    self.reported_tokens.record(span, token);
                    Expr::PrefixEq {
                        is_neq: op == BinOp::Neq,
                        k: Box::new(k),
                        left: Box::new(left),
                        right: Box::new(right),
                        span,
                    }
                }
                None => self.binary(op, token, left, right),
            };
            conjunction = Some(match conjunction {
                Some(acc) => self.binary(BinOp::And, token, acc, clause),
                None => clause,
            });
            left = rhs;
        }
        conjunction.unwrap_or(left)
    }

    fn apply(&mut self, callee: Expr, open: Span, args: Vec<Expr>) -> Expr {
        let span = expr_span(&callee).merge(self.prev_span());
        self.reported_tokens.record(span, open);
        match callee {
            Expr::Member {
                receiver,
                member,
                type_args,
                span: name_span,
            } => Expr::Call {
                at_label: None,
                callee: Box::new(Expr::Member {
                    receiver,
                    member,
                    type_args: Vec::new(),
                    span: name_span,
                }),
                type_args,
                args,
                open,
                span,
            },
            Expr::TypeAppliedIdent {
                ident, type_args, ..
            } => Expr::Call {
                at_label: None,
                callee: Box::new(Expr::Ident(ident)),
                type_args,
                args,
                open,
                span,
            },
            other => Expr::Apply {
                callee: Box::new(other),
                args,
                open,
                span,
            },
        }
    }

    pub(crate) fn parse_unary_expr(&mut self) -> Expr {
        let saved_chain = self.chain;
        let mut ops: Vec<(Option<UnOp>, u32, Span)> = Vec::new();
        loop {
            // `!!e` lexes as one token and means `!(!e)`.
            let (op, count) = match self.peek_kind(0) {
                TokenKind::Bang => (Some(UnOp::Not), 1),
                TokenKind::Minus => (Some(UnOp::Neg), 1),
                TokenKind::BangBang => (Some(UnOp::Not), 2),
                TokenKind::Tilde => (None, 1),
                _ => break,
            };
            let start = self.advance().span;
            if !self.enter_chain() {
                self.chain = saved_chain;
                return Expr::Wildcard(start);
            }
            ops.push((op, count, start));
        }
        let mut expr = self.parse_primary_expr();
        self.chain = saved_chain;
        for (op, count, start) in ops.into_iter().rev() {
            if let Some(op) = op {
                for offset in (0..count).rev() {
                    // A prefix `!!` represents two separate unary operators.
                    let token = if count == 1 {
                        start
                    } else {
                        let at = start.start + offset;
                        Span::new(start.file, at, at + 1)
                    };
                    let span = token.merge(expr_span(&expr));
                    self.reported_tokens.record_range(span, token);
                    expr = Expr::Unary {
                        op,
                        expr: Box::new(expr),
                        span,
                    };
                }
            } else {
                let span = start.merge(expr_span(&expr));
                expr = Expr::Approximate(Box::new(expr), span);
            }
        }
        expr
    }

    /// A run of prefixes and the expression that they apply to. This is a loop, because the body
    /// of a function can start with hundreds of `var` and `assert`.
    fn parse_prefixed_expr(&mut self, first: Prefix) -> Expr {
        let saved_chain = self.chain;
        let mut prefixes = vec![first];
        while self.enter_chain()
            && let Some(prefix) = self.try_parse_prefix()
        {
            prefixes.push(prefix);
        }
        let mut expr = if self.at_eof() && self.last_syn_err == Some(self.pos) {
            Expr::Wildcard(self.la_span())
        } else {
            self.parse_expr()
        };
        self.chain = saved_chain;
        while let Some(finish) = prefixes.pop() {
            expr = finish(self, expr);
        }
        expr
    }

    /// Everything of an `if`, a let or a statement expression except its last operand.
    fn try_parse_prefix(&mut self) -> Option<Prefix> {
        let prefix = match self.peek_kind(0) {
            TokenKind::KwIf => self.parse_if_prefix(),
            TokenKind::KwGhost | TokenKind::KwVar => self.parse_let_prefix(),
            TokenKind::ColonMinus => self.parse_let_or_fail_without_lhs(),
            TokenKind::KwAssert => self.parse_stmt_prefix(Self::parse_assert_stmt),
            TokenKind::KwAssume => self.parse_stmt_prefix(Self::parse_assume_stmt),
            TokenKind::KwExpect => self.parse_stmt_prefix(Self::parse_expect_stmt),
            TokenKind::KwCalc => self.parse_stmt_prefix(Self::parse_calc_stmt),
            TokenKind::KwReveal if !self.at_lambda() => {
                self.parse_stmt_prefix(Self::parse_reveal_or_hide_stmt)
            }
            TokenKind::Ident(s) if s == "hide" && !self.at_lambda() => {
                self.parse_stmt_prefix(Self::parse_reveal_or_hide_stmt)
            }
            _ => return None,
        };
        Some(prefix)
    }

    fn parse_primary_expr(&mut self) -> Expr {
        if let Some(prefix) = self.try_parse_prefix() {
            return self.parse_prefixed_expr(prefix);
        }
        let next = self.peek_kind(1);
        match self.peek_kind(0) {
            TokenKind::KwMap | TokenKind::KwImap if *next == TokenKind::LBracket => {
                let expr = self.parse_map_display();
                self.parse_suffixes(expr)
            }
            TokenKind::LBrace | TokenKind::KwMultiset => {
                let expr = self.parse_set_display();
                self.parse_suffixes(expr)
            }
            TokenKind::KwIset if *next == TokenKind::LBrace => {
                let expr = self.parse_set_display();
                self.parse_suffixes(expr)
            }
            _ if self.at_lambda() => self.parse_lambda(),
            TokenKind::KwMatch => self.parse_match_expr(),
            TokenKind::KwForall | TokenKind::KwExists => self.parse_quantifier_expr(),
            TokenKind::KwSet | TokenKind::KwIset => self.parse_set_comprehension(),
            TokenKind::KwMap | TokenKind::KwImap => self.parse_map_comprehension(),
            TokenKind::KwSeq | TokenKind::LBracket => {
                let expr = self.parse_seq_display();
                self.parse_suffixes(expr)
            }
            kind if starts_ident(kind) => {
                let expr = self.parse_name_segment();
                self.parse_suffixes(expr)
            }
            _ => {
                if let Some(expr) = self.try_parse_const_atom() {
                    self.parse_suffixes(expr)
                } else {
                    self.invalid("UnaryExpression");
                    Expr::Wildcard(self.la_span())
                }
            }
        }
    }

    fn at_suffix(&self) -> bool {
        match self.peek_kind(0) {
            TokenKind::Dot | TokenKind::LBracket | TokenKind::LParen => true,
            TokenKind::Backtick => self.opts.referrers,
            _ => false,
        }
    }

    fn parse_suffixes(&mut self, mut expr: Expr) -> Expr {
        while self.at_suffix() {
            expr = self.parse_suffix(expr);
        }
        expr
    }

    /// `Lhs`: the target of an assignment, or a call. Unlike an expression, it has no
    /// operators, and a literal, `this`, or parenthesized expression needs a suffix.
    pub(crate) fn parse_lhs(&mut self) -> Expr {
        let mut expr = if starts_ident(self.peek_kind(0)) {
            self.parse_name_segment()
        } else if let Some(atom) = self.try_parse_const_atom() {
            if self.at_suffix() || self.at(&TokenKind::Backtick) {
                self.parse_suffix(atom)
            } else {
                self.invalid("Suffix");
                atom
            }
        } else {
            self.invalid("Lhs");
            return Expr::Wildcard(self.la_span());
        };
        while self.at_suffix() || self.at(&TokenKind::Backtick) {
            expr = self.parse_suffix(expr);
        }
        expr
    }

    /// `LiteralExpression`
    pub(crate) fn try_parse_literal(&mut self) -> Option<Expr> {
        let start = self.la_span();
        let expr = match self.peek_kind(0).clone() {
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
            TokenKind::IntLit(digits) => {
                self.advance();
                if self.at(&TokenKind::Dot) && !digits.starts_with("0x") {
                    let dot = self.advance().span;
                    let span = start.merge(dot);
                    if start.end != dot.start {
                        self.sem_err(
                            span,
                            "invalid real literal (no whitespace allowed before trailing dot)",
                        );
                    }
                    Expr::RealLit(format!("{digits}."), span)
                } else {
                    Expr::IntLit(digits, start)
                }
            }
            TokenKind::RealLit(s) => {
                self.advance();
                Expr::RealLit(s, start)
            }
            TokenKind::Dot => {
                self.advance();
                let (TokenKind::IntLit(digits) | TokenKind::RealLit(digits)) =
                    self.peek_kind(0).clone()
                else {
                    // Dafny then reads the dot itself as the digits.
                    self.invalid("Dec");
                    self.sem_err(start, DOT_WHITESPACE);
                    self.sem_err(start, "incorrectly formatted number");
                    return Some(Expr::RealLit("0.0".to_owned(), start));
                };
                let end = self.advance().span;
                let span = start.merge(end);
                if start.end != end.start {
                    self.sem_err(span, DOT_WHITESPACE);
                }
                Expr::RealLit(format!("0.{digits}"), span)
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
                    self.sem_err(start, "too many characters in character literal");
                }
                Expr::CharLit(s, unit, start)
            }
            _ => return None,
        };
        Some(expr)
    }

    /// `ConstAtomExpression`
    fn try_parse_const_atom(&mut self) -> Option<Expr> {
        if let Some(literal) = self.try_parse_literal() {
            return Some(literal);
        }
        let start = self.la_span();
        let expr = match self.peek_kind(0) {
            TokenKind::Pipe => {
                self.advance();
                let inner = self.parse_expr_flags(true, true, false);
                let end = self.expect(&TokenKind::Pipe);
                Expr::Cardinality(Box::new(inner), start.merge(end))
            }
            TokenKind::KwOld | TokenKind::KwFresh | TokenKind::KwAllocated => {
                self.parse_heap_unary_expr()
            }
            TokenKind::KwUnchanged => {
                self.advance();
                let at_label = self.parse_optional_at_label();
                self.expect(&TokenKind::LParen);
                let mut frames = vec![self.parse_frame(false, false)];
                while self.eat(&TokenKind::Comma) {
                    frames.push(self.parse_frame(false, false));
                }
                let end = self.expect(&TokenKind::RParen);
                Expr::Unchanged {
                    at_label,
                    frames,
                    span: start.merge(end),
                }
            }
            TokenKind::KwAssigned => {
                self.advance();
                let open = self.expect(&TokenKind::LParen);
                let arg = self.parse_name_segment();
                let end = self.expect(&TokenKind::RParen);
                Expr::Apply {
                    callee: Box::new(Expr::Ident(Ident {
                        name: "assigned".to_owned(),
                        span: start,
                    })),
                    args: vec![arg],
                    open,
                    span: start.merge(end),
                }
            }
            TokenKind::Backtick => {
                if !self.opts.referrers {
                    self.sem_err(
                        start,
                        "To use field location expressions, you need --referrers",
                    );
                }
                self.parse_field_location(None, start)
            }
            TokenKind::LParen => self.parse_parens_expr(),
            _ => return None,
        };
        Some(expr)
    }

    /// `old`, `fresh`, or `allocated`, applied to an expression.
    fn parse_heap_unary_expr(&mut self) -> Expr {
        let tok = self.advance();
        let at_label = if tok.kind == TokenKind::KwAllocated {
            None
        } else {
            self.parse_optional_at_label()
        };
        self.expect(&TokenKind::LParen);
        let expr = Box::new(self.parse_expr_with(true, true));
        let end = self.expect(&TokenKind::RParen);
        let span = tok.span.merge(end);
        match tok.kind {
            TokenKind::KwOld => Expr::Old {
                at_label,
                expr,
                span,
            },
            TokenKind::KwFresh => Expr::Fresh {
                at_label,
                expr,
                span,
            },
            _ => Expr::Allocated(expr, span),
        }
    }

    fn parse_optional_at_label(&mut self) -> Option<Ident> {
        self.eat(&TokenKind::At)
            .then(|| self.parse_declared_ident_or_int())
    }

    /// `` "`" ( field | "[" indices "]" ) ``
    fn parse_field_location(&mut self, receiver: Option<Expr>, start: Span) -> Expr {
        self.advance(); // `
        let mut indices = Vec::new();
        let mut field = None;
        if self.eat(&TokenKind::LBracket) {
            indices.push(self.parse_expr_with(true, true));
            while self.eat(&TokenKind::Comma) {
                indices.push(self.parse_expr_with(true, true));
            }
            let end = self.expect(&TokenKind::RBracket);
            if !self.opts.referrers {
                self.sem_err(end, "To use array index locations, you need --referrers");
            }
        } else if is_ident_or_int(self.peek_kind(0)) || starts_ident(self.peek_kind(0)) {
            field = Some(self.parse_declared_ident_or_int());
        } else {
            self.invalid("FieldLocationBody");
        }
        Expr::MemLoc {
            receiver: receiver.map(Box::new),
            field,
            indices,
            span: start.merge(self.prev_span()),
        }
    }

    fn parse_name_segment(&mut self) -> Expr {
        let ident = self.parse_ident();
        if ident.name == "_" {
            return Expr::Wildcard(ident.span);
        }
        let start = ident.span;
        self.parse_name_tail("NameSegment", start, |type_args, span| {
            if type_args.is_empty() {
                Expr::Ident(ident)
            } else {
                Expr::TypeAppliedIdent {
                    ident,
                    type_args,
                    span,
                }
            }
        })
    }

    /// What may directly follow a name: type arguments, a prefix-predicate call, or a call at
    /// a label. `build` makes the expression for the name and its type arguments.
    fn parse_name_tail(
        &mut self,
        production: &str,
        start: Span,
        build: impl FnOnce(Vec<crate::model::ast::TypeExpr>, Span) -> Expr,
    ) -> Expr {
        if self.eat(&TokenKind::Hash) {
            let type_args = if self.at(&TokenKind::Lt) {
                self.parse_type_args()
            } else {
                Vec::new()
            };
            self.expect(&TokenKind::LBracket);
            let k = self.parse_expr_with(true, true);
            self.expect(&TokenKind::RBracket);
            let (open, args) = self.parse_call_args();
            let span = start.merge(self.prev_span());
            self.reported_tokens.record(span, open);
            return Expr::PrefixCall {
                callee: Box::new(build(Vec::new(), span)),
                type_args,
                k: Box::new(k),
                args,
                open,
                span,
            };
        }
        let has_type_args = self.looks_like_type_args();
        let type_args = if has_type_args {
            self.parse_type_args()
        } else {
            Vec::new()
        };
        let expr = build(type_args, start.merge(self.prev_span()));
        if let Expr::Member { member, span, .. } = &expr {
            self.reported_tokens.record(*span, member.span);
        }
        // An `@` that touches the name starts a call at a label; otherwise it starts an
        // attribute of the next declaration.
        if self.at(&TokenKind::At) && self.prev_span().end == self.la_span().start {
            let label = self.parse_optional_at_label();
            let (open, args) = self.parse_call_args();
            let call = self.apply(expr, open, args);
            return at_label(call, label);
        }
        if !has_type_args && !may_follow_name(self.peek_kind(0)) {
            self.invalid(production);
        }
        expr
    }

    /// `"(" [ bindings ] ")"`
    fn parse_call_args(&mut self) -> (Span, Vec<Expr>) {
        let open = self.expect(&TokenKind::LParen);
        let args = self.parse_optional_args();
        self.expect(&TokenKind::RParen);
        (open, args)
    }

    fn parse_suffix(&mut self, receiver: Expr) -> Expr {
        match self.peek_kind(0) {
            TokenKind::Dot => {
                self.advance();
                self.parse_dot_suffix(receiver)
            }
            TokenKind::LBracket => {
                let open = self.advance().span;
                let start = expr_span(&receiver);
                let expr = self.parse_bracket_suffix(receiver);
                self.reported_tokens
                    .record(start.merge(self.prev_span()), open);
                expr
            }
            TokenKind::LParen => {
                let (open, args) = self.parse_call_args();
                self.apply(receiver, open, args)
            }
            _ => {
                let start = expr_span(&receiver);
                self.parse_field_location(Some(receiver), start)
            }
        }
    }

    fn parse_dot_suffix(&mut self, receiver: Expr) -> Expr {
        let start = expr_span(&receiver);
        let member = match self.peek_kind(0).clone() {
            TokenKind::LParen => return self.parse_datatype_update(receiver),
            TokenKind::RealLit(pair) => {
                let sp = self.advance().span;
                let Some((first, second)) = pair.split_once('.').filter(|_| !pair.contains('e'))
                else {
                    self.sem_err(sp, "invalid name after a '.'");
                    return receiver;
                };
                let dot = sp.start + u32::try_from(first.len()).unwrap_or(0);
                let first_span = Span::new(sp.file, sp.start, dot);
                let second_span = Span::new(sp.file, dot + 1, sp.end);
                let span = start.merge(first_span);
                self.reported_tokens.record(span, first_span);
                let inner = Expr::TupleIndex {
                    receiver: Box::new(receiver),
                    index: first.to_owned(),
                    span,
                };
                return self.parse_tuple_index_tail(inner, second.to_owned(), start, second_span);
            }
            TokenKind::IntLit(index) if !index.starts_with("0x") => {
                let sp = self.advance().span;
                return self.parse_tuple_index_tail(receiver, index, start, sp);
            }
            TokenKind::KwRequires => Ident {
                name: "requires".to_owned(),
                span: self.advance().span,
            },
            TokenKind::KwReads => Ident {
                name: "reads".to_owned(),
                span: self.advance().span,
            },
            kind if starts_ident(&kind) => self.parse_ident(),
            _ => {
                self.invalid("Suffix");
                return receiver;
            }
        };
        self.parse_member_tail(receiver, member, start)
    }

    fn parse_member_tail(&mut self, receiver: Expr, member: Ident, start: Span) -> Expr {
        self.parse_name_tail("Suffix", start, |type_args, span| Expr::Member {
            receiver: Box::new(receiver),
            member,
            type_args,
            span,
        })
    }

    fn parse_tuple_index_tail(
        &mut self,
        receiver: Expr,
        index: String,
        start: Span,
        index_span: Span,
    ) -> Expr {
        if matches!(self.peek_kind(0), TokenKind::Hash | TokenKind::LParen)
            || self.looks_like_type_args()
        {
            let member = Ident {
                name: index,
                span: index_span,
            };
            return self.parse_member_tail(receiver, member, start);
        }
        if !may_follow_name(self.peek_kind(0)) {
            self.invalid("Suffix");
        }
        let span = start.merge(index_span);
        self.reported_tokens.record(span, index_span);
        Expr::TupleIndex {
            receiver: Box::new(receiver),
            index,
            span,
        }
    }

    /// `e.(f := v, g := w)`
    fn parse_datatype_update(&mut self, receiver: Expr) -> Expr {
        let open = self.advance().span;
        let mut updates = Vec::new();
        loop {
            let field = self.parse_declared_ident_or_int();
            self.expect(&TokenKind::ColonEq);
            updates.push((field, self.parse_expr_with(true, true)));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RParen);
        let span = expr_span(&receiver).merge(end);
        self.reported_tokens.record(span, open);
        Expr::DatatypeUpdate {
            receiver: Box::new(receiver),
            updates,
            span,
        }
    }

    /// The rest of `receiver[start..]` after the `..`.
    fn parse_slice_end(&mut self, receiver: Expr, start: Option<Expr>) -> Expr {
        let end_expr = self
            .at_expr()
            .then(|| Box::new(self.parse_expr_with(true, true)));
        let end = self.expect(&TokenKind::RBracket);
        let span = expr_span(&receiver).merge(end);
        Expr::Slice {
            receiver: Box::new(receiver),
            start: start.map(Box::new),
            end: end_expr,
            span,
        }
    }

    /// `[..]`, `[..end]`, `[start..]`, `[start..end]`, `[i := v]`, `[i, j]`, or `[a:b:c]`
    fn parse_bracket_suffix(&mut self, receiver: Expr) -> Expr {
        if self.eat(&TokenKind::DotDot) {
            return self.parse_slice_end(receiver, None);
        }
        if !self.at_expr() {
            self.invalid("Suffix");
            self.expect(&TokenKind::RBracket);
            return receiver;
        }
        let first = self.parse_expr_with(true, true);
        if self.eat(&TokenKind::DotDot) {
            return self.parse_slice_end(receiver, Some(first));
        }

        if self.eat(&TokenKind::Colon) {
            let mut lengths = vec![first];
            let has_tail = if self.at_expr() {
                lengths.push(self.parse_expr_with(true, true));
                while self.at(&TokenKind::Colon)
                    && !matches!(self.peek_kind(1), TokenKind::RBracket)
                {
                    self.advance();
                    lengths.push(self.parse_expr_with(true, true));
                }
                self.eat(&TokenKind::Colon)
            } else {
                true
            };
            let end = self.expect(&TokenKind::RBracket);
            let span = expr_span(&receiver).merge(end);
            return Expr::SubseqLengths {
                receiver: Box::new(receiver),
                lengths,
                has_tail,
                span,
            };
        }

        if self.eat(&TokenKind::ColonEq) {
            let val = self.parse_expr_with(true, true);
            let end = self.expect(&TokenKind::RBracket);
            let span = expr_span(&receiver).merge(end);
            return Expr::IndexUpdate {
                receiver: Box::new(receiver),
                index: Box::new(first),
                value: Box::new(val),
                span,
            };
        }

        let mut indices = vec![first];
        while self.eat(&TokenKind::Comma) {
            indices.push(self.parse_expr_with(true, true));
        }
        let end = self.expect(&TokenKind::RBracket);
        let span = expr_span(&receiver).merge(end);
        Expr::Index {
            receiver: Box::new(receiver),
            indices,
            span,
        }
    }

    /// Dafny's `IsLambda`: decide by lookahead alone.
    fn at_lambda(&self) -> bool {
        if !self.allow_unparen_lambda {
            return false;
        }
        let mut i = 1;
        if self.at(&TokenKind::LParen) {
            while *self.peek_kind(i) != TokenKind::RParen {
                if i > 1 {
                    if *self.peek_kind(i) != TokenKind::Comma {
                        return false;
                    }
                    i += 1;
                }
                if !is_ident_like(self.peek_kind(i)) {
                    return false;
                }
                i += 1;
                if *self.peek_kind(i) == TokenKind::Colon {
                    return true;
                }
            }
            i += 1;
        } else if !is_ident_like(self.peek_kind(0)) {
            return false;
        }
        matches!(
            self.peek_kind(i),
            TokenKind::FatArrow | TokenKind::KwReads | TokenKind::KwRequires
        )
    }

    fn parse_lambda(&mut self) -> Expr {
        let start = self.la_span();
        let mut params = Vec::new();
        if self.eat(&TokenKind::LParen) {
            if starts_ident(self.peek_kind(0)) {
                params.push(self.parse_ident_type_optional());
                while self.eat(&TokenKind::Comma) {
                    params.push(self.parse_ident_type_optional());
                }
            }
            self.expect(&TokenKind::RParen);
        } else {
            let name = self.parse_ident();
            self.check_declared_ident(&name, true);
            params.push(BoundVar {
                attrs: Vec::new(),
                name,
                ty: None,
                domain: None,
                range: None,
                destruct_path: None,
                span: start,
            });
        }
        let specs = self.parse_spec_clauses(SpecContext::Lambda);
        self.expect(&TokenKind::FatArrow);
        let body = self.parse_expr_flags(self.allow_stmt_expr_semi, true, self.allow_pipe_binop);
        let span = start.merge(expr_span(&body));
        Expr::Lambda {
            params,
            specs,
            body: Box::new(body),
            span,
        }
    }

    fn parse_if_prefix(&mut self) -> Prefix {
        let start = self.advance().span; // if
        let (guard_vars, cond) = if self.at_binding_guard() {
            self.parse_binding_guard(true)
        } else if self.at_expr() {
            (Vec::new(), self.parse_expr_with(true, true))
        } else {
            self.invalid("IfExpression");
            (Vec::new(), Expr::Wildcard(self.la_span()))
        };
        self.expect(&TokenKind::KwThen);
        let then_branch = self.parse_expr_with(true, true);
        self.expect(&TokenKind::KwElse);
        Box::new(move |_, else_branch| {
            let span = start.merge(expr_span(&else_branch));
            Expr::If {
                guard_vars,
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Box::new(else_branch),
                span,
            }
        })
    }

    /// A statement in expression position, which is followed by the expression it guards.
    fn parse_stmt_prefix(&mut self, parse_stmt: impl FnOnce(&mut Self) -> Stmt) -> Prefix {
        let start = self.la_span();
        let stmt = parse_stmt(self);
        Box::new(move |_, expr| stmt_expr(stmt, expr, start))
    }

    /// `":-" Expression ";" Expression`
    fn parse_let_or_fail_without_lhs(&mut self) -> Prefix {
        let start = self.advance().span; // :-
        let rhs = self.parse_expr_with(false, true);
        let end = self.expect(&TokenKind::Semi);
        let stmt = Stmt::Assign {
            lhs: Vec::new(),
            op: start,
            rhs: vec![AssignRhs::BindOrReturn(rhs, start)],
            span: start.merge(end),
        };
        Box::new(move |_, expr| stmt_expr(stmt, expr, start))
    }

    fn peek_decreases_to(&self) -> Option<BinOp> {
        match self.peek_kind(0) {
            TokenKind::KwDecreases => Some(BinOp::DecreasesTo),
            TokenKind::Ident(s) if s == "nonincreases" => Some(BinOp::NonincreasesTo),
            _ => None,
        }
    }

    fn parse_parens_expr(&mut self) -> Expr {
        let start = self.advance().span; // (
        if self.eat(&TokenKind::RParen) {
            return Expr::Tuple(Vec::new(), start.merge(self.prev_span()));
        }
        // The elements, each with the position of its `ghost`.
        let mut elems: Vec<(Option<Span>, Expr)> = Vec::new();
        if self.peek_decreases_to().is_none() {
            if !self.at(&TokenKind::KwGhost) && !self.at_expr() {
                self.invalid("ParensExpression");
                return Expr::Wildcard(start);
            }
            loop {
                let is_ghost =
                    self.at(&TokenKind::KwGhost) && *self.peek_kind(1) != TokenKind::KwVar;
                let ghost = is_ghost.then(|| self.advance().span);
                elems.push((ghost, self.parse_actual_binding(false)));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        if let Some(op) = self.peek_decreases_to() {
            return self.parse_decreases_to_tail(start, op, elems);
        }

        let end = self.expect(&TokenKind::RParen);
        let span = start.merge(end);
        if let [(None, only)] = elems.as_slice() {
            if matches!(only, Expr::NamedArg { .. }) {
                self.sem_err(start, "binding not allowed in parenthesized expression");
            }
            self.report_like(span, only);
            return Expr::Paren(Box::new(only.clone()), span);
        }
        let elems = elems
            .into_iter()
            .map(|(ghost, elem)| match ghost {
                Some(ghost_span) => {
                    let span = ghost_span.merge(expr_span(&elem));
                    Expr::Ghost(Box::new(elem), span)
                }
                None => elem,
            })
            .collect();
        Expr::Tuple(elems, span)
    }

    /// `( "decreases" | "nonincreases" ) "to" [ Expression { "," Expression } ] ")"`
    fn parse_decreases_to_tail(
        &mut self,
        start: Span,
        op: BinOp,
        old: Vec<(Option<Span>, Expr)>,
    ) -> Expr {
        let token = self.advance().span; // decreases | nonincreases
        // Only the token `ident` counts here, not the keywords that can also be names.
        let is_to = self.at(&TokenKind::KwTo);
        if is_to || matches!(self.peek_kind(0), TokenKind::Ident(_)) {
            self.advance();
        } else {
            self.syn_err("ident expected");
        }
        if !is_to {
            self.sem_err(self.prev_span(), "expected 'to'");
        }
        let keyword = if op == BinOp::DecreasesTo {
            "decreases"
        } else {
            "nonincreases"
        };
        for (ghost, elem) in &old {
            if let Expr::NamedArg { name, .. } = elem {
                self.sem_err(
                    name.span,
                    format!("bindings are not allowed in `{keyword} to` expressions."),
                );
            } else if ghost.is_some() {
                self.sem_err(
                    expr_span(elem),
                    format!("'ghost' components are not allowed in `{keyword} to` expressions."),
                );
            }
        }
        let mut new = Vec::new();
        if self.at_expr() {
            new.push(self.parse_expr_with(false, false));
            while self.eat(&TokenKind::Comma) {
                new.push(self.parse_expr_with(false, false));
            }
        }
        let end = self.expect(&TokenKind::RParen);
        let span = start.merge(end);
        let is_plain = old.len() <= 1 && new.len() <= 1;
        let side = |mut exprs: Vec<Expr>| match exprs.len() {
            1 => exprs.remove(0),
            _ => Expr::Tuple(exprs, span),
        };
        let expr = Expr::Binary {
            op,
            left: Box::new(side(old.into_iter().map(|(_, e)| e).collect())),
            right: Box::new(side(new)),
            span,
        };
        self.reported_tokens.record(span, token);
        if is_plain {
            Expr::Paren(Box::new(expr), span)
        } else {
            expr
        }
    }

    /// The rest of `new ...` after the keyword.
    pub(crate) fn parse_new_parts(&mut self) -> NewParts {
        let assign_span = self.prev_span();
        let start = self.advance().span; // new
        let mut parts = NewParts {
            attrs: Vec::new(),
            ty: None,
            ctor: None,
            dims: Vec::new(),
            init: None,
            span: start,
            assign_span,
        };
        if self.at(&TokenKind::LBracket) {
            self.parse_new_array(&mut parts, start);
        } else if self.at_type() {
            parts.ty = Some(self.parse_new_type());
            if self.eat(&TokenKind::Dot) {
                let name = self.parse_ident_or_int();
                let type_args = if self.at(&TokenKind::Lt) {
                    self.parse_type_args()
                } else {
                    Vec::new()
                };
                parts.ctor = Some(crate::model::ast::CtorName { name, type_args });
            }
            if self.at(&TokenKind::LBracket) {
                self.parse_new_array(&mut parts, start);
            } else if self.at(&TokenKind::LParen) {
                let (_, mut args) = self.parse_call_args();
                parts.init = match args.as_slice() {
                    [Expr::SeqDisplay(..) | Expr::Tuple(..)] => {
                        Some(Expr::Paren(Box::new(args.remove(0)), start))
                    }
                    [_] => Some(args.remove(0)),
                    _ => Some(Expr::Tuple(args, start)),
                };
            }
        } else {
            self.invalid("Rhs");
        }
        parts.span = start.merge(self.prev_span());
        self.reported_tokens.record_range(parts.span, start);
        parts
    }

    /// `NewArray`: the dimensions, and an initializer or a display of the elements.
    fn parse_new_array(&mut self, parts: &mut NewParts, start: Span) {
        let dimension_start = self.advance().span; // [
        if self.at_expr() {
            parts.dims = self.parse_optional_exprs();
            self.expect(&TokenKind::RBracket);
            if self.eat(&TokenKind::LParen) {
                parts.init = Some(self.parse_expr_with(true, true));
                self.expect(&TokenKind::RParen);
                return;
            }
            if !self.at(&TokenKind::LBracket) {
                return;
            }
            let sp = self.advance().span;
            if parts.dims.len() > 1 {
                self.sem_err(
                    sp,
                    "An initializing element display is allowed only for 1-dimensional arrays",
                );
            }
        } else if self.eat(&TokenKind::RBracket) {
            self.expect(&TokenKind::LBracket);
        } else {
            self.invalid("NewArray");
            return;
        }
        let elems = self.parse_optional_exprs();
        self.expect(&TokenKind::RBracket);
        // Dafny locates the implicit dimension at the opening bracket of [].
        let origin = if parts.dims.is_empty() {
            dimension_start
        } else {
            start
        };
        parts.init = Some(Expr::SeqDisplay(elems, origin));
    }

    /// `{...}`, `iset{...}`, `multiset{...}`, or `multiset(e)`
    fn parse_set_display(&mut self) -> Expr {
        let start = self.la_span();
        let is_iset = self.eat(&TokenKind::KwIset);
        let is_multiset = !is_iset && self.eat(&TokenKind::KwMultiset);
        if is_multiset && self.at(&TokenKind::LParen) {
            let open = self.expect(&TokenKind::LParen);
            let inner = self.parse_expr_with(true, true);
            let end = self.expect(&TokenKind::RParen);
            return Expr::Call {
                at_label: None,
                callee: Box::new(Expr::Ident(Ident {
                    name: "multiset".to_owned(),
                    span: start,
                })),
                type_args: Vec::new(),
                args: vec![inner],
                open,
                span: start.merge(end),
            };
        }
        if !self.eat(&TokenKind::LBrace) {
            self.invalid("SetDisplayExpr");
            return Expr::Wildcard(start);
        }
        let elems = self.parse_optional_exprs();
        let end = self.expect(&TokenKind::RBrace);
        let span = start.merge(end);
        if is_multiset {
            Expr::MultisetDisplay { elems, span }
        } else {
            Expr::SetDisplay {
                is_iset,
                elems,
                span,
            }
        }
    }

    /// `[...]`, `seq(n, f)`, or `seq<T>(n, f)`
    fn parse_seq_display(&mut self) -> Expr {
        let start = self.la_span();
        if self.advance().kind != TokenKind::KwSeq {
            let elems = self.parse_optional_exprs();
            let end = self.expect(&TokenKind::RBracket);
            return Expr::SeqDisplay(elems, start.merge(end));
        }
        if self.at(&TokenKind::Lt) {
            let args_start = self.la_span();
            if self.parse_type_args().len() > 1 {
                self.sem_err(
                    args_start.merge(self.prev_span()),
                    "seq type expects only one type argument",
                );
            }
        }
        self.expect(&TokenKind::LParen);
        let len = self.parse_expr_with(true, true);
        self.expect(&TokenKind::Comma);
        let init = self.parse_expr_with(true, true);
        let end = self.expect(&TokenKind::RParen);
        Expr::SeqComprehension {
            len: Box::new(len),
            init: Box::new(init),
            span: start.merge(end),
        }
    }

    /// `map[...]` or `imap[...]`
    fn parse_map_display(&mut self) -> Expr {
        let start = self.la_span();
        let is_imap = self.advance().kind == TokenKind::KwImap;
        self.advance(); // [
        let mut entries = Vec::new();
        if self.at_expr() {
            loop {
                let key = self.parse_expr_with(true, true);
                self.expect(&TokenKind::ColonEq);
                entries.push((key, self.parse_expr_with(true, true)));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
        }
        let end = self.expect(&TokenKind::RBracket);
        Expr::MapDisplay {
            is_imap,
            entries,
            span: start.merge(end),
        }
    }

    fn parse_set_comprehension(&mut self) -> Expr {
        let start = self.la_span();
        let is_iset = self.advance().kind == TokenKind::KwIset;
        let domain = self.parse_quantifier_domain();
        let term = self.eat(&TokenKind::ColonColon).then(|| {
            Box::new(self.parse_expr_flags(
                self.allow_stmt_expr_semi,
                self.allow_unparen_lambda,
                self.allow_pipe_binop || is_iset,
            ))
        });
        let end = self.prev_span();
        if term.is_none() && domain.binders.len() != 1 {
            self.sem_err(
                end,
                "a set comprehension with more than one bound variable must have a term expression",
            );
        }
        Expr::SetComprehension {
            kind: if is_iset {
                CompKind::Iset
            } else {
                CompKind::Set
            },
            attrs: domain.attrs,
            binders: domain.binders,
            range: domain.range.map(Box::new),
            term,
            map_val: None,
            span: start.merge(end),
        }
    }

    fn parse_map_comprehension(&mut self) -> Expr {
        let start = self.la_span();
        let is_imap = self.advance().kind == TokenKind::KwImap;
        let domain = self.parse_full_domain();
        self.expect(&TokenKind::ColonColon);
        let first = self.parse_expr();
        let (term, value) = if self.eat(&TokenKind::ColonEq) {
            let value = self.parse_expr_flags(
                self.allow_stmt_expr_semi,
                self.allow_unparen_lambda,
                self.allow_pipe_binop || is_imap,
            );
            (Some(Box::new(first)), value)
        } else {
            (None, first)
        };
        let end = self.prev_span();
        if term.is_none() && domain.binders.len() != 1 {
            self.sem_err(
                end,
                "a map comprehension with more than one bound variable must have a term expression of the form 'Expr := Expr'",
            );
        }
        Expr::SetComprehension {
            kind: if is_imap {
                CompKind::Imap
            } else {
                CompKind::Map
            },
            attrs: domain.attrs,
            binders: domain.binders,
            range: domain.range.map(Box::new),
            term,
            map_val: Some(Box::new(value)),
            span: start.merge(end),
        }
    }

    fn parse_match_expr(&mut self) -> Expr {
        let start = self.advance().span; // match
        let scrutinee = self.parse_expr();
        let braced = self.eat(&TokenKind::LBrace);
        let mut cases = Vec::new();
        while self.at(&TokenKind::KwCase) {
            let case_start = self.advance().span;
            let attrs = self.parse_attributes();
            let pattern = self.parse_pattern();
            self.expect(&TokenKind::FatArrow);
            let body = if braced {
                self.parse_expr_flags(true, true, self.allow_pipe_binop)
            } else {
                self.parse_expr()
            };
            let span = case_start.merge(expr_span(&body));
            cases.push(MatchCaseExpr {
                attrs,
                pattern,
                body,
                span,
            });
        }
        if braced {
            self.expect(&TokenKind::RBrace);
        } else if cases.is_empty()
            && (matches!(self.peek_kind(0), TokenKind::Hash | TokenKind::ColonBar)
                || !may_follow_name(self.peek_kind(0)))
        {
            self.invalid("MatchExpression");
        }
        Expr::Match {
            scrutinee: Box::new(scrutinee),
            cases,
            span: start.merge(self.prev_span()),
        }
    }

    fn parse_let_prefix(&mut self) -> Prefix {
        let start = self.la_span();
        let is_ghost = self.eat(&TokenKind::KwGhost);
        self.expect(&TokenKind::KwVar);
        let lhs = self.parse_case_patterns();
        let mut attrs = Vec::new();
        let mut is_such_that = false;
        let mut is_bind = false;
        match self.peek_kind(0) {
            TokenKind::ColonEq => {
                self.advance();
            }
            TokenKind::ColonBar | TokenKind::LBraceColon => {
                attrs = self.parse_attributes();
                self.expect(&TokenKind::ColonBar);
                is_such_that = true;
                for sp in &lhs.pattern_spans {
                    self.sem_err(
                        *sp,
                        "LHS of let-such-that expression must be variables, not general patterns",
                    );
                }
            }
            TokenKind::ColonMinus => {
                self.advance();
                is_bind = true;
            }
            TokenKind::Eq => {
                let sp = self.advance().span;
                self.sem_err(
                    sp,
                    "a variable in a let expression should be initialized using ':=', ':-', or ':|', not '='",
                );
            }
            _ => self.invalid("LetExprWithLHS"),
        }
        let mut rhs = vec![self.parse_expr_with(false, true)];
        let mut rhs_comma = None;
        while self.at(&TokenKind::Comma) {
            let sp = self.advance().span;
            rhs_comma.get_or_insert(sp);
            rhs.push(self.parse_expr_with(false, true));
        }
        self.expect(&TokenKind::Semi);
        Box::new(move |parser, body| {
            if is_bind {
                if let Some(sp) = lhs.first_comma {
                    parser.sem_err(sp, "':-' can have at most one left-hand side");
                }
                if let Some(sp) = rhs_comma {
                    parser.sem_err(sp, "':-' must have exactly one right-hand side");
                }
            }
            let span = start.merge(expr_span(&body));
            Expr::Let {
                attrs,
                is_ghost,
                vars: lhs.vars,
                is_such_that,
                is_bind,
                rhs,
                body: Box::new(body),
                span,
            }
        })
    }

    fn parse_quantifier_expr(&mut self) -> Expr {
        let start = self.la_span();
        let is_forall = self.advance().kind == TokenKind::KwForall;
        let domain = self.parse_full_domain();
        if is_forall && !self.at(&TokenKind::ColonColon) {
            if self.at_expr()
                || matches!(self.peek_kind(0), TokenKind::KwEnsures | TokenKind::LBrace)
            {
                let stmt = self.parse_forall_ensures_and_body(start, domain);
                return self.with_expr_flags(
                    self.allow_stmt_expr_semi,
                    self.allow_unparen_lambda,
                    true,
                    |p| {
                        let expr = p.parse_expr();
                        stmt_expr(stmt, expr, start)
                    },
                );
            }
            self.invalid("QuantifierExpression");
            return Expr::Wildcard(start);
        }
        self.expect(&TokenKind::ColonColon);
        let body =
            self.parse_expr_flags(self.allow_stmt_expr_semi, self.allow_unparen_lambda, true);
        let span = start.merge(expr_span(&body));
        Expr::Quantifier {
            kind: if is_forall {
                QuantKind::Forall
            } else {
                QuantKind::Exists
            },
            attrs: domain.attrs,
            binders: domain.binders,
            range: domain.range.map(Box::new),
            body: Box::new(body),
            span,
        }
    }

    /// A `QuantifierDomain` that has all permissions, whatever encloses it.
    pub(crate) fn parse_full_domain(&mut self) -> QuantifierDomain {
        self.with_expr_flags(true, true, true, Self::parse_quantifier_domain)
    }

    /// `QuantifierDomain`: variables, each with an optional domain, attributes, and range. The
    /// range of the last variable is the range of the whole domain.
    fn parse_quantifier_domain(&mut self) -> QuantifierDomain {
        let mut binders = Vec::new();
        let mut attrs = Vec::new();
        loop {
            let mut var = self.parse_ident_type_optional();
            if self.at_from_arrow() {
                self.advance(); // <
                self.advance(); // -
                var.domain = Some(self.parse_expr_flags(
                    self.allow_stmt_expr_semi,
                    self.allow_unparen_lambda,
                    false,
                ));
            }
            attrs.extend(self.parse_attributes());
            let range = self.eat(&TokenKind::Pipe).then(|| self.parse_expr());
            var.span = var.span.merge(self.prev_span());
            let may_continue =
                range.is_none() || self.opts.quantifier_syntax == QuantifierSyntax::Version4;
            if may_continue && self.at(&TokenKind::Comma) && is_ident_like(self.peek_kind(1)) {
                self.advance();
                var.range = range;
                binders.push(var);
            } else {
                binders.push(var);
                return QuantifierDomain {
                    binders,
                    attrs,
                    range,
                };
            }
        }
    }

    /// Is `<-`, without intervening whitespace, next?
    fn at_from_arrow(&self) -> bool {
        self.at(&TokenKind::Lt)
            && matches!(self.peek_kind(1), TokenKind::Minus)
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|minus| minus.span.start == self.la_span().end)
    }
}

/// Is `expr` what Dafny calls an `ApplySuffix`, a call that may be a lemma call?
/// `multiset(e)` and `assigned(x)` are not.
fn is_call(expr: &Expr) -> bool {
    match expr {
        Expr::PrefixCall { .. } => true,
        Expr::Call { callee, .. } | Expr::Apply { callee, .. } => {
            !matches!(callee.as_ref(), Expr::Ident(id) if matches!(id.name.as_str(), "multiset" | "assigned"))
        }
        _ => false,
    }
}

/// `callee(args)`, where type arguments that were written after the callee belong to the call.
/// The call `call` evaluated with `label` as its previous state.
fn at_label(call: Expr, label: Option<Ident>) -> Expr {
    match call {
        Expr::Call {
            callee,
            type_args,
            args,
            open,
            span,
            ..
        } => Expr::Call {
            at_label: label,
            callee,
            type_args,
            args,
            open,
            span,
        },
        Expr::Apply {
            callee,
            args,
            open,
            span,
        } => Expr::Call {
            at_label: label,
            callee,
            type_args: Vec::new(),
            args,
            open,
            span,
        },
        other => other,
    }
}

pub(crate) struct NewParts {
    pub(crate) attrs: Vec<crate::model::ast::Attribute>,
    pub(crate) ty: Option<crate::model::ast::TypeExpr>,
    pub(crate) ctor: Option<crate::model::ast::CtorName>,
    pub(crate) dims: Vec<Expr>,
    pub(crate) init: Option<Expr>,
    pub(crate) span: Span,
    pub(crate) assign_span: Span,
}

impl Expr {
    /// The source text of the expression.
    #[must_use]
    pub fn span(&self) -> Span {
        expr_span(self)
    }
}

/// The token at which Dafny reports an error of `expr`. A binary expression does not keep its
/// operator, so that it has the start of its left operand.
#[must_use]
pub fn error_token(expr: &Expr) -> Span {
    match expr {
        Expr::Member { member, .. }
        | Expr::MemLoc {
            field: Some(member),
            ..
        } => member.span,
        Expr::Call { open, .. } | Expr::Apply { open, .. } | Expr::PrefixCall { open, .. } => *open,
        Expr::Index { receiver, .. } => {
            let end = expr_span(receiver).end;
            Span::new(expr_span(receiver).file, end, end + 1)
        }
        _ => expr_span(expr),
    }
}

/// The location of an item of a `reads` or `modifies` clause.
#[must_use]
pub fn frame_span(frame: &FrameExpr) -> Span {
    match frame {
        FrameExpr::Star(span) | FrameExpr::StarStar(span) => *span,
        FrameExpr::Backtick(name) => name.span,
        FrameExpr::Expr(expr) => expr_span(expr),
    }
}

fn without_parens(mut expr: &Expr) -> &Expr {
    while let Expr::Paren(inner, _) = expr {
        expr = inner;
    }
    expr
}

#[must_use]
pub fn expr_span(expr: &Expr) -> Span {
    match expr {
        Expr::BoolLit(_, sp)
        | Expr::IntLit(_, sp)
        | Expr::RealLit(_, sp)
        | Expr::Approximate(_, sp)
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
