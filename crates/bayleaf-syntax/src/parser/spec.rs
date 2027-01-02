//! Specification clauses. Each kind of declaration or statement permits its own clauses;
//! any other clause ends the list, so that the enclosing production reports it.

use bayleaf_core::Span;

use crate::model::ast::{DecreasesItem, Expr, FrameExpr, SpecClause};
use crate::model::token::{Token, TokenKind};
use crate::parser::Parser;
use crate::parser::expr::expr_span;
use crate::parser::recover::starts_top_decl;

/// What a specification belongs to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpecContext {
    Method {
        is_ghost: bool,
        is_constructor: bool,
    },
    Function,
    ExtremePredicate,
    Iterator,
    Loop,
    OpaqueBlock,
    ForallStmt,
    Lambda,
}

impl SpecContext {
    fn permits(self, kind: &TokenKind) -> bool {
        match kind {
            TokenKind::KwRequires => matches!(
                self,
                Self::Method { .. }
                    | Self::Function
                    | Self::ExtremePredicate
                    | Self::Iterator
                    | Self::Lambda
            ),
            TokenKind::KwEnsures => !matches!(self, Self::Loop | Self::Lambda),
            TokenKind::KwReads => matches!(
                self,
                Self::Method { .. }
                    | Self::Function
                    | Self::ExtremePredicate
                    | Self::Iterator
                    | Self::Lambda
            ),
            TokenKind::KwModifies => matches!(
                self,
                Self::Method { .. } | Self::Iterator | Self::Loop | Self::OpaqueBlock
            ),
            TokenKind::KwDecreases => {
                !matches!(self, Self::OpaqueBlock | Self::ForallStmt | Self::Lambda)
            }
            TokenKind::KwInvariant => self == Self::Loop,
            TokenKind::KwYield => self == Self::Iterator,
            _ => false,
        }
    }

    /// The production that skips unexpected tokens in front of the first clause, if any.
    const fn sync_production(self) -> Option<&'static str> {
        match self {
            Self::Method { .. } => Some("MethodSpec"),
            Self::Function | Self::ExtremePredicate => Some("FunctionSpec"),
            Self::Iterator => Some("IteratorSpec"),
            Self::Loop | Self::OpaqueBlock | Self::ForallStmt | Self::Lambda => None,
        }
    }

    /// May the expression of a clause be a lambda expression without parentheses?
    const fn allows_lambda(self) -> bool {
        matches!(self, Self::Loop | Self::ForallStmt)
    }

    fn allows_reads_star(self) -> bool {
        self != Self::Iterator
    }

    const fn allows_decreases_star(self) -> bool {
        matches!(
            self,
            Self::Loop
                | Self::Method {
                    is_ghost: false,
                    ..
                }
        )
    }
}

fn first_star(frames: &[FrameExpr]) -> Option<Span> {
    frames.iter().find_map(|frame| match frame {
        FrameExpr::Star(span) | FrameExpr::StarStar(span) => Some(*span),
        FrameExpr::Backtick(_) | FrameExpr::Expr(_) => None,
    })
}

/// The token that has the position of `expr` for Dafny: the operator, the name after a dot, or
/// the bracket of an argument list. The other expressions have the position of their start.
pub(crate) fn expr_origin(tokens: &[Token], expr: &Expr) -> Span {
    let after = |inner: &Expr| (expr_span(inner).end, None);
    let bracket = |inner: &Expr, kind| (expr_span(inner).end, Some(kind));
    let (end, kind) = match expr {
        Expr::Binary { left, right, .. } => {
            let (left, right) = (expr_span(left), expr_span(right));
            (left.end.min(right.end), None)
        }
        Expr::ChainedRel { first, .. } => after(first),
        Expr::Member { member, .. } => return member.span,
        Expr::Is { op_span, .. } | Expr::As { op_span, .. } => return *op_span,
        Expr::TupleIndex { receiver, .. } => (expr_span(receiver).end + 1, None),
        Expr::Call {
            callee, type_args, ..
        } => match (type_args.last(), &**callee) {
            (Some(ty), _) => (ty.span().end, Some(TokenKind::LParen)),
            (None, Expr::Member { member, .. }) => (member.span.end, Some(TokenKind::LParen)),
            (None, callee) => bracket(callee, TokenKind::LParen),
        },
        Expr::Apply { callee, .. } => bracket(callee, TokenKind::LParen),
        Expr::Index { receiver, .. }
        | Expr::IndexUpdate { receiver, .. }
        | Expr::MultiIndexUpdate { receiver, .. }
        | Expr::Slice { receiver, .. } => bracket(receiver, TokenKind::LBracket),
        _ => (expr_span(expr).start, None),
    };
    let first = tokens.partition_point(|token| token.span.start < end);
    (tokens.iter().skip(first))
        .find(|token| kind.as_ref().is_none_or(|kind| token.kind == *kind))
        .map_or_else(|| expr_span(expr), |token| token.span)
}

impl Parser<'_> {
    #[allow(clippy::too_many_lines)]
    pub(crate) fn parse_spec_clauses(&mut self, ctx: SpecContext) -> Vec<SpecClause> {
        if let Some(production) = ctx.sync_production() {
            self.sync(production, |k| {
                ctx.permits(k)
                    || starts_top_decl(k)
                    || matches!(k, TokenKind::LBrace | TokenKind::RBrace)
            });
        }
        let allow_lambda = ctx.allows_lambda();
        let mut specs = Vec::new();
        // Dafny looks for a `*` that is not alone in all clauses of a kind together.
        let mut reads_star = None;
        let mut has_reads = false;
        let mut has_decreases_star = false;
        let mut has_decreases = false;
        while ctx.permits(self.peek_kind(0)) {
            let start = self.la_span();
            let is_yield = self.eat(&TokenKind::KwYield);
            if is_yield
                && !matches!(
                    self.peek_kind(0),
                    TokenKind::KwRequires | TokenKind::KwEnsures
                )
            {
                self.invalid("IteratorSpec");
                continue;
            }
            let keyword = self.advance().kind;
            if ctx == SpecContext::Lambda && keyword == TokenKind::KwRequires {
                let expr = self.parse_expr_with(true, false);
                specs.push(SpecClause::Requires {
                    attrs: Vec::new(),
                    is_free: false,
                    is_yield: false,
                    label: None,
                    expr,
                    span: start.merge(self.prev_span()),
                });
                continue;
            }
            let attrs = self.parse_attributes();
            match keyword {
                TokenKind::KwRequires => {
                    let label = if is_yield {
                        None
                    } else {
                        self.try_parse_colon_label()
                    };
                    let expr = self.parse_expr_with(false, allow_lambda);
                    specs.push(SpecClause::Requires {
                        attrs,
                        is_free: false,
                        is_yield,
                        label,
                        expr,
                        span: self.end_spec_clause(start),
                    });
                }
                TokenKind::KwEnsures => {
                    let expr = self.parse_expr_with(false, allow_lambda);
                    specs.push(SpecClause::Ensures {
                        attrs,
                        is_free: false,
                        is_yield,
                        origin: expr_origin(self.tokens, &expr),
                        expr,
                        span: self.end_spec_clause(start),
                    });
                }
                TokenKind::KwReads => {
                    let frames = self.parse_reads_frames(ctx);
                    reads_star = reads_star.or_else(|| first_star(&frames));
                    if let Some(star) = reads_star
                        && ctx.allows_reads_star()
                        && (has_reads || frames.len() > 1)
                    {
                        self.sem_err(
                            star,
                            "A 'reads' clause that contains '*' is not allowed to contain any other expressions",
                        );
                    }
                    has_reads = true;
                    specs.push(SpecClause::Reads {
                        attrs,
                        is_yield: false,
                        frames,
                        span: self.end_spec_clause(start),
                    });
                }
                TokenKind::KwModifies => {
                    let mut frames = vec![self.parse_frame(false, allow_lambda)];
                    while self.eat(&TokenKind::Comma) {
                        frames.push(self.parse_frame(false, allow_lambda));
                    }
                    if matches!(
                        ctx,
                        SpecContext::Method {
                            is_constructor: true,
                            ..
                        }
                    ) {
                        self.check_constructor_frames(&frames);
                    }
                    specs.push(SpecClause::Modifies {
                        attrs,
                        frames,
                        span: self.end_spec_clause(start),
                    });
                }
                TokenKind::KwDecreases => {
                    let (items, last) = self.parse_decreases_list(ctx);
                    has_decreases_star |= items.iter().any(|i| matches!(i, DecreasesItem::Star(_)));
                    if has_decreases_star
                        && ctx.allows_decreases_star()
                        && (has_decreases || items.len() > 1)
                    {
                        self.sem_err(
                            last,
                            "A 'decreases' clause that contains '*' is not allowed to contain any other expressions",
                        );
                    }
                    has_decreases = true;
                    let span = self.end_spec_clause(start);
                    if ctx == SpecContext::ExtremePredicate {
                        self.sem_err(
                            span,
                            "'decreases' clauses are meaningless for least and greatest predicates, so they are not allowed",
                        );
                    }
                    specs.push(SpecClause::Decreases { attrs, items, span });
                }
                _ => {
                    let expr = self.parse_expr_with(false, allow_lambda);
                    self.report_at_parenthesis(&expr);
                    specs.push(SpecClause::Invariant {
                        attrs,
                        expr,
                        span: self.end_spec_clause(start),
                    });
                }
            }
        }
        specs
    }

    /// Consume the deprecated `;` after a specification clause and return the clause span.
    fn end_spec_clause(&mut self, start: Span) -> Span {
        self.eat_old_semi();
        start.merge(self.prev_span())
    }

    /// `PossiblyWildFrameExpression { "," PossiblyWildFrameExpression }`
    pub(crate) fn parse_reads_frames(&mut self, ctx: SpecContext) -> Vec<FrameExpr> {
        let allow_wild = ctx.allows_reads_star();
        let allow_lemma = ctx == SpecContext::Lambda;
        let mut frames = Vec::new();
        loop {
            if self.at(&TokenKind::Star) {
                let sp = self.advance().span;
                let is_star_star =
                    allow_wild && self.at(&TokenKind::Star) && self.la_span().start == sp.end;
                if is_star_star {
                    let sp2 = self.advance().span;
                    frames.push(FrameExpr::StarStar(sp.merge(sp2)));
                } else {
                    if !allow_wild {
                        self.sem_err(sp, "A '*' frame expression is not permitted here");
                    }
                    frames.push(FrameExpr::Star(sp));
                }
            } else if self.at(&TokenKind::Backtick) || self.at_expr() {
                frames.push(self.parse_frame(allow_lemma, false));
            } else {
                self.invalid("PossiblyWildFrameExpression");
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        frames
    }

    /// `FrameExpression`
    pub(crate) fn parse_frame(&mut self, allow_lemma: bool, allow_lambda: bool) -> FrameExpr {
        if self.eat(&TokenKind::Backtick) {
            return FrameExpr::Backtick(self.parse_ident_or_int());
        }
        if !self.at_expr() {
            self.invalid("FrameExpression");
            return FrameExpr::Expr(Expr::Null(self.la_span()));
        }
        let start = self.la_span();
        let expr = self.parse_expr_with(allow_lemma, allow_lambda);
        if !self.eat(&TokenKind::Backtick) {
            self.report_at_parenthesis(&expr);
            if let Expr::SetDisplay { span, .. } = &expr {
                self.reported_tokens.record_range(*span, start);
            }
            return FrameExpr::Expr(expr);
        }
        let field = self.parse_ident_or_int();
        let span = expr_span(&expr).merge(field.span);
        self.reported_tokens.record(span, field.span);
        FrameExpr::Expr(Expr::MemLoc {
            span,
            receiver: Some(Box::new(expr)),
            field: Some(field),
            indices: Vec::new(),
        })
    }

    /// A constructor may always modify `this`, so listing it is deprecated.
    fn check_constructor_frames(&mut self, frames: &[FrameExpr]) {
        for frame in frames {
            match frame {
                FrameExpr::Backtick(field) => self.deprecated_constructor_frame(field.span),
                FrameExpr::Expr(Expr::MemLoc {
                    receiver: Some(object),
                    ..
                }) => self.check_constructor_frame_object(object),
                FrameExpr::Expr(object) => self.check_constructor_frame_object(object),
                FrameExpr::Star(_) | FrameExpr::StarStar(_) => {}
            }
        }
    }

    fn check_constructor_frame_object(&mut self, object: &Expr) {
        let objects = match object {
            Expr::SetDisplay { elems, .. } => elems.as_slice(),
            _ => std::slice::from_ref(object),
        };
        for object in objects {
            if let Expr::This(span) = object {
                self.deprecated_constructor_frame(*span);
            }
        }
    }

    fn deprecated_constructor_frame(&mut self, span: Span) {
        self.deprecated(
            span,
            "constructors no longer need 'this' to be listed in modifies clauses",
        );
    }

    /// The measures of a `decreases` clause and the start of the last one.
    fn parse_decreases_list(&mut self, ctx: SpecContext) -> (Vec<DecreasesItem>, Span) {
        let allow_wild = ctx.allows_decreases_star();
        let mut items = Vec::new();
        let mut last = self.la_span();
        loop {
            if self.at(&TokenKind::Star) {
                last = self.advance().span;
                if !allow_wild {
                    self.sem_err(last, "A '*' expression is not allowed here");
                }
                items.push(DecreasesItem::Star(last));
            } else if self.at_expr() {
                last = self.la_span();
                items.push(DecreasesItem::Expr(
                    self.parse_expr_with(false, ctx.allows_lambda()),
                ));
            } else {
                self.invalid("PossiblyWildExpression");
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        (items, last)
    }
}
