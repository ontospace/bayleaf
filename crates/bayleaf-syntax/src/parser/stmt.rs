use bayleaf_core::Span;

use crate::ast::{
    AssignRhs, BinOp, BlockStmt, BoundVar, CalcLine, ExpectKind, Expr, ForDir, MatchCaseStmt,
    Pattern, QuantKind, SpecClause, Stmt, VarInit,
};
use crate::parser::{Parser, is_ident_like};
use crate::token::TokenKind;

impl Parser<'_> {
    pub(crate) fn parse_block_stmt(&mut self) -> BlockStmt {
        let start = self.expect(&TokenKind::LBrace, "'{' expected");
        let mut stmts = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() {
            let prev = self.pos;
            stmts.push(self.parse_stmt());
            if self.pos == prev {
                self.advance();
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}' expected");
        BlockStmt {
            stmts,
            span: start.merge(end),
        }
    }

    pub(crate) fn parse_stmt(&mut self) -> Stmt {
        let prev_semi = self.allow_stmt_expr_semi;
        self.allow_stmt_expr_semi = false;
        let res = self.parse_stmt_inner();
        self.allow_stmt_expr_semi = prev_semi;
        res
    }

    #[allow(clippy::too_many_lines)]
    fn parse_stmt_inner(&mut self) -> Stmt {
        let start = self.current().span;
        match self.peek_kind(0) {
            TokenKind::LBrace => Stmt::Block(self.parse_block_stmt()),
            TokenKind::KwGhost if matches!(self.peek_kind(1), TokenKind::KwVar) => {
                self.advance();
                self.parse_var_decl_stmt(true, start)
            }
            TokenKind::KwVar => self.parse_var_decl_stmt(false, start),
            TokenKind::KwIf => self.parse_if_stmt(),
            TokenKind::KwWhile => self.parse_while_stmt(),
            TokenKind::KwFor => self.parse_for_stmt(),
            TokenKind::KwMatch => self.parse_match_stmt(),
            TokenKind::KwAssert => self.parse_assert_stmt(),
            TokenKind::KwAssume => self.parse_assume_stmt(),
            TokenKind::KwExpect => self.parse_expect_stmt(),
            TokenKind::KwReveal => self.parse_reveal_stmt(),
            TokenKind::Ident(s) if s == "hide" => {
                self.advance();
                let mut targets = Vec::new();
                if self.eat(&TokenKind::Star) {
                    targets.push(Expr::Wildcard(start));
                } else {
                    targets.push(self.parse_expr());
                    while self.eat(&TokenKind::Comma) {
                        targets.push(self.parse_expr());
                    }
                }
                let end = self.expect(&TokenKind::Semi, "';' expected after hide");
                Stmt::Reveal {
                    targets,
                    span: start.merge(end),
                }
            }
            TokenKind::KwCalc => self.parse_calc_stmt(),
            TokenKind::KwForall => self.parse_forall_stmt(),
            TokenKind::KwOpaque => self.parse_opaque_stmt(),
            TokenKind::Ellipsis => {
                self.advance();
                let _ = self.eat(&TokenKind::Semi);
                Stmt::Skeleton(start)
            }
            TokenKind::KwNew if matches!(self.peek_kind(1), TokenKind::Semi) => {
                self.advance();
                let end = self.expect(&TokenKind::Semi, "';' expected after 'new'");
                Stmt::New(start.merge(end))
            }
            TokenKind::ColonMinus => {
                self.advance();
                let rhs = self.parse_assign_rhs_list(true);
                let end = self.expect(&TokenKind::Semi, "';' expected after ':-'");
                Stmt::Assign {
                    lhs: Vec::new(),
                    rhs,
                    span: start.merge(end),
                }
            }
            TokenKind::KwReturn => {
                self.advance();
                let _attrs = self.parse_attributes();
                let mut values = Vec::new();
                if !self.at(&TokenKind::Semi) {
                    loop {
                        let prev_new = self.allow_top_level_new;
                        self.allow_top_level_new = self.at(&TokenKind::KwNew);
                        let val = self.parse_expr();
                        self.allow_top_level_new = prev_new;
                        let _ret_attrs = self.parse_attributes();
                        values.push(val);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                }
                let end = self.expect(&TokenKind::Semi, "';' expected after return");
                Stmt::Return {
                    values,
                    span: start.merge(end),
                }
            }
            TokenKind::KwYield => {
                self.advance();
                let mut values = Vec::new();
                if !self.at(&TokenKind::Semi) {
                    loop {
                        let prev_new = self.allow_top_level_new;
                        self.allow_top_level_new = self.at(&TokenKind::KwNew);
                        let val = self.parse_expr();
                        self.allow_top_level_new = prev_new;
                        let _ret_attrs = self.parse_attributes();
                        values.push(val);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                }
                let end = self.expect(&TokenKind::Semi, "';' expected after yield");
                Stmt::Yield {
                    values,
                    span: start.merge(end),
                }
            }
            TokenKind::KwBreak => {
                self.advance();
                let _attrs = self.parse_attributes();
                let mut count = 1_usize;
                let label = if (is_ident_like(self.peek_kind(0))
                    || matches!(self.peek_kind(0), TokenKind::IntLit(_)))
                    && matches!(self.peek_kind(1), TokenKind::Semi)
                {
                    Some(self.parse_ident_or_int("label expected"))
                } else {
                    while self.eat(&TokenKind::KwBreak) {
                        count += 1;
                    }
                    None
                };
                if self.eat(&TokenKind::KwContinue) {
                    let _c_attrs = self.parse_attributes();
                    let _ = self.eat(&TokenKind::Semi);
                    Stmt::Continue {
                        label,
                        count: count + 1,
                        span: start.merge(self.current().span),
                    }
                } else {
                    let _t_attrs = self.parse_attributes();
                    let end = self.expect(&TokenKind::Semi, "';' expected after break");
                    Stmt::Break {
                        label,
                        count,
                        span: start.merge(end),
                    }
                }
            }
            TokenKind::KwContinue => {
                self.advance();
                let _attrs = self.parse_attributes();
                let label = if is_ident_like(self.peek_kind(0))
                    || matches!(self.peek_kind(0), TokenKind::IntLit(_))
                {
                    Some(self.parse_ident_or_int("label expected"))
                } else {
                    None
                };
                let _t_attrs = self.parse_attributes();
                let end = self.expect(&TokenKind::Semi, "';' expected after continue");
                Stmt::Continue {
                    label,
                    count: 1,
                    span: start.merge(end),
                }
            }
            TokenKind::KwLabel => {
                self.advance();
                let label = self.parse_ident_or_int("label name expected");
                self.expect(&TokenKind::Colon, "':' expected after label");
                let stmt = self.parse_stmt();
                let end = self.current().span;
                Stmt::Label {
                    label,
                    stmt: Box::new(stmt),
                    span: start.merge(end),
                }
            }
            TokenKind::KwModify => {
                self.advance();
                let attrs = self.parse_attributes();
                let frames = self.parse_frame_list();
                let body = if self.at(&TokenKind::LBrace) {
                    Some(self.parse_block_stmt())
                } else {
                    self.expect(&TokenKind::Semi, "';' or '{' expected after modify");
                    None
                };
                let end = self.current().span;
                Stmt::Modify {
                    attrs,
                    frames,
                    body,
                    span: start.merge(end),
                }
            }
            TokenKind::KwPrint => {
                self.advance();
                let mut args = vec![self.parse_expr()];
                while self.eat(&TokenKind::Comma) {
                    args.push(self.parse_expr());
                }
                let end = self.expect(&TokenKind::Semi, "';' expected after print");
                Stmt::Print {
                    args,
                    span: start.merge(end),
                }
            }
            _ => self.parse_assign_or_call_stmt(),
        }
    }

    fn parse_var_decl_stmt(&mut self, is_ghost: bool, start: Span) -> Stmt {
        self.advance(); // var
        let mut attrs = self.parse_attributes();
        let vars = self.parse_bound_var_list(false);
        attrs.extend(self.parse_attributes());
        let mut skip_semi = false;
        let init = if self.at(&TokenKind::ColonEq) || self.at(&TokenKind::ColonMinus) {
            let is_elephant = self.eat(&TokenKind::ColonMinus);
            if !is_elephant {
                self.advance();
            }
            let rhs = self.parse_assign_rhs_list(is_elephant);
            if rhs.last().is_some_and(|r| {
                matches!(
                    r,
                    AssignRhs::Expect {
                        by_block: Some(_),
                        ..
                    }
                )
            }) {
                skip_semi = true;
            }
            if self.at(&TokenKind::LBraceColon) {
                attrs.extend(self.parse_attributes());
            }
            if self.eat(&TokenKind::KwBy) {
                let _ = self.parse_block_stmt();
                skip_semi = true;
            }
            Some(VarInit::Assign(rhs))
        } else if self.eat(&TokenKind::ColonBar) {
            let mut pred_attrs = self.parse_attributes();
            let has_assume = self.eat(&TokenKind::KwAssume);
            pred_attrs.extend(self.parse_attributes());
            let pred = self.parse_expr();
            if self.eat(&TokenKind::KwBy) {
                let _ = self.parse_block_stmt();
                skip_semi = true;
            }
            Some(VarInit::SuchThat {
                attrs: pred_attrs,
                has_assume,
                pred,
            })
        } else {
            None
        };
        let end = if skip_semi {
            let _ = self.eat(&TokenKind::Semi);
            self.current().span
        } else {
            self.expect(&TokenKind::Semi, "';' expected after variable declaration")
        };
        Stmt::VarDecl {
            attrs,
            is_ghost,
            vars,
            init,
            span: start.merge(end),
        }
    }

    pub(crate) fn parse_assign_rhs_list(&mut self, is_elephant: bool) -> Vec<AssignRhs> {
        let mut rhs = Vec::new();
        loop {
            if self.at(&TokenKind::Star) {
                let sp = self.advance().span;
                rhs.push(AssignRhs::Havoc(sp));
            } else if self.at(&TokenKind::KwExpect)
                || (is_elephant && (self.at(&TokenKind::KwAssume) || self.at(&TokenKind::KwAssert)))
            {
                let kind = if self.at(&TokenKind::KwAssert) {
                    ExpectKind::Assert
                } else if self.at(&TokenKind::KwAssume) {
                    ExpectKind::Assume
                } else {
                    ExpectKind::Expect
                };
                let e_start = self.advance().span;
                let attrs = self.parse_attributes();
                let expr = self.parse_expr();
                let msg = if self.eat(&TokenKind::Comma) {
                    Some(self.parse_expr())
                } else {
                    None
                };
                let by_block = if self.eat(&TokenKind::KwBy) {
                    Some(self.parse_block_stmt())
                } else {
                    None
                };
                let e_end = self.current().span;
                rhs.push(AssignRhs::Expect {
                    attrs,
                    kind,
                    expr,
                    msg,
                    by_block,
                    span: e_start.merge(e_end),
                });
            } else if self.at(&TokenKind::KwNew) {
                let parts = self.parse_new_parts();
                rhs.push(AssignRhs::New {
                    attrs: parts.attrs,
                    ty: parts.ty,
                    ctor: parts.ctor,
                    dims: parts.dims,
                    init: parts.init,
                    span: parts.span,
                });
            } else {
                let expr = self.parse_expr();
                if is_elephant {
                    rhs.push(AssignRhs::BindOrReturn(expr));
                } else {
                    rhs.push(AssignRhs::Expr(expr));
                }
            }
            let _rhs_attrs = self.parse_attributes();
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        rhs
    }

    fn parse_assign_or_call_stmt(&mut self) -> Stmt {
        let start = self.current().span;
        let mut lhs = vec![self.parse_expr()];
        while self.eat(&TokenKind::Comma) {
            lhs.push(self.parse_expr());
        }
        if self.at(&TokenKind::ColonEq) || self.at(&TokenKind::ColonMinus) {
            let is_elephant = self.eat(&TokenKind::ColonMinus);
            if !is_elephant {
                self.advance();
            }
            let rhs = self.parse_assign_rhs_list(is_elephant);
            let mut skip_semi = rhs.last().is_some_and(|r| {
                matches!(
                    r,
                    AssignRhs::Expect {
                        by_block: Some(_),
                        ..
                    }
                )
            });
            if self.at(&TokenKind::LBraceColon) {
                let _ = self.parse_attributes();
            }
            if self.eat(&TokenKind::KwBy) {
                let _ = self.parse_block_stmt();
                skip_semi = true;
            }
            let end = if skip_semi {
                let _ = self.eat(&TokenKind::Semi);
                self.current().span
            } else {
                self.expect(&TokenKind::Semi, "';' expected after assignment")
            };
            Stmt::Assign {
                lhs,
                rhs,
                span: start.merge(end),
            }
        } else if self.eat(&TokenKind::ColonBar) {
            let mut attrs = self.parse_attributes();
            let _ = self.eat(&TokenKind::KwAssume);
            attrs.extend(self.parse_attributes());
            let predicate = self.parse_expr();
            let end = if self.eat(&TokenKind::KwBy) {
                self.parse_block_stmt().span
            } else {
                self.expect(&TokenKind::Semi, "';' expected after assign-such-that")
            };
            Stmt::AssignSuchThat {
                lhs,
                attrs,
                predicate,
                span: start.merge(end),
            }
        } else {
            let expr = lhs.into_iter().next().unwrap_or(Expr::Wildcard(start));
            let _attrs = self.parse_attributes();
            if self.eat(&TokenKind::KwBy) {
                let by_block = self.parse_block_stmt();
                let end = by_block.span;
                Stmt::CallOrExpr {
                    expr,
                    by_block: Some(by_block),
                    span: start.merge(end),
                }
            } else {
                let end = self.expect(&TokenKind::Semi, "';' expected after statement");
                Stmt::CallOrExpr {
                    expr,
                    by_block: None,
                    span: start.merge(end),
                }
            }
        }
    }

    fn parse_if_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // if
        let _attrs = self.parse_attributes();
        let is_alt_braced =
            self.at(&TokenKind::LBrace) && matches!(self.peek_kind(1), TokenKind::KwCase);
        if is_alt_braced || self.at(&TokenKind::KwCase) {
            let braced = self.eat(&TokenKind::LBrace);
            let mut cases = Vec::new();
            while self.eat(&TokenKind::KwCase) {
                let c_start = self.current().span;
                let (guard_vars, guard) = self.parse_case_guard_expr();
                self.expect(&TokenKind::FatArrow, "'=>' expected in case");
                let mut body = Vec::new();
                while !self.at(&TokenKind::KwCase) && !self.at(&TokenKind::RBrace) && !self.at_eof()
                {
                    let prev = self.pos;
                    body.push(self.parse_stmt());
                    if self.pos == prev {
                        self.advance();
                    }
                }
                let c_end = self.current().span;
                cases.push((guard_vars, guard, body, c_start.merge(c_end)));
            }
            let end = if braced {
                self.expect(&TokenKind::RBrace, "'}' expected")
            } else {
                self.current().span
            };
            return Stmt::IfCase {
                cases,
                span: start.merge(end),
            };
        }

        let is_paren_star = self.at(&TokenKind::LParen)
            && matches!(self.peek_kind(1), TokenKind::Star)
            && matches!(self.peek_kind(2), TokenKind::RParen);
        let is_binding = !is_paren_star && self.looks_like_binding_guard();
        let mut guard_vars = Vec::new();
        let cond = if self.eat(&TokenKind::Star) {
            None
        } else if is_paren_star {
            self.advance();
            self.advance();
            self.advance();
            None
        } else if is_binding {
            guard_vars = self.parse_bound_var_list(false);
            let _guard_attrs = self.parse_attributes();
            self.expect(&TokenKind::ColonBar, "':|' expected in binding guard");
            Some(self.parse_expr())
        } else {
            Some(self.parse_expr())
        };
        let then_branch = self.parse_block_stmt();
        let else_branch = if self.eat(&TokenKind::KwElse) {
            let _else_attrs = self.parse_attributes();
            if self.at(&TokenKind::KwIf) {
                Some(Box::new(self.parse_if_stmt()))
            } else {
                Some(Box::new(Stmt::Block(self.parse_block_stmt())))
            }
        } else {
            None
        };
        let end = self.current().span;
        Stmt::If {
            is_binding,
            guard_vars,
            cond,
            then_branch,
            else_branch,
            span: start.merge(end),
        }
    }

    fn parse_case_guard_expr(&mut self) -> (Vec<BoundVar>, Expr) {
        let _attrs = self.parse_attributes();
        let prev_unparen = self.allow_unparen_lambda;
        self.allow_unparen_lambda = false;
        let guard_vars = if self.looks_like_binding_guard() {
            let vars = self.parse_bound_var_list(false);
            let _g_attrs = self.parse_attributes();
            self.expect(&TokenKind::ColonBar, "':|' expected in case binding guard");
            vars
        } else {
            Vec::new()
        };
        let guard = self.parse_expr();
        self.allow_unparen_lambda = prev_unparen;
        (guard_vars, guard)
    }

    pub(crate) fn looks_like_binding_guard(&self) -> bool {
        if self.at(&TokenKind::KwVar) {
            return false;
        }
        let mut i = self.pos;
        let mut depth = 0_usize;
        while let Some(tok) = self.tokens.get(i) {
            match tok.kind {
                TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::RParen | TokenKind::RBracket => depth = depth.saturating_sub(1),
                TokenKind::ColonBar if depth == 0 => return true,
                TokenKind::LBrace
                | TokenKind::Semi
                | TokenKind::FatArrow
                | TokenKind::KwThen
                | TokenKind::Eof
                    if depth == 0 =>
                {
                    return false;
                }
                _ => {}
            }
            i += 1;
        }
        false
    }

    #[allow(clippy::too_many_lines)]
    fn parse_while_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // while
        let _attrs = self.parse_attributes();
        let is_alt_braced =
            self.at(&TokenKind::LBrace) && matches!(self.peek_kind(1), TokenKind::KwCase);
        if is_alt_braced {
            // Alternative `while { case ... }`
            self.advance();
            let mut cases = Vec::new();
            while self.eat(&TokenKind::KwCase) {
                let c_start = self.current().span;
                let (guard_vars, guard) = self.parse_case_guard_expr();
                self.expect(&TokenKind::FatArrow, "'=>' expected in while case");
                let mut body = Vec::new();
                while !self.at(&TokenKind::KwCase) && !self.at(&TokenKind::RBrace) && !self.at_eof()
                {
                    let prev = self.pos;
                    body.push(self.parse_stmt());
                    if self.pos == prev {
                        self.advance();
                    }
                }
                let c_end = self.current().span;
                cases.push((guard_vars, guard, body, c_start.merge(c_end)));
            }
            let end = self.expect(&TokenKind::RBrace, "'}' expected");
            return desugar_while_cases(Vec::new(), cases, start.merge(end));
        }
        let is_paren_star = self.at(&TokenKind::LParen)
            && matches!(self.peek_kind(1), TokenKind::Star)
            && matches!(self.peek_kind(2), TokenKind::RParen);
        let cond = if self.eat(&TokenKind::Star) {
            None
        } else if is_paren_star {
            self.advance();
            self.advance();
            self.advance();
            None
        } else if self.eat(&TokenKind::Ellipsis)
            || self.at(&TokenKind::KwInvariant)
            || self.at(&TokenKind::KwDecreases)
            || self.at(&TokenKind::KwModifies)
            || self.at(&TokenKind::KwCase)
        {
            None
        } else {
            let prev_semi = self.allow_stmt_expr_semi;
            self.allow_stmt_expr_semi = true;
            let c = self.parse_expr();
            self.allow_stmt_expr_semi = prev_semi;
            Some(c)
        };
        let specs = self.parse_spec_clauses();
        if self.at(&TokenKind::LBrace) && matches!(self.peek_kind(1), TokenKind::KwCase) {
            self.advance();
            let cases = self.parse_while_case_branches();
            let end = self.expect(&TokenKind::RBrace, "'}' expected");
            return desugar_while_cases(specs, cases, start.merge(end));
        } else if self.at(&TokenKind::KwCase) {
            let cases = self.parse_while_case_branches();
            let end = self.current().span;
            return desugar_while_cases(specs, cases, start.merge(end));
        }
        let body = if self.at(&TokenKind::LBrace) {
            Some(self.parse_block_stmt())
        } else {
            None
        };
        let end = self.current().span;
        Stmt::While {
            cond,
            specs,
            body,
            span: start.merge(end),
        }
    }

    fn parse_for_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // for
        let var = self.parse_single_bound_var();
        self.expect(&TokenKind::ColonEq, "':=' expected in for loop");
        let range_start = self.parse_expr();
        let dir = if self.eat(&TokenKind::KwTo) {
            ForDir::To
        } else {
            self.expect(
                &TokenKind::Ident("downto".to_owned()),
                "'to' or 'downto' expected in for loop",
            );
            ForDir::Downto
        };
        let range_end = if self.eat(&TokenKind::Star) {
            None
        } else {
            Some(self.parse_expr())
        };
        let specs = self.parse_spec_clauses();
        let body = if self.at(&TokenKind::LBrace) {
            Some(self.parse_block_stmt())
        } else {
            None
        };
        let end = self.current().span;
        Stmt::For {
            var: Box::new(var),
            start: Box::new(range_start),
            dir,
            end: range_end.map(Box::new),
            specs,
            body,
            span: start.merge(end),
        }
    }

    fn parse_match_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // match
        let _attrs = self.parse_attributes();
        let prev_semi = self.allow_stmt_expr_semi;
        self.allow_stmt_expr_semi = true;
        let scrutinee = self.parse_expr();
        self.allow_stmt_expr_semi = prev_semi;
        let braced = self.eat(&TokenKind::LBrace);
        let mut cases = Vec::new();
        while self.at(&TokenKind::KwCase) {
            let c_start = self.advance().span;
            let attrs = self.parse_attributes();
            let pattern = self.parse_pattern();
            self.expect(&TokenKind::FatArrow, "'=>' expected after case pattern");
            let mut body = Vec::new();
            while !self.at(&TokenKind::KwCase) && !self.at(&TokenKind::RBrace) && !self.at_eof() {
                let prev = self.pos;
                body.push(self.parse_stmt());
                if self.pos == prev {
                    self.advance();
                }
            }
            let c_end = self.current().span;
            cases.push(MatchCaseStmt {
                attrs,
                pattern,
                body,
                span: c_start.merge(c_end),
            });
        }
        let end = if braced {
            self.expect(&TokenKind::RBrace, "'}' expected after match statement")
        } else {
            self.current().span
        };
        Stmt::Match {
            scrutinee,
            cases,
            span: start.merge(end),
        }
    }

    fn parse_assert_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // assert
        let attrs = self.parse_attributes();
        let label = if (is_ident_like(self.peek_kind(0))
            || matches!(self.peek_kind(0), TokenKind::IntLit(_)))
            && matches!(self.peek_kind(1), TokenKind::Colon)
        {
            let tok = self.advance();
            let l = match tok.kind {
                TokenKind::IntLit(s) => crate::ast::Ident {
                    name: s,
                    span: tok.span,
                },
                other => crate::ast::Ident {
                    name: crate::parser::ident_name(&other).unwrap_or_default(),
                    span: tok.span,
                },
            };
            self.advance();
            Some(l)
        } else {
            None
        };
        let expr = self.parse_expr();
        let by_block = if self.eat(&TokenKind::KwBy) {
            Some(self.parse_block_stmt())
        } else {
            let _ = self.expect(&TokenKind::Semi, "';' expected after assert");
            None
        };
        let end = self.current().span;
        Stmt::Assert {
            attrs,
            label,
            expr,
            by_block,
            span: start.merge(end),
        }
    }

    fn parse_assume_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // assume
        let attrs = self.parse_attributes();
        let expr = self.parse_expr();
        let end = self.expect(&TokenKind::Semi, "';' expected after assume");
        Stmt::Assume {
            attrs,
            expr,
            span: start.merge(end),
        }
    }

    fn parse_expect_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // expect
        let attrs = self.parse_attributes();
        let expr = self.parse_expr();
        let msg = if self.eat(&TokenKind::Comma) {
            Some(self.parse_expr())
        } else {
            None
        };
        let by_block = if self.eat(&TokenKind::KwBy) {
            Some(self.parse_block_stmt())
        } else {
            let _ = self.expect(&TokenKind::Semi, "';' expected after expect");
            None
        };
        let end = self.current().span;
        Stmt::Expect {
            attrs,
            expr,
            msg,
            by_block,
            span: start.merge(end),
        }
    }

    fn parse_reveal_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // reveal
        let mut targets = if self.eat(&TokenKind::Star) {
            vec![Expr::Wildcard(start)]
        } else {
            let mut t = vec![self.parse_expr()];
            while self.eat(&TokenKind::Comma) {
                t.push(self.parse_expr());
            }
            t
        };
        let _ = &mut targets;
        let end = self.expect(&TokenKind::Semi, "';' expected after reveal");
        Stmt::Reveal {
            targets,
            span: start.merge(end),
        }
    }

    pub(crate) fn parse_calc_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // calc
        let _attrs = self.parse_attributes();
        let (op, op_k) = match self.try_parse_calc_op() {
            Some((o, k)) => (Some(o), k),
            None => (None, None),
        };
        self.expect(&TokenKind::LBrace, "'{' expected in calc");
        let mut lines = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() {
            let expr = self.parse_expr();
            self.expect(&TokenKind::Semi, "';' expected after calc expression");
            let (line_op, line_op_k) = if self.at(&TokenKind::RBrace) {
                (None, None)
            } else {
                match self.try_parse_calc_op() {
                    Some((o, k)) => (Some(o), k),
                    None => (None, None),
                }
            };
            let mut hints = Vec::new();
            while self.at(&TokenKind::LBrace) || self.at(&TokenKind::KwCalc) {
                if self.at(&TokenKind::LBrace) {
                    hints.push(self.parse_block_stmt());
                } else {
                    let sub = self.parse_calc_stmt();
                    let sp = self.current().span;
                    hints.push(BlockStmt {
                        stmts: vec![sub],
                        span: sp,
                    });
                }
            }
            lines.push(CalcLine {
                expr,
                op: line_op,
                op_k: line_op_k,
                hints,
            });
        }
        let end = self.expect(&TokenKind::RBrace, "'}' expected in calc");
        Stmt::Calc {
            op,
            op_k,
            lines,
            span: start.merge(end),
        }
    }

    fn try_parse_calc_op(&mut self) -> Option<(String, Option<Expr>)> {
        let op = match self.peek_kind(0) {
            TokenKind::EqEq => Some("=="),
            TokenKind::Neq => Some("!="),
            TokenKind::Lt => Some("<"),
            TokenKind::Le => Some("<="),
            TokenKind::Gt => Some(">"),
            TokenKind::Ge => Some(">="),
            TokenKind::Implies => Some("==>"),
            TokenKind::Explies => Some("<=="),
            TokenKind::Equiv => Some("<==>"),
            _ => None,
        }?;
        self.advance();
        let mut op_k = None;
        if (op == "==" || op == "!=") && self.eat(&TokenKind::Hash) {
            self.expect(&TokenKind::LBracket, "'[' expected after '#' in calc op");
            op_k = Some(self.parse_expr());
            self.expect(&TokenKind::RBracket, "']' expected after calc prefix bound");
        } else if op == "<" && self.at(&TokenKind::Le) {
            self.advance();
        }
        Some((op.to_owned(), op_k))
    }

    fn parse_forall_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // forall
        let mut attrs = self.parse_attributes();
        let has_parens = self.eat(&TokenKind::LParen);
        let empty_binders = (has_parens && self.at(&TokenKind::RParen))
            || (!has_parens
                && (self.at(&TokenKind::Pipe)
                    || self.at(&TokenKind::KwEnsures)
                    || self.at(&TokenKind::LBrace)
                    || self.at(&TokenKind::Semi)));
        let binders = if empty_binders {
            Vec::new()
        } else {
            self.parse_bound_var_list(true)
        };
        let range = if has_parens && self.eat(&TokenKind::Pipe) {
            Some(self.parse_expr())
        } else {
            None
        };
        if has_parens {
            self.expect(&TokenKind::RParen, "')' expected after forall binders");
        }
        attrs.extend(self.parse_attributes());
        let range = if self.eat(&TokenKind::Pipe) {
            Some(self.parse_expr())
        } else {
            range
        };
        attrs.extend(self.parse_attributes());
        let mut ensures = Vec::new();
        while self.eat(&TokenKind::KwEnsures) {
            let e_attrs = self.parse_attributes();
            let e = self.parse_expr();
            let _ = self.eat(&TokenKind::Semi);
            ensures.push((e_attrs, e));
        }
        let body = if self.at(&TokenKind::LBrace) {
            Some(self.parse_block_stmt())
        } else {
            let _ = self.eat(&TokenKind::Semi);
            None
        };
        let end = self.current().span;
        Stmt::Forall {
            attrs,
            binders,
            range,
            ensures,
            body,
            span: start.merge(end),
        }
    }

    fn parse_opaque_stmt(&mut self) -> Stmt {
        let start = self.advance().span; // opaque
        let specs = self.parse_spec_clauses();
        let body = self.parse_block_stmt();
        let end = body.span;
        Stmt::Opaque {
            specs,
            body,
            span: start.merge(end),
        }
    }

    pub(crate) fn parse_bound_var_list(&mut self, allow_domain: bool) -> Vec<BoundVar> {
        let prev_pipe = self.allow_pipe_binop;
        self.allow_pipe_binop = false;
        let vars = self.parse_bound_var_list_inner(allow_domain, None);
        self.allow_pipe_binop = prev_pipe;
        vars
    }

    fn parse_bound_var_list_inner(
        &mut self,
        allow_domain: bool,
        root: Option<(usize, Option<&str>, &[crate::ast::DestructStep])>,
    ) -> Vec<BoundVar> {
        let mut vars = Vec::new();
        let mut elem_idx = 0_usize;
        loop {
            let (cur_rhs, cur_path): (usize, Vec<crate::ast::DestructStep>) = match root {
                None => (elem_idx, Vec::new()),
                Some((r, ctor, prefix)) => {
                    let mut p = prefix.to_vec();
                    p.push((ctor.map(str::to_owned), elem_idx));
                    (r, p)
                }
            };
            elem_idx += 1;
            if self.eat(&TokenKind::LParen) {
                // Destructuring tuple binder `(a, b)` in `var` / `let`.
                if !self.at(&TokenKind::RParen) {
                    vars.extend(self.parse_bound_var_list_inner(
                        allow_domain,
                        Some((cur_rhs, None, &cur_path)),
                    ));
                }
                self.expect(&TokenKind::RParen, "')' expected in tuple binder");
                if self.eat(&TokenKind::Colon) {
                    let _tuple_ty = self.parse_type();
                }
            } else {
                let b_start = self.current().span;
                let attrs = self.parse_attributes();
                let name = if matches!(self.peek_kind(0), TokenKind::IntLit(_))
                    && matches!(self.peek_kind(1), TokenKind::Colon)
                {
                    self.parse_ident_or_int("bound variable name expected")
                } else {
                    self.parse_ident("bound variable name expected")
                };
                if self.eat(&TokenKind::LParen) {
                    // Destructuring datatype constructor binder `Ctor(a, b)`.
                    if !self.at(&TokenKind::RParen) {
                        vars.extend(self.parse_bound_var_list_inner(
                            allow_domain,
                            Some((cur_rhs, Some(name.name.as_str()), &cur_path)),
                        ));
                    }
                    self.expect(&TokenKind::RParen, "')' expected in constructor binder");
                } else {
                    let ty = if self.eat(&TokenKind::Colon) {
                        Some(self.parse_type())
                    } else {
                        None
                    };
                    let domain = if allow_domain
                        && self.at(&TokenKind::Lt)
                        && matches!(self.peek_kind(1), TokenKind::Minus)
                    {
                        self.advance(); // <
                        self.advance(); // -
                        Some(self.parse_expr())
                    } else {
                        None
                    };
                    let range = if allow_domain
                        && self.opts.quantifier_syntax == bayleaf_core::QuantifierSyntax::Version4
                        && self.at(&TokenKind::Pipe)
                        && self.has_comma_or_coloncolon_ahead()
                    {
                        self.advance();
                        Some(self.parse_expr())
                    } else {
                        None
                    };
                    let b_end = self.current().span;
                    if crate::parser::is_reserved_type_ident(&name.name) {
                        self.error(name.span, "invalid Ident");
                    }
                    vars.push(BoundVar {
                        attrs,
                        name,
                        ty,
                        domain,
                        range,
                        destruct_path: if cur_path.is_empty() {
                            None
                        } else {
                            Some((cur_rhs, cur_path))
                        },
                        span: b_start.merge(b_end),
                    });
                }
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        vars
    }

    fn parse_single_bound_var(&mut self) -> BoundVar {
        let start = self.current().span;
        let attrs = self.parse_attributes();
        let name = self.parse_ident("variable name expected");
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type())
        } else {
            None
        };
        let end = self.current().span;
        if crate::parser::is_reserved_type_ident(&name.name) {
            self.error(name.span, "invalid Ident");
        }
        BoundVar {
            attrs,
            name,
            ty,
            domain: None,
            range: None,
            destruct_path: None,
            span: start.merge(end),
        }
    }

    fn has_comma_or_coloncolon_ahead(&self) -> bool {
        let mut i = self.pos + 1;
        let mut depth = 0_usize;
        let mut saw_comma = false;
        while let Some(tok) = self.tokens.get(i) {
            match tok.kind {
                TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::LBrace => {
                    if depth == 0 && saw_comma {
                        return true;
                    }
                    depth += 1;
                }
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                TokenKind::Semi | TokenKind::FatArrow | TokenKind::Eof if depth == 0 => {
                    return false;
                }
                TokenKind::Comma if depth == 0 => {
                    saw_comma = true;
                }
                TokenKind::ColonColon | TokenKind::KwEnsures if depth == 0 => return saw_comma,
                _ => {}
            }
            i += 1;
        }
        false
    }

    pub(crate) fn parse_pattern(&mut self) -> Pattern {
        let _ = self.eat(&TokenKind::Pipe);
        let start = self.current().span;
        let mut pat = self.parse_atom_pattern();
        if self.eat(&TokenKind::Colon) {
            let ty = self.parse_type();
            let end = self.current().span;
            pat = Pattern::Typed {
                inner: Box::new(pat),
                ty,
                span: start.merge(end),
            };
        }
        while self.eat(&TokenKind::Pipe) {
            let rhs = self.parse_atom_pattern();
            let end = self.current().span;
            pat = Pattern::Or {
                left: Box::new(pat),
                right: Box::new(rhs),
                span: start.merge(end),
            };
        }
        pat
    }

    fn parse_atom_pattern(&mut self) -> Pattern {
        let start = self.current().span;
        if self.eat(&TokenKind::LParen) {
            if self.eat(&TokenKind::RParen) {
                return Pattern::Tuple {
                    elems: Vec::new(),
                    span: start.merge(self.current().span),
                };
            }
            let mut elems = vec![self.parse_pattern()];
            let mut is_tuple = false;
            while self.eat(&TokenKind::Comma) {
                is_tuple = true;
                if self.at(&TokenKind::RParen) {
                    break;
                }
                elems.push(self.parse_pattern());
            }
            let end = self.expect(&TokenKind::RParen, "')' expected in pattern");
            let _ = is_tuple;
            return Pattern::Tuple {
                elems,
                span: start.merge(end),
            };
        }

        if matches!(self.peek_kind(0), TokenKind::Ident(s) if s == "_") {
            let sp = self.advance().span;
            return Pattern::Wildcard(sp);
        }

        match self.peek_kind(0) {
            TokenKind::KwTrue
            | TokenKind::KwFalse
            | TokenKind::KwNull
            | TokenKind::IntLit(_)
            | TokenKind::RealLit(_)
            | TokenKind::StringLit(..)
            | TokenKind::CharLit(..)
            | TokenKind::Minus => {
                let lit = self.parse_unary_expr();
                return Pattern::Lit(lit);
            }
            _ => {}
        }

        if is_ident_like(self.peek_kind(0)) {
            let mut path = self.parse_qualified_ident("pattern identifier expected");
            if self.eat(&TokenKind::LParen) {
                let mut args = Vec::new();
                while !self.at(&TokenKind::RParen) && !self.at_eof() {
                    args.push(self.parse_pattern());
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RParen, "')' expected in constructor pattern");
                return Pattern::Ctor {
                    path,
                    args,
                    has_parens: true,
                    span: start.merge(end),
                };
            }
            if path.len() == 1 {
                let id = path.pop().expect("len == 1");
                return Pattern::Ident(id);
            }
            let end = self.current().span;
            return Pattern::Ctor {
                path,
                args: Vec::new(),
                has_parens: false,
                span: start.merge(end),
            };
        }

        let sp = self.current().span;
        self.error(sp, "pattern expected");
        Pattern::Wildcard(sp)
    }

    fn parse_while_case_branches(&mut self) -> Vec<(Vec<BoundVar>, Expr, Vec<Stmt>, Span)> {
        let mut cases = Vec::new();
        while self.eat(&TokenKind::KwCase) {
            let c_start = self.current().span;
            let (guard_vars, guard) = self.parse_case_guard_expr();
            self.expect(&TokenKind::FatArrow, "'=>' expected in while case");
            let mut body = Vec::new();
            while !self.at(&TokenKind::KwCase) && !self.at(&TokenKind::RBrace) && !self.at_eof() {
                let prev = self.pos;
                body.push(self.parse_stmt());
                if self.pos == prev {
                    self.advance();
                }
            }
            let c_end = self.current().span;
            cases.push((guard_vars, guard, body, c_start.merge(c_end)));
        }
        cases
    }
}

fn desugar_while_cases(
    specs: Vec<SpecClause>,
    cases: Vec<(Vec<BoundVar>, Expr, Vec<Stmt>, Span)>,
    span: Span,
) -> Stmt {
    let mut cond: Option<Expr> = None;
    for (guard_vars, guard, _, c_span) in &cases {
        let disjunct = if guard_vars.is_empty() {
            guard.clone()
        } else {
            Expr::Quantifier {
                kind: QuantKind::Exists,
                attrs: Vec::new(),
                binders: guard_vars.clone(),
                range: None,
                body: Box::new(guard.clone()),
                span: *c_span,
            }
        };
        cond = Some(match cond {
            None => disjunct,
            Some(prev) => Expr::Binary {
                op: BinOp::Or,
                left: Box::new(prev),
                right: Box::new(disjunct),
                span,
            },
        });
    }
    let cond = cond.unwrap_or(Expr::BoolLit(false, span));
    let if_case = Stmt::IfCase { cases, span };
    Stmt::While {
        cond: Some(cond),
        specs,
        body: Some(BlockStmt {
            stmts: vec![if_case],
            span,
        }),
        span,
    }
}
