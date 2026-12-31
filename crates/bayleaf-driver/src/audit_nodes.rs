//! The assumptions in the body of a member, in the order of Dafny.
//!
//! Dafny lists all children of a node before the first grandchild. It also visits some expressions
//! more than one time, such as the parts of a quantifier, and counts their assumptions each time.

use bayleaf_core::{SourceMap, Span};
use bayleaf_syntax::{
    AssignRhs, Attribute, BinOp, BlockStmt, BoundVar, CalcLine, DecreasesItem, ExpectKind, Expr,
    FrameExpr, FunctionDecl, FunctionKind, MethodDecl, MethodKind, Param, QuantKind, SpecClause,
    Stmt, TopDecl, VarInit,
};

use crate::audit::{
    ASSERT_ONLY, ASSUME, ASSUME_AXIOM, Description, FORALL_WITHOUT_BODY, LOOP_WITHOUT_BODY,
};

pub type Finding = (Span, &'static Description);

#[derive(Default)]
struct Node {
    finding: Option<Finding>,
    children: Vec<Self>,
}

impl Node {
    const fn new(children: Vec<Self>) -> Self {
        Self {
            finding: None,
            children,
        }
    }

    fn collect(&self, found: &mut Vec<Finding>) {
        found.extend(self.children.iter().filter_map(|child| child.finding));
        for child in &self.children {
            child.collect(found);
        }
    }
}

/// The assumptions in the contract and the body of a function or a method.
pub fn body_findings(member: &TopDecl, sources: &SourceMap) -> Vec<Finding> {
    let builder = Builder { sources };
    let (mut children, is_extreme) = match member {
        TopDecl::Function(d) => (
            builder.function(d),
            matches!(
                d.kind,
                FunctionKind::LeastPredicate | FunctionKind::GreatestPredicate
            ),
        ),
        TopDecl::Method(d) => (
            builder.method(d),
            matches!(d.kind, MethodKind::LeastLemma | MethodKind::GreatestLemma),
        ),
        TopDecl::Iterator(d) => (d.body.iter().map(|b| builder.block(b)).collect(), false),
        _ => return Vec::new(),
    };
    if is_extreme {
        // The generated prefix predicate or prefix lemma has a copy of the body.
        let copy = match member {
            TopDecl::Function(d) => builder.function(d),
            TopDecl::Method(d) => builder.method(d),
            _ => Vec::new(),
        };
        children.push(Node::new(copy));
    }
    let mut found = Vec::new();
    Node::new(children).collect(&mut found);
    found
}

/// Does the member have `decreases *`?
pub fn is_nonterminating(specs: &[SpecClause]) -> bool {
    specs.iter().any(|spec| match spec {
        SpecClause::Decreases { items, .. } => {
            (items.iter()).any(|item| matches!(item, DecreasesItem::Star(_)))
        }
        _ => false,
    })
}

struct Builder<'a> {
    sources: &'a SourceMap,
}

const fn keyword(span: Span, len: u32) -> Span {
    Span::new(span.file, span.start, span.start + len)
}

impl Builder<'_> {
    fn function(&self, d: &FunctionDecl) -> Vec<Node> {
        let mut nodes: Vec<Node> = d.by_method.iter().map(|body| self.block(body)).collect();
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Reads { .. })));
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Requires { .. })));
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Ensures { .. })));
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Decreases { .. })));
        nodes.extend(self.params(&d.params));
        nodes.extend(d.body.iter().map(|body| self.expr(body)));
        nodes
    }

    fn method(&self, d: &MethodDecl) -> Vec<Node> {
        let mut nodes: Vec<Node> = d.body.iter().map(|body| self.block(body)).collect();
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Decreases { .. })));
        nodes.extend(self.params(&d.params));
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Requires { .. })));
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Ensures { .. })));
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Reads { .. })));
        nodes.extend(self.specs(&d.specs, |s| matches!(s, SpecClause::Modifies { .. })));
        nodes
    }

    fn params(&self, params: &[Param]) -> Vec<Node> {
        let defaults = params.iter().filter_map(|param| param.default.as_ref());
        self.exprs(defaults)
    }

    /// The parts of the clauses that `is_wanted` selects.
    fn specs(&self, specs: &[SpecClause], is_wanted: fn(&SpecClause) -> bool) -> Vec<Node> {
        let mut nodes = Vec::new();
        for spec in specs.iter().filter(|spec| is_wanted(spec)) {
            match spec {
                SpecClause::Requires { attrs, expr, .. }
                | SpecClause::Ensures { attrs, expr, .. }
                | SpecClause::Invariant { attrs, expr, .. } => {
                    nodes.extend(self.attrs(attrs));
                    nodes.push(self.expr(expr));
                }
                SpecClause::Reads { frames, .. } | SpecClause::Modifies { frames, .. } => {
                    nodes.extend(self.frames(frames));
                }
                SpecClause::Decreases { items, .. } => {
                    nodes.extend(items.iter().filter_map(|item| match item {
                        DecreasesItem::Star(_) => None,
                        DecreasesItem::Expr(expr) => Some(self.expr(expr)),
                    }));
                }
            }
        }
        nodes
    }

    fn frames(&self, frames: &[FrameExpr]) -> Vec<Node> {
        self.exprs(frames.iter().filter_map(|frame| match frame {
            FrameExpr::Expr(expr) => Some(expr),
            _ => None,
        }))
    }

    /// The arguments of the attributes.
    fn attrs(&self, attrs: &[Attribute]) -> Vec<Node> {
        self.exprs(attrs.iter().flat_map(|attr| &attr.args))
    }

    fn block(&self, block: &BlockStmt) -> Node {
        Node::new(self.stmts(&block.stmts))
    }

    fn stmts(&self, stmts: &[Stmt]) -> Vec<Node> {
        stmts.iter().map(|stmt| self.stmt(stmt)).collect()
    }

    /// A statement with a proof after `by`.
    fn proved(&self, node: Node, proof: Option<&BlockStmt>) -> Node {
        match proof {
            Some(proof) => Node::new(vec![node, self.block(proof)]),
            None => node,
        }
    }

    /// The attributes of a statement count two times: as attributes, and as expressions in it.
    fn with_attrs(&self, attrs: &[Attribute], subs: Vec<Node>, exprs: Vec<Node>) -> Vec<Node> {
        let mut nodes = self.attrs(attrs);
        nodes.extend(subs);
        nodes.extend(self.attrs(attrs));
        nodes.extend(exprs);
        nodes
    }

    fn loop_node(
        &self,
        at: Span,
        body: Option<&BlockStmt>,
        specs: &[SpecClause],
        bounds: Vec<Node>,
    ) -> Node {
        let mut nodes: Vec<Node> = body.map(|body| self.block(body)).into_iter().collect();
        nodes.extend(self.specs(specs, |s| matches!(s, SpecClause::Invariant { .. })));
        nodes.extend(self.specs(specs, |s| matches!(s, SpecClause::Decreases { .. })));
        nodes.extend(self.specs(specs, |s| matches!(s, SpecClause::Modifies { .. })));
        nodes.extend(bounds);
        Node {
            finding: body.is_none().then_some((at, &LOOP_WITHOUT_BODY)),
            children: nodes,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn stmt(&self, stmt: &Stmt) -> Node {
        let nodes = match stmt {
            Stmt::Block(block) => return self.block(block),
            // A label is a part of its statement.
            Stmt::Label { stmt, .. } => return self.stmt(stmt),
            Stmt::ByProof { stmt, proof } => return self.proved(self.stmt(stmt), Some(proof)),
            Stmt::VarDecl { init, .. } => match init {
                Some(VarInit::Assign(rhs)) => return Node::new(vec![self.assign(&[], rhs)]),
                Some(VarInit::SuchThat { pred, .. }) => vec![self.expr(pred)],
                None => Vec::new(),
            },
            Stmt::Assign { lhs, rhs, .. } => return self.assign(lhs, rhs),
            Stmt::AssignSuchThat { lhs, predicate, .. } => {
                self.exprs(lhs.iter().chain([predicate]))
            }
            Stmt::CallOrExpr { expr, by_block, .. } => {
                return self.proved(self.expr(expr), by_block.as_ref());
            }
            Stmt::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let mut nodes = vec![self.block(then_branch)];
                nodes.extend(else_branch.iter().map(|stmt| self.stmt(stmt)));
                nodes.extend(self.vars(guard_vars));
                nodes.extend(self.exprs(cond));
                nodes
            }
            Stmt::IfCase { cases, .. } => {
                let bodies = cases.iter().flat_map(|(_, _, body, _)| self.stmts(body));
                let guards = cases.iter().map(|(_, guard, ..)| self.expr(guard));
                bodies.chain(guards).collect()
            }
            Stmt::While {
                cond,
                specs,
                body,
                span,
            } => {
                return self.loop_node(keyword(*span, 5), body.as_ref(), specs, self.exprs(cond));
            }
            Stmt::For {
                start,
                end,
                specs,
                body,
                span,
                ..
            } => {
                let bounds = self.exprs(std::iter::once(start).chain(end).map(AsRef::as_ref));
                return self.loop_node(keyword(*span, 3), body.as_ref(), specs, bounds);
            }
            Stmt::Match {
                scrutinee, cases, ..
            } => {
                let cases = cases.iter().map(|case| Node::new(self.stmts(&case.body)));
                std::iter::once(self.expr(scrutinee)).chain(cases).collect()
            }
            Stmt::Assert {
                attrs,
                expr,
                by_block,
                span,
                ..
            } => {
                let is_only = attrs.iter().any(|attr| attr.name == "only");
                let node = Node {
                    finding: is_only.then_some((keyword(*span, 6), &ASSERT_ONLY)),
                    children: self.with_attrs(attrs, Vec::new(), vec![self.expr(expr)]),
                };
                return self.proved(node, by_block.as_ref());
            }
            Stmt::Assume { attrs, expr, span } => {
                return Node {
                    finding: Some((keyword(*span, 6), assume(attrs))),
                    children: self.with_attrs(attrs, Vec::new(), vec![self.expr(expr)]),
                };
            }
            Stmt::Expect {
                attrs, expr, msg, ..
            } => self.with_attrs(
                attrs,
                Vec::new(),
                self.exprs(std::iter::once(expr).chain(msg)),
            ),
            Stmt::Calc { lines, .. } => self.calc(lines),
            Stmt::Forall {
                attrs,
                binders,
                range,
                ensures,
                body,
                span,
            } => {
                let range = || {
                    let mut nodes = self.vars(binders);
                    nodes.extend(self.exprs(range));
                    nodes
                };
                let mut exprs = Vec::new();
                for (attrs, expr) in ensures {
                    exprs.extend(self.attrs(attrs));
                    exprs.push(self.expr(expr));
                }
                if !ensures.is_empty() {
                    let terms: Vec<&Expr> = ensures.iter().map(|(_, expr)| expr).collect();
                    let quantifier = self.quantifier(QuantKind::Forall, attrs, &range, &terms);
                    exprs.push(Node::new(quantifier));
                }
                exprs.extend(range());
                let body_node = body.iter().map(|body| self.block(body)).collect();
                return Node {
                    finding: body
                        .is_none()
                        .then_some((keyword(*span, 6), &FORALL_WITHOUT_BODY)),
                    children: self.with_attrs(attrs, body_node, exprs),
                };
            }
            Stmt::Return { values, .. } | Stmt::Yield { values, .. } => {
                // The values are also in a hidden assignment to the results.
                let values = || self.exprs(values);
                std::iter::once(Node::new(values()))
                    .chain(values())
                    .collect()
            }
            Stmt::Modify {
                attrs,
                frames,
                body,
                ..
            } => {
                let body = body.iter().map(|body| self.block(body)).collect();
                self.with_attrs(attrs, body, self.frames(frames))
            }
            Stmt::Print { args, .. } => self.exprs(args),
            Stmt::Opaque { specs, body, .. } => {
                let mut nodes = vec![self.block(body)];
                nodes.extend(self.specs(specs, |_| true));
                nodes
            }
            Stmt::Reveal { .. }
            | Stmt::Hide { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::New(_)
            | Stmt::Skeleton(_) => Vec::new(),
        };
        Node::new(nodes)
    }

    /// The steps, the result, and the hints of a calculation.
    fn calc(&self, lines: &[CalcLine]) -> Vec<Node> {
        let mut nodes = Vec::new();
        for pair in lines.windows(2) {
            nodes.push(Node::new(self.exprs(pair.iter().map(|line| &line.expr))));
        }
        if let [first, .., last] = lines {
            nodes.push(Node::new(self.exprs([&first.expr, &last.expr])));
        }
        for line in lines {
            nodes.push(Node::new(
                line.hints.iter().map(|hint| self.block(hint)).collect(),
            ));
        }
        nodes
    }

    fn assign(&self, lhs: &[Expr], rhs: &[AssignRhs]) -> Node {
        let mut nodes = self.exprs(lhs);
        for rhs in rhs {
            match rhs {
                AssignRhs::Expr(expr) | AssignRhs::BindOrReturn(expr, _) => {
                    nodes.push(self.expr(expr));
                }
                AssignRhs::Havoc(_) => {}
                AssignRhs::New { dims, init, .. } => {
                    nodes.extend(self.exprs(dims.iter().chain(init)));
                }
                AssignRhs::Expect {
                    attrs,
                    kind,
                    expr,
                    msg,
                    op_span,
                    ..
                } => {
                    let children = self.exprs(std::iter::once(expr).chain(msg));
                    nodes.push(Node::new(self.attrs(attrs)));
                    let finding = (*kind == ExpectKind::Assume)
                        .then(|| (self.assume_keyword(*op_span), &ASSUME_AXIOM));
                    let node = Node { finding, children };
                    nodes.push(node);
                }
            }
        }
        Node::new(nodes)
    }

    /// The place of `assume` in `:- assume`.
    fn assume_keyword(&self, op_span: Span) -> Span {
        let offset = (self.sources.get(op_span.file))
            .and_then(|file| file.text.get(op_span.start as usize..))
            .and_then(|text| text.find("assume"))
            .and_then(|offset| u32::try_from(offset).ok())
            .unwrap_or_default();
        let start = op_span.start + offset;
        Span::new(op_span.file, start, start + 6)
    }

    fn exprs<'e>(&self, exprs: impl IntoIterator<Item = &'e Expr>) -> Vec<Node> {
        exprs.into_iter().map(|expr| self.expr(expr)).collect()
    }

    fn vars(&self, vars: &[BoundVar]) -> Vec<Node> {
        let exprs = vars
            .iter()
            .flat_map(|var| var.domain.iter().chain(&var.range));
        self.exprs(exprs)
    }

    /// A quantifier has its own parts, and then those of the quantifiers that Dafny makes of it.
    fn quantifier(
        &self,
        kind: QuantKind,
        attrs: &[Attribute],
        range: &dyn Fn() -> Vec<Node>,
        terms: &[&Expr],
    ) -> Vec<Node> {
        let mut nodes = self.attrs(attrs);
        nodes.extend(range());
        nodes.extend(self.exprs(terms.iter().copied()));
        nodes.extend(self.attrs(attrs));
        for part in terms.iter().flat_map(|term| split(kind, term)) {
            let mut copy = self.attrs(attrs);
            copy.extend(range());
            copy.extend(self.exprs(part));
            nodes.push(Node::new(copy));
        }
        nodes
    }

    #[allow(clippy::too_many_lines)]
    fn expr(&self, expr: &Expr) -> Node {
        let nodes = match expr {
            Expr::BoolLit(..)
            | Expr::IntLit(..)
            | Expr::RealLit(..)
            | Expr::StringLit(..)
            | Expr::CharLit(..)
            | Expr::Null(_)
            | Expr::This(_)
            | Expr::Ident(_)
            | Expr::Wildcard(_)
            | Expr::TypeAppliedIdent { .. } => Vec::new(),
            Expr::Tuple(elems, _)
            | Expr::SeqDisplay(elems, _)
            | Expr::SetDisplay { elems, .. }
            | Expr::MultisetDisplay { elems, .. } => self.exprs(elems),
            Expr::Ghost(expr, _)
            | Expr::Approximate(expr, _)
            | Expr::Paren(expr, _)
            | Expr::Cardinality(expr, _)
            | Expr::Allocated(expr, _)
            | Expr::Unary { expr, .. }
            | Expr::As { expr, .. }
            | Expr::Is { expr, .. }
            | Expr::Old { expr, .. }
            | Expr::Fresh { expr, .. }
            | Expr::Member { receiver: expr, .. }
            | Expr::TupleIndex { receiver: expr, .. }
            | Expr::NamedArg { value: expr, .. } => return self.expr(expr),
            Expr::SeqComprehension { len, init, .. } => vec![self.expr(len), self.expr(init)],
            Expr::MapDisplay { entries, .. } => {
                self.exprs(entries.iter().flat_map(|(key, value)| [key, value]))
            }
            Expr::SetComprehension {
                attrs,
                binders,
                range,
                term,
                map_val,
                ..
            } => {
                let mut nodes = self.attrs(attrs);
                nodes.extend(self.vars(binders));
                let parts = range.iter().chain(term).chain(map_val);
                nodes.extend(self.exprs(parts.map(AsRef::as_ref)));
                nodes
            }
            // The parser turns `a <== b` into `b ==> a`.
            Expr::Binary {
                op: BinOp::Explies,
                left,
                right,
                ..
            } => vec![self.expr(right), self.expr(left)],
            Expr::Binary { left, right, .. } => vec![self.expr(left), self.expr(right)],
            Expr::ChainedRel { first, ops, .. } => {
                // `a < b < c` is `a < b && b < c`.
                let operands: Vec<&Expr> = (std::iter::once(first.as_ref()))
                    .chain(ops.iter().map(|(_, operand)| operand))
                    .collect();
                (operands.windows(2))
                    .map(|pair| Node::new(self.exprs(pair.iter().copied())))
                    .collect()
            }
            Expr::MemLoc {
                receiver, indices, ..
            } => self.exprs(receiver.iter().map(AsRef::as_ref).chain(indices)),
            Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } => {
                self.exprs(std::iter::once(callee.as_ref()).chain(args))
            }
            Expr::Index {
                receiver, indices, ..
            } => self.exprs(std::iter::once(receiver.as_ref()).chain(indices)),
            Expr::IndexUpdate {
                receiver,
                index,
                value,
                ..
            } => vec![self.expr(receiver), self.expr(index), self.expr(value)],
            Expr::MultiIndexUpdate {
                receiver,
                indices,
                value,
                ..
            } => {
                let parts = std::iter::once(receiver.as_ref()).chain(indices);
                self.exprs(parts.chain([value.as_ref()]))
            }
            Expr::Slice {
                receiver,
                start,
                end,
                ..
            } => self.exprs((std::iter::once(receiver).chain(start).chain(end)).map(AsRef::as_ref)),
            Expr::SubseqLengths {
                receiver, lengths, ..
            } => self.exprs(std::iter::once(receiver.as_ref()).chain(lengths)),
            Expr::DatatypeUpdate {
                receiver, updates, ..
            } => {
                let values = updates.iter().map(|(_, value)| value);
                self.exprs(std::iter::once(receiver.as_ref()).chain(values))
            }
            Expr::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let mut nodes = self.vars(guard_vars);
                nodes.extend(self.exprs([cond, then_branch, else_branch].map(AsRef::as_ref)));
                nodes
            }
            Expr::Let {
                attrs, rhs, body, ..
            } => {
                let mut nodes = self.attrs(attrs);
                nodes.extend(self.exprs(rhs.iter().chain([body.as_ref()])));
                nodes
            }
            Expr::Match {
                scrutinee, cases, ..
            } => {
                let bodies = cases.iter().map(|case| &case.body);
                self.exprs(std::iter::once(scrutinee.as_ref()).chain(bodies))
            }
            Expr::Quantifier {
                kind,
                attrs,
                binders,
                range,
                body,
                ..
            } => {
                let range = || {
                    let mut nodes = self.vars(binders);
                    nodes.extend(self.exprs(range.as_deref()));
                    nodes
                };
                self.quantifier(*kind, attrs, &range, &[body])
            }
            Expr::Lambda { specs, body, .. } => {
                let mut nodes = vec![self.expr(body)];
                nodes.extend(self.specs(specs, |s| matches!(s, SpecClause::Requires { .. })));
                nodes.extend(self.specs(specs, |s| matches!(s, SpecClause::Reads { .. })));
                nodes
            }
            Expr::Unchanged { frames, .. } => self.frames(frames),
            Expr::StmtExpr { stmt, expr, .. } => vec![self.stmt(stmt), self.expr(expr)],
            Expr::PrefixEq { k, left, right, .. } => {
                vec![self.expr(k), self.expr(left), self.expr(right)]
            }
            Expr::PrefixCall {
                callee, k, args, ..
            } => self.exprs([callee.as_ref(), k.as_ref()].into_iter().chain(args)),
            Expr::New { dims, init, .. } => self.exprs(dims.iter().chain(init.as_deref())),
        };
        Node::new(nodes)
    }
}

fn assume(attrs: &[Attribute]) -> &'static Description {
    if attrs.iter().any(|attr| attr.name == "axiom") {
        &ASSUME_AXIOM
    } else {
        &ASSUME
    }
}

/// The operands of each quantifier that Dafny makes of a quantifier with the body `body`.
fn split(kind: QuantKind, body: &Expr) -> Vec<Vec<&Expr>> {
    match (kind, body) {
        (_, Expr::Paren(inner, _)) => split(kind, inner),
        (
            QuantKind::Forall,
            Expr::Binary {
                op: BinOp::And,
                left,
                right,
                ..
            },
        )
        | (
            QuantKind::Exists,
            Expr::Binary {
                op: BinOp::Or,
                left,
                right,
                ..
            },
        ) => [split(kind, left), split(kind, right)].concat(),
        (
            QuantKind::Forall,
            Expr::Binary {
                op: BinOp::Implies,
                left,
                right,
                ..
            },
        ) => (split(kind, right).into_iter())
            .map(|part| [vec![left.as_ref()], part].concat())
            .collect(),
        _ => vec![vec![body]],
    }
}
