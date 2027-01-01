//! Marks a copy of a declaration that a refining module takes from the module that it refines.
//!
//! Each arm names all fields, so that the compiler finds a new field that is not marked.
#![allow(clippy::match_same_arms, clippy::too_many_lines)]

use bayleaf_core::Span;

use crate::model::ast::{
    AssignRhs, Attribute, BinOp, BlockStmt, BoundVar, CalcLine, ClassDecl, ConstDecl, CtorName,
    DatatypeCtor, DatatypeDecl, DecreasesItem, ExportDecl, ExportItem, Expr, FieldDecl, FrameExpr,
    FunctionDecl, Ident, ImportDecl, IteratorDecl, MatchCaseExpr, MatchCaseStmt, MethodDecl,
    ModuleDecl, NewtypeDecl, Param, Pattern, SpecClause, Stmt, TopDecl, TraitDecl, TypeDecl,
    TypeExpr, TypeParam, TypeSynonymRhs, VarInit, Witness,
};

/// A part of the syntax tree that has locations.
pub trait Respan {
    /// Marks each location as a part of the copy `copy`. See [`Span::in_copy`].
    fn respan(&mut self, copy: u32);
}

impl Respan for Span {
    fn respan(&mut self, copy: u32) {
        *self = self.in_copy(copy);
    }
}

impl<T: Respan> Respan for Vec<T> {
    fn respan(&mut self, copy: u32) {
        for item in self {
            item.respan(copy);
        }
    }
}

impl<T: Respan> Respan for Option<T> {
    fn respan(&mut self, copy: u32) {
        if let Some(item) = self {
            item.respan(copy);
        }
    }
}

impl<T: Respan> Respan for Box<T> {
    fn respan(&mut self, copy: u32) {
        (**self).respan(copy);
    }
}

impl<A: Respan, B: Respan> Respan for (A, B) {
    fn respan(&mut self, copy: u32) {
        self.0.respan(copy);
        self.1.respan(copy);
    }
}

impl Respan for BinOp {
    fn respan(&mut self, _: u32) {}
}

impl<A: Respan, B: Respan, C: Respan, D: Respan> Respan for (A, B, C, D) {
    fn respan(&mut self, copy: u32) {
        self.0.respan(copy);
        self.1.respan(copy);
        self.2.respan(copy);
        self.3.respan(copy);
    }
}

macro_rules! respan_struct {
    ($name:ident { $($field:ident),* } keep { $($keep:ident),* }) => {
        impl Respan for $name {
            fn respan(&mut self, copy: u32) {
                let Self { $($field,)* $($keep: _,)* } = self;
                $($field.respan(copy);)*
            }
        }
    };
}

respan_struct!(Ident { span } keep { name });
respan_struct!(Attribute { args, span } keep { name, is_at_attr, error_message });
respan_struct!(ModuleDecl { attrs, name, refines, decls, span } keep { is_abstract, is_replaceable, is_replaces });
respan_struct!(ImportDecl { attrs, local_name, target, export_sets, span } keep { opened, is_abstract });
respan_struct!(ExportDecl { attrs, name, extends, provides, reveals, span } keep { is_refining });
respan_struct!(ExportItem { path, span } keep { all_members });
respan_struct!(CtorName { name, type_args } keep {});
respan_struct!(TypeParam { name, bounds, span } keep { variance, is_permissive, characteristics });
respan_struct!(Param { attrs, name, ty, default, span } keep { is_ghost, is_new, is_older });
respan_struct!(DatatypeCtor { attrs, name, params, span } keep { is_ghost });
respan_struct!(DatatypeDecl { attrs, name, type_params, extends, ctors, members, span } keep { is_codatatype, is_refining });
respan_struct!(ClassDecl { attrs, name, type_params, extends, members, span } keep { is_refining });
respan_struct!(TraitDecl { attrs, name, type_params, extends, members, span } keep { is_refining });
respan_struct!(TypeDecl { attrs, name, type_params, extends, rhs, members, span } keep { is_opaque, is_refining, characteristics });
respan_struct!(NewtypeDecl { attrs, name, type_params, base, extends, constraint_binder, constraint, witness, members, span } keep { is_refining });
respan_struct!(ConstDecl { attrs, name, ty, init, span } keep { is_static, is_ghost, is_opaque });
respan_struct!(FieldDecl { attrs, names, span } keep { is_ghost });
respan_struct!(FunctionDecl { attrs, name, type_params, params, return_name, return_type, k_type, specs, body, by_method, by_span, span } keep { is_static, is_ghost, is_opaque, is_refining, kind });
respan_struct!(MethodDecl { attrs, name, type_params, params, returns, k_type, specs, body, span } keep { is_static, is_ghost, is_opaque, is_refining, kind });
respan_struct!(IteratorDecl { attrs, name, type_params, params, yields, specs, body, span } keep { is_refining });
respan_struct!(BlockStmt { stmts, span } keep {  });
respan_struct!(MatchCaseStmt { attrs, pattern, body, span } keep {  });
respan_struct!(CalcLine { expr, op_k, hints } keep { op });
respan_struct!(BoundVar { attrs, name, ty, domain, range, span } keep { destruct_path });
respan_struct!(MatchCaseExpr { attrs, pattern, body, span } keep {  });

impl Respan for TopDecl {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Module(x0) => {
                x0.respan(copy);
            }
            Self::Import(x0) => {
                x0.respan(copy);
            }
            Self::Export(x0) => {
                x0.respan(copy);
            }
            Self::Datatype(x0) => {
                x0.respan(copy);
            }
            Self::Class(x0) => {
                x0.respan(copy);
            }
            Self::Trait(x0) => {
                x0.respan(copy);
            }
            Self::TypeDecl(x0) => {
                x0.respan(copy);
            }
            Self::Newtype(x0) => {
                x0.respan(copy);
            }
            Self::Const(x0) => {
                x0.respan(copy);
            }
            Self::Field(x0) => {
                x0.respan(copy);
            }
            Self::Function(x0) => {
                x0.respan(copy);
            }
            Self::Method(x0) => {
                x0.respan(copy);
            }
            Self::Iterator(x0) => {
                x0.respan(copy);
            }
        }
    }
}

impl Respan for TypeSynonymRhs {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Synonym(x0) => {
                x0.respan(copy);
            }
            Self::Subset {
                binder,
                base,
                constraint,
                witness,
            } => {
                binder.respan(copy);
                base.respan(copy);
                constraint.respan(copy);
                witness.respan(copy);
            }
        }
    }
}

impl Respan for Witness {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Expr { expr, .. } => {
                expr.respan(copy);
            }
            Self::Star => {}
        }
    }
}

impl Respan for TypeExpr {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Primitive(_, x1) => {
                x1.respan(copy);
            }
            Self::Named { path, args, span } => {
                path.respan(copy);
                args.respan(copy);
                span.respan(copy);
            }
            Self::Tuple { elems, span, .. } => {
                elems.respan(copy);
                span.respan(copy);
            }
            Self::Arrow {
                params, ret, span, ..
            } => {
                params.respan(copy);
                ret.respan(copy);
                span.respan(copy);
            }
            Self::Infer(x0) => {
                x0.respan(copy);
            }
        }
    }
}

impl Respan for SpecClause {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Requires {
                attrs,
                label,
                expr,
                span,
                ..
            } => {
                attrs.respan(copy);
                label.respan(copy);
                expr.respan(copy);
                span.respan(copy);
            }
            Self::Ensures {
                attrs,
                expr,
                origin,
                span,
                ..
            } => {
                attrs.respan(copy);
                expr.respan(copy);
                origin.respan(copy);
                span.respan(copy);
            }
            Self::Reads {
                attrs,
                frames,
                span,
                ..
            } => {
                attrs.respan(copy);
                frames.respan(copy);
                span.respan(copy);
            }
            Self::Modifies {
                attrs,
                frames,
                span,
            } => {
                attrs.respan(copy);
                frames.respan(copy);
                span.respan(copy);
            }
            Self::Decreases { attrs, items, span } => {
                attrs.respan(copy);
                items.respan(copy);
                span.respan(copy);
            }
            Self::Invariant { attrs, expr, span } => {
                attrs.respan(copy);
                expr.respan(copy);
                span.respan(copy);
            }
        }
    }
}

impl Respan for FrameExpr {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Star(x0) | Self::StarStar(x0) => {
                x0.respan(copy);
            }
            Self::Backtick(x0) => {
                x0.respan(copy);
            }
            Self::Expr(x0) => {
                x0.respan(copy);
            }
        }
    }
}

impl Respan for DecreasesItem {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Star(x0) => {
                x0.respan(copy);
            }
            Self::Expr(x0) => {
                x0.respan(copy);
            }
        }
    }
}

impl Respan for Stmt {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Block(x0) => {
                x0.respan(copy);
            }
            Self::VarDecl {
                attrs,
                vars,
                init,
                span,
                ..
            } => {
                attrs.respan(copy);
                vars.respan(copy);
                init.respan(copy);
                span.respan(copy);
            }
            Self::ByProof { stmt, proof } => {
                stmt.respan(copy);
                proof.respan(copy);
            }
            Self::Assign { lhs, op, rhs, span } => {
                op.respan(copy);
                lhs.respan(copy);
                rhs.respan(copy);
                span.respan(copy);
            }
            Self::AssignSuchThat {
                lhs,
                op,
                attrs,
                assume,
                predicate,
                op_span,
                span,
            } => {
                op.respan(copy);
                assume.respan(copy);
                lhs.respan(copy);
                attrs.respan(copy);
                predicate.respan(copy);
                op_span.respan(copy);
                span.respan(copy);
            }
            Self::CallOrExpr {
                expr,
                by_block,
                span,
            } => {
                expr.respan(copy);
                by_block.respan(copy);
                span.respan(copy);
            }
            Self::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                span,
                ..
            } => {
                guard_vars.respan(copy);
                cond.respan(copy);
                then_branch.respan(copy);
                else_branch.respan(copy);
                span.respan(copy);
            }
            Self::IfCase { cases, span } => {
                cases.respan(copy);
                span.respan(copy);
            }
            Self::While {
                cond,
                specs,
                body,
                span,
            } => {
                cond.respan(copy);
                specs.respan(copy);
                body.respan(copy);
                span.respan(copy);
            }
            Self::For {
                var,
                start,
                end,
                specs,
                body,
                span,
                ..
            } => {
                var.respan(copy);
                start.respan(copy);
                end.respan(copy);
                specs.respan(copy);
                body.respan(copy);
                span.respan(copy);
            }
            Self::Match {
                scrutinee,
                cases,
                span,
            } => {
                scrutinee.respan(copy);
                cases.respan(copy);
                span.respan(copy);
            }
            Self::Assert {
                attrs,
                label,
                expr,
                by_block,
                span,
            } => {
                attrs.respan(copy);
                label.respan(copy);
                expr.respan(copy);
                by_block.respan(copy);
                span.respan(copy);
            }
            Self::Assume { attrs, expr, span } => {
                attrs.respan(copy);
                expr.respan(copy);
                span.respan(copy);
            }
            Self::Expect {
                attrs,
                expr,
                msg,
                by_block,
                span,
            } => {
                attrs.respan(copy);
                expr.respan(copy);
                msg.respan(copy);
                by_block.respan(copy);
                span.respan(copy);
            }
            Self::Reveal { targets, span } => {
                targets.respan(copy);
                span.respan(copy);
            }
            Self::Hide { targets, span } => {
                targets.respan(copy);
                span.respan(copy);
            }
            Self::Calc {
                op_k, lines, span, ..
            } => {
                op_k.respan(copy);
                lines.respan(copy);
                span.respan(copy);
            }
            Self::Forall {
                attrs,
                binders,
                range,
                ensures,
                body,
                span,
            } => {
                attrs.respan(copy);
                binders.respan(copy);
                range.respan(copy);
                ensures.respan(copy);
                body.respan(copy);
                span.respan(copy);
            }
            Self::Return { values, span } => {
                values.respan(copy);
                span.respan(copy);
            }
            Self::Yield { values, span } => {
                values.respan(copy);
                span.respan(copy);
            }
            Self::Break { label, span, .. } => {
                label.respan(copy);
                span.respan(copy);
            }
            Self::Continue { label, span, .. } => {
                label.respan(copy);
                span.respan(copy);
            }
            Self::Label { label, stmt, span } => {
                label.respan(copy);
                stmt.respan(copy);
                span.respan(copy);
            }
            Self::Modify {
                attrs,
                frames,
                body,
                span,
            } => {
                attrs.respan(copy);
                frames.respan(copy);
                body.respan(copy);
                span.respan(copy);
            }
            Self::Print { args, span } => {
                args.respan(copy);
                span.respan(copy);
            }
            Self::Opaque { specs, body, span } => {
                specs.respan(copy);
                body.respan(copy);
                span.respan(copy);
            }
            Self::New(x0) => {
                x0.respan(copy);
            }
            Self::Skeleton(x0) => {
                x0.respan(copy);
            }
        }
    }
}

impl Respan for VarInit {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Assign(x0) => {
                x0.respan(copy);
            }
            Self::SuchThat {
                op,
                attrs,
                assume,
                pred,
                op_span,
            } => {
                op.respan(copy);
                assume.respan(copy);
                attrs.respan(copy);
                pred.respan(copy);
                op_span.respan(copy);
            }
        }
    }
}

impl Respan for AssignRhs {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Expr(x0) => {
                x0.respan(copy);
            }
            Self::Havoc(x0) => {
                x0.respan(copy);
            }
            Self::New {
                attrs,
                ty,
                ctor,
                dims,
                init,
                span,
                assign_span,
            } => {
                attrs.respan(copy);
                ty.respan(copy);
                ctor.respan(copy);
                dims.respan(copy);
                init.respan(copy);
                span.respan(copy);
                assign_span.respan(copy);
            }
            Self::Expect {
                attrs,
                expr,
                msg,
                op_span,
                span,
                ..
            } => {
                attrs.respan(copy);
                expr.respan(copy);
                msg.respan(copy);
                op_span.respan(copy);
                span.respan(copy);
            }
            Self::BindOrReturn(x0, op_span) => {
                x0.respan(copy);
                op_span.respan(copy);
            }
        }
    }
}

impl Respan for Pattern {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::Wildcard(x0) => {
                x0.respan(copy);
            }
            Self::Ident(x0) => {
                x0.respan(copy);
            }
            Self::Lit(x0) => {
                x0.respan(copy);
            }
            Self::Ctor {
                path, args, span, ..
            } => {
                path.respan(copy);
                args.respan(copy);
                span.respan(copy);
            }
            Self::Tuple { elems, span } => {
                elems.respan(copy);
                span.respan(copy);
            }
            Self::Or { left, right, span } => {
                left.respan(copy);
                right.respan(copy);
                span.respan(copy);
            }
            Self::Typed { inner, ty, span } => {
                inner.respan(copy);
                ty.respan(copy);
                span.respan(copy);
            }
        }
    }
}

impl Respan for Expr {
    fn respan(&mut self, copy: u32) {
        match self {
            Self::BoolLit(_, x1) => {
                x1.respan(copy);
            }
            Self::IntLit(_, x1) => {
                x1.respan(copy);
            }
            Self::RealLit(_, x1) => {
                x1.respan(copy);
            }
            Self::Approximate(x0, x1) => {
                x0.respan(copy);
                x1.respan(copy);
            }
            Self::StringLit(_, _, x2) => {
                x2.respan(copy);
            }
            Self::CharLit(_, _, x2) => {
                x2.respan(copy);
            }
            Self::Null(x0) => {
                x0.respan(copy);
            }
            Self::This(x0) => {
                x0.respan(copy);
            }
            Self::Ident(x0) => {
                x0.respan(copy);
            }
            Self::Wildcard(x0) => {
                x0.respan(copy);
            }
            Self::Tuple(x0, x1) => {
                x0.respan(copy);
                x1.respan(copy);
            }
            Self::Ghost(x0, x1) => {
                x0.respan(copy);
                x1.respan(copy);
            }
            Self::Paren(x0, x1) => {
                x0.respan(copy);
                x1.respan(copy);
            }
            Self::SeqDisplay(x0, x1) => {
                x0.respan(copy);
                x1.respan(copy);
            }
            Self::SeqComprehension { len, init, span } => {
                len.respan(copy);
                init.respan(copy);
                span.respan(copy);
            }
            Self::SetDisplay { elems, span, .. } => {
                elems.respan(copy);
                span.respan(copy);
            }
            Self::MultisetDisplay { elems, span } => {
                elems.respan(copy);
                span.respan(copy);
            }
            Self::MapDisplay { entries, span, .. } => {
                entries.respan(copy);
                span.respan(copy);
            }
            Self::SetComprehension {
                attrs,
                binders,
                range,
                term,
                map_val,
                span,
                ..
            } => {
                attrs.respan(copy);
                binders.respan(copy);
                range.respan(copy);
                term.respan(copy);
                map_val.respan(copy);
                span.respan(copy);
            }
            Self::Cardinality(x0, x1) => {
                x0.respan(copy);
                x1.respan(copy);
            }
            Self::Unary { expr, span, .. } => {
                expr.respan(copy);
                span.respan(copy);
            }
            Self::Binary {
                left, right, span, ..
            } => {
                left.respan(copy);
                right.respan(copy);
                span.respan(copy);
            }
            Self::ChainedRel { first, ops, span } => {
                first.respan(copy);
                ops.respan(copy);
                span.respan(copy);
            }
            Self::As {
                expr,
                ty,
                op_span,
                span,
            } => {
                expr.respan(copy);
                ty.respan(copy);
                op_span.respan(copy);
                span.respan(copy);
            }
            Self::Is {
                expr,
                ty,
                op_span,
                span,
            } => {
                expr.respan(copy);
                ty.respan(copy);
                op_span.respan(copy);
                span.respan(copy);
            }
            Self::Member {
                receiver,
                member,
                type_args,
                span,
            } => {
                receiver.respan(copy);
                member.respan(copy);
                type_args.respan(copy);
                span.respan(copy);
            }
            Self::MemLoc {
                receiver,
                field,
                indices,
                span,
            } => {
                receiver.respan(copy);
                field.respan(copy);
                indices.respan(copy);
                span.respan(copy);
            }
            Self::TupleIndex { receiver, span, .. } => {
                receiver.respan(copy);
                span.respan(copy);
            }
            Self::Call {
                at_label,
                callee,
                type_args,
                args,
                open,
                span,
            } => {
                at_label.respan(copy);
                open.respan(copy);
                callee.respan(copy);
                type_args.respan(copy);
                args.respan(copy);
                span.respan(copy);
            }
            Self::Apply {
                callee,
                args,
                open,
                span,
            } => {
                open.respan(copy);
                callee.respan(copy);
                args.respan(copy);
                span.respan(copy);
            }
            Self::Index {
                receiver,
                indices,
                span,
            } => {
                receiver.respan(copy);
                indices.respan(copy);
                span.respan(copy);
            }
            Self::IndexUpdate {
                receiver,
                index,
                value,
                span,
            } => {
                receiver.respan(copy);
                index.respan(copy);
                value.respan(copy);
                span.respan(copy);
            }
            Self::MultiIndexUpdate {
                receiver,
                indices,
                value,
                span,
            } => {
                receiver.respan(copy);
                indices.respan(copy);
                value.respan(copy);
                span.respan(copy);
            }
            Self::Slice {
                receiver,
                start,
                end,
                span,
            } => {
                receiver.respan(copy);
                start.respan(copy);
                end.respan(copy);
                span.respan(copy);
            }
            Self::SubseqLengths {
                receiver,
                lengths,
                span,
                ..
            } => {
                receiver.respan(copy);
                lengths.respan(copy);
                span.respan(copy);
            }
            Self::DatatypeUpdate {
                receiver,
                updates,
                span,
            } => {
                receiver.respan(copy);
                updates.respan(copy);
                span.respan(copy);
            }
            Self::If {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                span,
            } => {
                guard_vars.respan(copy);
                cond.respan(copy);
                then_branch.respan(copy);
                else_branch.respan(copy);
                span.respan(copy);
            }
            Self::Let {
                attrs,
                vars,
                rhs,
                body,
                span,
                ..
            } => {
                attrs.respan(copy);
                vars.respan(copy);
                rhs.respan(copy);
                body.respan(copy);
                span.respan(copy);
            }
            Self::Match {
                scrutinee,
                cases,
                span,
            } => {
                scrutinee.respan(copy);
                cases.respan(copy);
                span.respan(copy);
            }
            Self::Quantifier {
                attrs,
                binders,
                range,
                body,
                span,
                ..
            } => {
                attrs.respan(copy);
                binders.respan(copy);
                range.respan(copy);
                body.respan(copy);
                span.respan(copy);
            }
            Self::Lambda {
                params,
                specs,
                body,
                span,
            } => {
                params.respan(copy);
                specs.respan(copy);
                body.respan(copy);
                span.respan(copy);
            }
            Self::Old {
                at_label,
                expr,
                span,
            } => {
                at_label.respan(copy);
                expr.respan(copy);
                span.respan(copy);
            }
            Self::Fresh {
                at_label,
                expr,
                span,
            } => {
                at_label.respan(copy);
                expr.respan(copy);
                span.respan(copy);
            }
            Self::Allocated(x0, x1) => {
                x0.respan(copy);
                x1.respan(copy);
            }
            Self::Unchanged {
                at_label,
                frames,
                span,
            } => {
                at_label.respan(copy);
                frames.respan(copy);
                span.respan(copy);
            }
            Self::StmtExpr { stmt, expr, span } => {
                stmt.respan(copy);
                expr.respan(copy);
                span.respan(copy);
            }
            Self::NamedArg { name, value, span } => {
                name.respan(copy);
                value.respan(copy);
                span.respan(copy);
            }
            Self::TypeAppliedIdent {
                ident,
                type_args,
                span,
            } => {
                ident.respan(copy);
                type_args.respan(copy);
                span.respan(copy);
            }
            Self::PrefixEq {
                k,
                left,
                right,
                span,
                ..
            } => {
                k.respan(copy);
                left.respan(copy);
                right.respan(copy);
                span.respan(copy);
            }
            Self::PrefixCall {
                callee,
                type_args,
                k,
                args,
                open,
                span,
            } => {
                open.respan(copy);
                callee.respan(copy);
                type_args.respan(copy);
                k.respan(copy);
                args.respan(copy);
                span.respan(copy);
            }
            Self::New {
                attrs,
                ty,
                ctor,
                dims,
                init,
                span,
                assign_span,
            } => {
                attrs.respan(copy);
                ty.respan(copy);
                ctor.respan(copy);
                dims.respan(copy);
                init.respan(copy);
                span.respan(copy);
                assign_span.respan(copy);
            }
        }
    }
}
