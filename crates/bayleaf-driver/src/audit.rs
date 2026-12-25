use std::fmt::Write as _;
use std::io;

use bayleaf_core::{AuditReportFormat, DafnyOptions, ExitValue, SourceMap, Span};
use bayleaf_syntax::{
    AssignRhs, Attribute, BlockStmt, DatatypeDecl, DecreasesItem, ExpectKind, Expr, FrameExpr,
    FunctionDecl, IteratorDecl, MethodDecl, ModuleDecl, NewtypeDecl, Program, SpecClause, Stmt,
    TopDecl, VarInit,
};

use crate::pipeline::{
    escape_html, format_location, load_and_parse, resolve_loaded, write_file_creating_parents,
};

#[derive(Debug, Clone)]
struct AuditFinding {
    span: Span,
    symbol: String,
    category: &'static str,
    message: &'static str,
    mitigation: &'static str,
}

const BODYLESS_MITIGATION: &str = concat!(
    "Provide a body to prove the postcondition or mark it intentionally with `{",
    ":axiom}` or `{",
    ":extern}`"
);

#[derive(Debug, Clone)]
struct AuditContext {
    module_prefix: String,
    in_abstract_module: bool,
    in_trait: bool,
}

/// Run the `bayleaf audit` command.
pub fn run_audit(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let program = match load_and_parse(opts, stdin_override, stdout, "<input>") {
        Ok(p) => p,
        Err(exit) => return exit,
    };

    if let Err(exit) = resolve_loaded(&program, opts, stdout) {
        return exit;
    }

    let mut findings = Vec::new();
    let root_ctx = AuditContext {
        module_prefix: String::new(),
        in_abstract_module: false,
        in_trait: false,
    };

    for unit in &program.loaded.units {
        if unit.is_library || (!unit.is_root && !opts.verify_included_files) {
            continue;
        }
        audit_program(&unit.program, &root_ctx, &mut findings);
    }

    findings.retain(|f| {
        let allowed_axiom = opts.allow_axioms
            && matches!(
                f.category,
                "Axiom" | "AssumeStatement" | "AssumptionVariable" | "BodylessWithPostcondition"
            );
        let allowed_extern = opts.allow_external_contracts && f.category == "Extern";
        !(allowed_axiom || allowed_extern)
    });

    let report = render_audit_report(&findings, &program.sources, opts);
    if let Some(report_path) = &opts.audit_report_file {
        if let Err(err) = write_file_creating_parents(report_path, &report) {
            let _ = writeln!(
                stdout,
                "Error writing audit report '{}': {err}",
                report_path.display()
            );
            return ExitValue::PreprocessingError;
        }
    } else {
        let _ = stdout.write_all(report.as_bytes());
    }

    ExitValue::Success
}

fn audit_program(program: &Program, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    for decl in &program.decls {
        audit_top_decl(decl, ctx, out);
    }
}

fn audit_top_decl(decl: &TopDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    match decl {
        TopDecl::Module(m) => audit_module_decl(m, ctx, out),
        TopDecl::Datatype(d) => audit_datatype_decl(d, ctx, out),
        TopDecl::Class(c) => {
            let sym = declare(ctx, &c.name.name, &c.attrs, out);
            audit_members(&c.members, ctx, sym, false, out);
        }
        TopDecl::Trait(t) => {
            let sym = declare(ctx, &t.name.name, &t.attrs, out);
            audit_members(&t.members, ctx, sym, true, out);
        }
        TopDecl::TypeDecl(t) => {
            let sym = declare(ctx, &t.name.name, &t.attrs, out);
            audit_members(&t.members, ctx, sym, false, out);
        }
        TopDecl::Newtype(n) => audit_newtype_decl(n, ctx, out),
        TopDecl::Const(c) => {
            let sym = declare(ctx, &c.name.name, &c.attrs, out);
            audit_exprs(&c.init, &sym, out);
        }
        TopDecl::Field(f) => {
            let names: Vec<&str> = f.names.iter().map(|(id, _)| id.name.as_str()).collect();
            declare(ctx, &names.join(", "), &f.attrs, out);
        }
        TopDecl::Function(f) => audit_function_decl(f, ctx, out),
        TopDecl::Method(m) => audit_method_decl(m, ctx, out),
        TopDecl::Iterator(i) => audit_iterator_decl(i, ctx, out),
        TopDecl::Import(i) => {
            declare(ctx, "<import>", &i.attrs, out);
        }
        TopDecl::Export(_) => {}
    }
}

/// Qualify `name` in `ctx`, audit its attributes, and return the qualified symbol.
fn declare(
    ctx: &AuditContext,
    name: &str,
    attrs: &[Attribute],
    out: &mut Vec<AuditFinding>,
) -> String {
    let sym = qualify_sym(ctx, name);
    check_attrs(attrs, &sym, out);
    sym
}

fn audit_members(
    members: &[TopDecl],
    ctx: &AuditContext,
    sym: String,
    in_trait: bool,
    out: &mut Vec<AuditFinding>,
) {
    let child_ctx = AuditContext {
        module_prefix: sym,
        in_abstract_module: ctx.in_abstract_module,
        in_trait,
    };
    for member in members {
        audit_top_decl(member, &child_ctx, out);
    }
}

fn audit_module_decl(m: &ModuleDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let mod_name: Vec<&str> = m.name.iter().map(|id| id.name.as_str()).collect();
    let child_ctx = AuditContext {
        module_prefix: declare(ctx, &mod_name.join("."), &m.attrs, out),
        in_abstract_module: ctx.in_abstract_module || m.is_abstract,
        in_trait: ctx.in_trait,
    };
    for sub in &m.decls {
        audit_top_decl(sub, &child_ctx, out);
    }
}

fn audit_datatype_decl(d: &DatatypeDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = declare(ctx, &d.name.name, &d.attrs, out);
    for ctor in &d.ctors {
        check_attrs(&ctor.attrs, &format!("{sym}.{}", ctor.name.name), out);
    }
    audit_members(&d.members, ctx, sym, false, out);
}

fn audit_newtype_decl(n: &NewtypeDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = declare(ctx, &n.name.name, &n.attrs, out);
    audit_exprs(&n.constraint, &sym, out);
    audit_members(&n.members, ctx, sym, false, out);
}

/// A bodyless declaration whose `ensures` is trusted without an explicit opt-in.
fn assumes_postcondition(ctx: &AuditContext, attrs: &[Attribute], specs: &[SpecClause]) -> bool {
    !ctx.in_abstract_module
        && !ctx.in_trait
        && !has_trusted_bodyless_attr(attrs)
        && specs
            .iter()
            .any(|s| matches!(s, SpecClause::Ensures { .. }))
}

fn audit_function_decl(f: &FunctionDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = declare(ctx, &f.name.name, &f.attrs, out);
    audit_specs(&f.specs, &sym, out);

    if f.body.is_none() && f.by_method.is_none() && assumes_postcondition(ctx, &f.attrs, &f.specs) {
        report(
            out,
            f.span,
            &sym,
            "BodylessWithPostcondition",
            "Bodyless function/predicate has an `ensures` postcondition assumed without proof",
            BODYLESS_MITIGATION,
        );
    }

    if let Some(body) = &f.body {
        audit_expr(body, &sym, out);
    }
    if let Some(by_m) = &f.by_method {
        audit_block(by_m, &sym, out);
    }
}

fn audit_method_decl(m: &MethodDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let name = m
        .name
        .as_ref()
        .map_or("<constructor>", |id| id.name.as_str());
    let sym = declare(ctx, name, &m.attrs, out);
    audit_specs(&m.specs, &sym, out);

    if m.body.is_none() && assumes_postcondition(ctx, &m.attrs, &m.specs) {
        report(
            out,
            m.span,
            &sym,
            "BodylessWithPostcondition",
            "Bodyless method/lemma has an `ensures` postcondition assumed without proof",
            BODYLESS_MITIGATION,
        );
    }

    if let Some(body) = &m.body {
        audit_block(body, &sym, out);
    }
}

fn audit_iterator_decl(i: &IteratorDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = declare(ctx, &i.name.name, &i.attrs, out);
    audit_specs(&i.specs, &sym, out);
    if let Some(body) = &i.body {
        audit_block(body, &sym, out);
    }
}

fn report(
    out: &mut Vec<AuditFinding>,
    span: Span,
    sym: &str,
    category: &'static str,
    message: &'static str,
    mitigation: &'static str,
) {
    out.push(AuditFinding {
        span,
        symbol: sym.to_owned(),
        category,
        message,
        mitigation,
    });
}

fn check_attrs(attrs: &[Attribute], sym: &str, out: &mut Vec<AuditFinding>) {
    for attr in attrs {
        let finding = match attr.name.as_str() {
            "axiom" => Some((
                "Axiom",
                concat!("Declaration has `{", ":axiom}` attribute"),
                "Prove the declaration with a body or isolate trusted axioms",
            )),
            "extern" => Some((
                "Extern",
                concat!("Declaration has `{", ":extern}` attribute"),
                "Audit the external implementation against its Dafny specification",
            )),
            "verify" if is_false_attr(attr) => Some((
                "Unverified",
                concat!("Verification is disabled with `{", ":verify false}`"),
                concat!("Remove `{", ":verify false}` and verify the declaration"),
            )),
            "assumption" => Some((
                "AssumptionVariable",
                concat!("Variable has `{", ":assumption}` attribute"),
                concat!("Replace `{", ":assumption}` with verified proof steps"),
            )),
            _ => None,
        };
        if let Some((category, message, mitigation)) = finding {
            report(out, attr.span, sym, category, message, mitigation);
        }
        audit_exprs(&attr.args, sym, out);
    }
}

fn is_false_attr(attr: &Attribute) -> bool {
    matches!(attr.args.first(), Some(Expr::BoolLit(false, _)))
}

fn has_trusted_bodyless_attr(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.name == "axiom" || a.name == "extern" || (a.name == "verify" && is_false_attr(a))
    })
}

fn audit_frames(frames: &[FrameExpr], sym: &str, out: &mut Vec<AuditFinding>) {
    for frame in frames {
        if let FrameExpr::Expr(expr) = frame {
            audit_expr(expr, sym, out);
        }
    }
}

fn audit_specs(specs: &[SpecClause], sym: &str, out: &mut Vec<AuditFinding>) {
    for spec in specs {
        match spec {
            SpecClause::Requires {
                attrs,
                is_free,
                expr,
                span,
                ..
            } => {
                check_attrs(attrs, sym, out);
                if *is_free {
                    report(
                        out,
                        *span,
                        sym,
                        "FreeClause",
                        "`free requires` clause is assumed at entry without caller obligation",
                        "Remove `free` and prove the precondition at call sites",
                    );
                }
                audit_expr(expr, sym, out);
            }
            SpecClause::Ensures {
                attrs,
                is_free,
                expr,
                span,
                ..
            } => {
                check_attrs(attrs, sym, out);
                if *is_free {
                    report(
                        out,
                        *span,
                        sym,
                        "FreeClause",
                        "`free ensures` clause is assumed without proof",
                        "Remove `free` and prove the postcondition",
                    );
                }
                audit_expr(expr, sym, out);
            }
            SpecClause::Decreases { attrs, items, .. } => {
                check_attrs(attrs, sym, out);
                for item in items {
                    match item {
                        DecreasesItem::Star(star_span) => report(
                            out,
                            *star_span,
                            sym,
                            "NonTermination",
                            "`decreases *` disables termination verification",
                            "Provide an explicit decreasing metric or verify termination",
                        ),
                        DecreasesItem::Expr(expr) => audit_expr(expr, sym, out),
                    }
                }
            }
            SpecClause::Invariant { attrs, expr, .. } => {
                check_attrs(attrs, sym, out);
                audit_expr(expr, sym, out);
            }
            SpecClause::Reads { attrs, frames, .. }
            | SpecClause::Modifies { attrs, frames, .. } => {
                check_attrs(attrs, sym, out);
                audit_frames(frames, sym, out);
            }
        }
    }
}

fn audit_block(block: &BlockStmt, sym: &str, out: &mut Vec<AuditFinding>) {
    audit_stmts(&block.stmts, sym, out);
}

fn audit_stmts(stmts: &[Stmt], sym: &str, out: &mut Vec<AuditFinding>) {
    for stmt in stmts {
        audit_stmt(stmt, sym, out);
    }
}

fn audit_exprs<'a>(
    exprs: impl IntoIterator<Item = &'a Expr>,
    sym: &str,
    out: &mut Vec<AuditFinding>,
) {
    for expr in exprs {
        audit_expr(expr, sym, out);
    }
}

#[allow(clippy::too_many_lines)]
fn audit_stmt(stmt: &Stmt, sym: &str, out: &mut Vec<AuditFinding>) {
    match stmt {
        Stmt::Block(b) => audit_block(b, sym, out),
        Stmt::VarDecl { attrs, init, .. } => {
            check_attrs(attrs, sym, out);
            if let Some(var_init) = init {
                match var_init {
                    VarInit::Assign(rhss) => {
                        for rhs in rhss {
                            audit_assign_rhs(rhs, sym, out);
                        }
                    }
                    VarInit::SuchThat {
                        attrs,
                        assume,
                        pred,
                        ..
                    } => {
                        check_attrs(attrs, sym, out);
                        if assume.is_some() {
                            report(
                                out,
                                stmt.span(),
                                sym,
                                "AssumeStatement",
                                "`:| assume` skips existence proof for variable binding",
                                "Remove `assume` and prove witness existence",
                            );
                        }
                        audit_expr(pred, sym, out);
                    }
                }
            }
        }
        Stmt::Assign { lhs, rhs, .. } => {
            audit_exprs(lhs, sym, out);
            for r in rhs {
                audit_assign_rhs(r, sym, out);
            }
        }
        Stmt::AssignSuchThat {
            lhs,
            attrs,
            assume,
            predicate,
            span,
            ..
        } => {
            check_attrs(attrs, sym, out);
            if assume.is_some() {
                report(
                    out,
                    *span,
                    sym,
                    "AssumeStatement",
                    "`:| assume` skips existence proof for assignment",
                    "Remove `assume` and prove witness existence",
                );
            }
            audit_exprs(lhs, sym, out);
            audit_expr(predicate, sym, out);
        }
        Stmt::CallOrExpr { expr, by_block, .. } => {
            audit_expr(expr, sym, out);
            if let Some(b) = by_block {
                audit_block(b, sym, out);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            audit_exprs(cond, sym, out);
            audit_block(then_branch, sym, out);
            if let Some(el) = else_branch {
                audit_stmt(el, sym, out);
            }
        }
        Stmt::IfCase { cases, .. } => {
            for (_, g, body, _) in cases {
                audit_expr(g, sym, out);
                audit_stmts(body, sym, out);
            }
        }
        Stmt::While {
            cond, specs, body, ..
        } => {
            audit_exprs(cond, sym, out);
            audit_specs(specs, sym, out);
            if let Some(b) = body {
                audit_block(b, sym, out);
            }
        }
        Stmt::For {
            start,
            end,
            specs,
            body,
            ..
        } => {
            audit_expr(start, sym, out);
            audit_exprs(end.as_deref(), sym, out);
            audit_specs(specs, sym, out);
            if let Some(b) = body {
                audit_block(b, sym, out);
            }
        }
        Stmt::Match {
            scrutinee, cases, ..
        } => {
            audit_expr(scrutinee, sym, out);
            for c in cases {
                check_attrs(&c.attrs, sym, out);
                audit_stmts(&c.body, sym, out);
            }
        }
        Stmt::Assert {
            attrs,
            expr,
            by_block,
            ..
        } => {
            check_attrs(attrs, sym, out);
            audit_expr(expr, sym, out);
            if let Some(b) = by_block {
                audit_block(b, sym, out);
            }
        }
        Stmt::Assume {
            attrs, expr, span, ..
        } => {
            check_attrs(attrs, sym, out);
            report(
                out,
                *span,
                sym,
                "AssumeStatement",
                "`assume` statement introduces an unverified assumption",
                "Replace `assume` with `assert` and prove the property",
            );
            audit_expr(expr, sym, out);
        }
        Stmt::Expect {
            attrs,
            expr,
            msg,
            by_block,
            ..
        } => {
            check_attrs(attrs, sym, out);
            audit_expr(expr, sym, out);
            audit_exprs(msg, sym, out);
            if let Some(b) = by_block {
                audit_block(b, sym, out);
            }
        }
        Stmt::Calc { op_k, lines, .. } => {
            audit_exprs(op_k, sym, out);
            for line in lines {
                audit_expr(&line.expr, sym, out);
                audit_exprs(&line.op_k, sym, out);
                for hint in &line.hints {
                    audit_block(hint, sym, out);
                }
            }
        }
        Stmt::Forall {
            attrs,
            range,
            ensures,
            body,
            ..
        } => {
            check_attrs(attrs, sym, out);
            audit_exprs(range, sym, out);
            for (ea, ee) in ensures {
                check_attrs(ea, sym, out);
                audit_expr(ee, sym, out);
            }
            if let Some(b) = body {
                audit_block(b, sym, out);
            }
        }
        Stmt::Label { stmt: inner, .. } => audit_stmt(inner, sym, out),
        Stmt::Modify {
            attrs,
            frames,
            body,
            ..
        } => {
            check_attrs(attrs, sym, out);
            audit_frames(frames, sym, out);
            if let Some(b) = body {
                audit_block(b, sym, out);
            }
        }
        Stmt::Opaque { specs, body, .. } => {
            audit_specs(specs, sym, out);
            audit_block(body, sym, out);
        }
        Stmt::Return { values: exprs, .. }
        | Stmt::Yield { values: exprs, .. }
        | Stmt::Print { args: exprs, .. }
        | Stmt::Reveal { targets: exprs, .. }
        | Stmt::Hide { targets: exprs, .. } => audit_exprs(exprs, sym, out),
        Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::New(_) | Stmt::Skeleton(_) => {}
    }
}

fn audit_assign_rhs(rhs: &AssignRhs, sym: &str, out: &mut Vec<AuditFinding>) {
    match rhs {
        AssignRhs::Expr(e) | AssignRhs::BindOrReturn(e, _) => audit_expr(e, sym, out),
        AssignRhs::New {
            attrs, dims, init, ..
        } => {
            check_attrs(attrs, sym, out);
            audit_exprs(dims, sym, out);
            audit_exprs(init, sym, out);
        }
        AssignRhs::Expect {
            attrs,
            kind,
            expr,
            msg,
            by_block,
            span,
            ..
        } => {
            check_attrs(attrs, sym, out);
            if *kind == ExpectKind::Assume {
                report(
                    out,
                    *span,
                    sym,
                    "AssumeStatement",
                    "`:- assume` introduces an unverified assumption",
                    "Replace `:- assume` with `:- assert` or `:- expect`",
                );
            }
            audit_expr(expr, sym, out);
            audit_exprs(msg, sym, out);
            if let Some(b) = by_block {
                audit_block(b, sym, out);
            }
        }
        AssignRhs::Havoc(_) => {}
    }
}

#[allow(clippy::too_many_lines)]
fn audit_expr(expr: &Expr, sym: &str, out: &mut Vec<AuditFinding>) {
    match expr {
        Expr::StmtExpr { stmt, expr, .. } => {
            audit_stmt(stmt, sym, out);
            audit_expr(expr, sym, out);
        }
        Expr::Ghost(inner, _)
        | Expr::Paren(inner, _)
        | Expr::Cardinality(inner, _)
        | Expr::Unary { expr: inner, .. }
        | Expr::As { expr: inner, .. }
        | Expr::Is { expr: inner, .. }
        | Expr::Member {
            receiver: inner, ..
        }
        | Expr::TupleIndex {
            receiver: inner, ..
        }
        | Expr::Old { expr: inner, .. }
        | Expr::Fresh { expr: inner, .. }
        | Expr::Allocated(inner, _)
        | Expr::NamedArg { value: inner, .. } => audit_expr(inner, sym, out),
        Expr::Binary { left, right, .. } => {
            audit_expr(left, sym, out);
            audit_expr(right, sym, out);
        }
        Expr::Tuple(elems, _)
        | Expr::SeqDisplay(elems, _)
        | Expr::SetDisplay { elems, .. }
        | Expr::MultisetDisplay { elems, .. } => audit_exprs(elems, sym, out),
        Expr::SeqComprehension { len, init, .. } => {
            audit_expr(len, sym, out);
            audit_expr(init, sym, out);
        }
        Expr::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                audit_expr(k, sym, out);
                audit_expr(v, sym, out);
            }
        }
        Expr::SetComprehension {
            attrs,
            range,
            term,
            map_val,
            ..
        } => {
            check_attrs(attrs, sym, out);
            audit_exprs(range.as_deref(), sym, out);
            audit_exprs(term.as_deref(), sym, out);
            audit_exprs(map_val.as_deref(), sym, out);
        }
        Expr::ChainedRel { first, ops, .. } => {
            audit_expr(first, sym, out);
            for (_, r) in ops {
                audit_expr(r, sym, out);
            }
        }
        Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } => {
            audit_expr(callee, sym, out);
            audit_exprs(args, sym, out);
        }
        Expr::Index {
            receiver, indices, ..
        } => {
            audit_expr(receiver, sym, out);
            audit_exprs(indices, sym, out);
        }
        Expr::MultiIndexUpdate {
            receiver,
            indices,
            value,
            ..
        } => {
            audit_expr(receiver, sym, out);
            audit_exprs(indices, sym, out);
            audit_expr(value, sym, out);
        }
        Expr::IndexUpdate {
            receiver,
            index,
            value,
            ..
        } => {
            audit_expr(receiver, sym, out);
            audit_expr(index, sym, out);
            audit_expr(value, sym, out);
        }
        Expr::Slice {
            receiver,
            start,
            end,
            ..
        } => {
            audit_expr(receiver, sym, out);
            audit_exprs(start.as_deref(), sym, out);
            audit_exprs(end.as_deref(), sym, out);
        }
        Expr::SubseqLengths {
            receiver, lengths, ..
        } => {
            audit_expr(receiver, sym, out);
            audit_exprs(lengths, sym, out);
        }
        Expr::DatatypeUpdate {
            receiver, updates, ..
        } => {
            audit_expr(receiver, sym, out);
            for (_, u) in updates {
                audit_expr(u, sym, out);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            audit_expr(cond, sym, out);
            audit_expr(then_branch, sym, out);
            audit_expr(else_branch, sym, out);
        }
        Expr::Let {
            attrs, rhs, body, ..
        } => {
            check_attrs(attrs, sym, out);
            audit_exprs(rhs, sym, out);
            audit_expr(body, sym, out);
        }
        Expr::Match {
            scrutinee, cases, ..
        } => {
            audit_expr(scrutinee, sym, out);
            for c in cases {
                check_attrs(&c.attrs, sym, out);
                audit_expr(&c.body, sym, out);
            }
        }
        Expr::Quantifier {
            attrs, range, body, ..
        } => {
            check_attrs(attrs, sym, out);
            audit_exprs(range.as_deref(), sym, out);
            audit_expr(body, sym, out);
        }
        Expr::Lambda { specs, body, .. } => {
            audit_specs(specs, sym, out);
            audit_expr(body, sym, out);
        }
        Expr::PrefixEq { k, left, right, .. } => {
            audit_expr(k, sym, out);
            audit_expr(left, sym, out);
            audit_expr(right, sym, out);
        }
        Expr::PrefixCall {
            callee, k, args, ..
        } => {
            audit_expr(callee, sym, out);
            audit_expr(k, sym, out);
            audit_exprs(args, sym, out);
        }
        Expr::New {
            attrs, dims, init, ..
        } => {
            check_attrs(attrs, sym, out);
            audit_exprs(dims, sym, out);
            audit_exprs(init.as_deref(), sym, out);
        }
        Expr::BoolLit(_, _)
        | Expr::IntLit(_, _)
        | Expr::RealLit(_, _)
        | Expr::StringLit(..)
        | Expr::CharLit(..)
        | Expr::Null(_)
        | Expr::This(_)
        | Expr::Ident(_)
        | Expr::Wildcard(_)
        | Expr::Unchanged { .. }
        | Expr::TypeAppliedIdent { .. } => {}
        Expr::MemLoc {
            receiver, indices, ..
        } => {
            audit_exprs(receiver.as_deref(), sym, out);
            audit_exprs(indices, sym, out);
        }
    }
}

fn qualify_sym(ctx: &AuditContext, name: &str) -> String {
    if ctx.module_prefix.is_empty() {
        name.to_owned()
    } else {
        format!("{}.{name}", ctx.module_prefix)
    }
}

fn render_audit_report(
    findings: &[AuditFinding],
    sources: &SourceMap,
    opts: &DafnyOptions,
) -> String {
    match opts.audit_report_format {
        AuditReportFormat::Markdown => {
            render_markdown_report(findings, sources, opts.use_basename_for_filename)
        }
        AuditReportFormat::Html => {
            render_html_report(findings, sources, opts.use_basename_for_filename)
        }
        AuditReportFormat::Text => {
            render_text_report(findings, sources, opts.use_basename_for_filename)
        }
    }
}

fn render_text_report(
    findings: &[AuditFinding],
    sources: &SourceMap,
    use_basename: bool,
) -> String {
    let mut out = String::new();
    for f in findings {
        let loc = format_location(f.span, sources, use_basename);
        let _ = writeln!(
            out,
            "{loc}: Warning: [{}] {}: {}",
            f.category, f.symbol, f.message
        );
    }
    let _ = writeln!(out, "Audit complete: {} issue(s) found.", findings.len());
    out
}

fn render_markdown_report(
    findings: &[AuditFinding],
    sources: &SourceMap,
    use_basename: bool,
) -> String {
    let mut out = String::from("# Dafny Audit Report\n\n");
    if findings.is_empty() {
        out.push_str("No soundness issues found.\n");
        return out;
    }
    out.push_str("| Location | Symbol | Issue | Description | Mitigation |\n");
    out.push_str("| --- | --- | --- | --- | --- |\n");
    for f in findings {
        let loc = escape_md(&format_location(f.span, sources, use_basename));
        let sym = escape_md(&f.symbol);
        let msg = escape_md(f.message);
        let mit = escape_md(f.mitigation);
        let _ = writeln!(out, "| {loc} | {sym} | {} | {msg} | {mit} |", f.category);
    }
    out
}

fn render_html_report(
    findings: &[AuditFinding],
    sources: &SourceMap,
    use_basename: bool,
) -> String {
    let mut out = String::from(
        "<!DOCTYPE html>\n<html>\n<head><meta charset=\"utf-8\"><title>Dafny Audit Report</title></head>\n<body>\n<h1>Dafny Audit Report</h1>\n",
    );
    if findings.is_empty() {
        out.push_str("<p>No soundness issues found.</p>\n</body>\n</html>\n");
        return out;
    }
    out.push_str("<table>\n<thead><tr><th>Location</th><th>Symbol</th><th>Issue</th><th>Description</th><th>Mitigation</th></tr></thead>\n<tbody>\n");
    for f in findings {
        let loc = escape_html(&format_location(f.span, sources, use_basename));
        let sym = escape_html(&f.symbol);
        let msg = escape_html(f.message);
        let mit = escape_html(f.mitigation);
        let _ = writeln!(
            out,
            "<tr><td>{loc}</td><td>{sym}</td><td>{}</td><td>{msg}</td><td>{mit}</td></tr>",
            f.category
        );
    }
    out.push_str("</tbody>\n</table>\n</body>\n</html>\n");
    out
}

fn escape_md(s: &str) -> String {
    s.replace('|', "\\|").replace('\n', " ")
}
