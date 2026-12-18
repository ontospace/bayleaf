#![allow(clippy::literal_string_with_formatting_args)]

use std::fmt::Write as _;
use std::fs;
use std::io::{self, Read as _};
use std::path::Path;

use bayleaf_core::{DafnyOptions, ExitValue, SourceMap, Span, format_resolve_error_summary};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::{
    AssignRhs, Attribute, BlockStmt, ClassDecl, ConstDecl, DatatypeDecl, DecreasesItem, Expr,
    FunctionDecl, IteratorDecl, MethodDecl, ModuleDecl, NewtypeDecl, Program, SpecClause, Stmt,
    TopDecl, TraitDecl, TypeDecl, VarInit, load_program_with_includes,
};

#[derive(Debug, Clone)]
struct AuditFinding {
    span: Span,
    symbol: String,
    category: &'static str,
    message: String,
    mitigation: &'static str,
}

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
    if opts.inputs.is_empty() && !opts.stdin && stdin_override.is_none() {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return ExitValue::PreprocessingError;
    }

    let stdin_text = if let Some(s) = stdin_override {
        Some(s)
    } else if opts.stdin {
        let mut buf = String::new();
        if let Err(err) = io::stdin().read_to_string(&mut buf) {
            let _ = writeln!(stdout, "Error reading stdin: {err}");
            return ExitValue::PreprocessingError;
        }
        Some(buf)
    } else {
        None
    };

    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &opts.inputs, stdin_text, opts);
    let primary_basename = sources
        .files()
        .first()
        .map_or_else(|| "<input>".to_owned(), bayleaf_core::SourceFile::basename);

    if !loaded.diagnostics.is_empty() {
        for diag in &loaded.diagnostics {
            let rendered =
                diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
            let _ = stdout.write_all(rendered.as_bytes());
        }
        return loaded.exit_override.unwrap_or(ExitValue::DafnyError);
    }

    if let Err(diags) = resolve_units(&loaded.units, opts) {
        for diag in &diags {
            let rendered =
                diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
            let _ = stdout.write_all(rendered.as_bytes());
        }
        let _ = stdout
            .write_all(format_resolve_error_summary(diags.len(), &primary_basename).as_bytes());
        return ExitValue::DafnyError;
    }

    let mut findings = Vec::new();
    let root_ctx = AuditContext {
        module_prefix: String::new(),
        in_abstract_module: false,
        in_trait: false,
    };

    for unit in &loaded.units {
        if unit.is_library || (!unit.is_root && !opts.verify_included_files) {
            continue;
        }
        audit_program(&unit.program, &root_ctx, &mut findings);
    }

    let report = render_audit_report(&findings, &sources, opts);
    if let Some(report_path) = &opts.audit_report_file {
        if let Err(err) = write_report_file(report_path, &report) {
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
        TopDecl::Class(c) => audit_class_decl(c, ctx, out),
        TopDecl::Trait(t) => audit_trait_decl(t, ctx, out),
        TopDecl::TypeDecl(t) => audit_type_decl(t, ctx, out),
        TopDecl::Newtype(n) => audit_newtype_decl(n, ctx, out),
        TopDecl::Const(c) => audit_const_decl(c, ctx, out),
        TopDecl::Field(f) => {
            let names: Vec<&str> = f.names.iter().map(|(id, _)| id.name.as_str()).collect();
            let sym = qualify_sym(ctx, &names.join(", "));
            check_attrs(&f.attrs, &sym, out);
        }
        TopDecl::Function(f) => audit_function_decl(f, ctx, out),
        TopDecl::Method(m) => audit_method_decl(m, ctx, out),
        TopDecl::Iterator(i) => audit_iterator_decl(i, ctx, out),
        TopDecl::Import(i) => check_attrs(&i.attrs, &qualify_sym(ctx, "<import>"), out),
        TopDecl::Export(_) => {}
    }
}

fn audit_module_decl(m: &ModuleDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let mod_name: Vec<&str> = m.name.iter().map(|id| id.name.as_str()).collect();
    let full = qualify_sym(ctx, &mod_name.join("."));
    check_attrs(&m.attrs, &full, out);
    let child_ctx = AuditContext {
        module_prefix: full,
        in_abstract_module: ctx.in_abstract_module || m.is_abstract,
        in_trait: ctx.in_trait,
    };
    for sub in &m.decls {
        audit_top_decl(sub, &child_ctx, out);
    }
}

fn audit_datatype_decl(d: &DatatypeDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = qualify_sym(ctx, &d.name.name);
    check_attrs(&d.attrs, &sym, out);
    for ctor in &d.ctors {
        check_attrs(&ctor.attrs, &format!("{sym}.{}", ctor.name.name), out);
    }
    let child_ctx = AuditContext {
        module_prefix: sym,
        in_abstract_module: ctx.in_abstract_module,
        in_trait: false,
    };
    for member in &d.members {
        audit_top_decl(member, &child_ctx, out);
    }
}

fn audit_class_decl(c: &ClassDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = qualify_sym(ctx, &c.name.name);
    check_attrs(&c.attrs, &sym, out);
    let child_ctx = AuditContext {
        module_prefix: sym,
        in_abstract_module: ctx.in_abstract_module,
        in_trait: false,
    };
    for member in &c.members {
        audit_top_decl(member, &child_ctx, out);
    }
}

fn audit_trait_decl(t: &TraitDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = qualify_sym(ctx, &t.name.name);
    check_attrs(&t.attrs, &sym, out);
    let child_ctx = AuditContext {
        module_prefix: sym,
        in_abstract_module: ctx.in_abstract_module,
        in_trait: true,
    };
    for member in &t.members {
        audit_top_decl(member, &child_ctx, out);
    }
}

fn audit_type_decl(t: &TypeDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = qualify_sym(ctx, &t.name.name);
    check_attrs(&t.attrs, &sym, out);
    let child_ctx = AuditContext {
        module_prefix: sym,
        in_abstract_module: ctx.in_abstract_module,
        in_trait: false,
    };
    for member in &t.members {
        audit_top_decl(member, &child_ctx, out);
    }
}

fn audit_newtype_decl(n: &NewtypeDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = qualify_sym(ctx, &n.name.name);
    check_attrs(&n.attrs, &sym, out);
    if let Some(expr) = &n.constraint {
        audit_expr(expr, &sym, out);
    }
    let child_ctx = AuditContext {
        module_prefix: sym,
        in_abstract_module: ctx.in_abstract_module,
        in_trait: false,
    };
    for member in &n.members {
        audit_top_decl(member, &child_ctx, out);
    }
}

fn audit_const_decl(c: &ConstDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = qualify_sym(ctx, &c.name.name);
    check_attrs(&c.attrs, &sym, out);
    if let Some(init) = &c.init {
        audit_expr(init, &sym, out);
    }
}

fn audit_function_decl(f: &FunctionDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = qualify_sym(ctx, &f.name.name);
    check_attrs(&f.attrs, &sym, out);
    audit_specs(&f.specs, &sym, out);

    if f.body.is_none()
        && f.by_method.is_none()
        && !ctx.in_abstract_module
        && !ctx.in_trait
        && !has_trusted_bodyless_attr(&f.attrs)
        && has_ensures(&f.specs)
    {
        out.push(AuditFinding {
            span: f.span,
            symbol: sym.clone(),
            category: "BodylessWithPostcondition",
            message: "Bodyless function/predicate has an `ensures` postcondition assumed without proof".to_owned(),
            mitigation: "Provide a body to prove the postcondition or mark it intentionally with `{:axiom}` or `{:extern}`",
        });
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
    let sym = qualify_sym(ctx, name);
    check_attrs(&m.attrs, &sym, out);
    audit_specs(&m.specs, &sym, out);

    if m.body.is_none()
        && !ctx.in_abstract_module
        && !ctx.in_trait
        && !has_trusted_bodyless_attr(&m.attrs)
        && has_ensures(&m.specs)
    {
        out.push(AuditFinding {
            span: m.span,
            symbol: sym.clone(),
            category: "BodylessWithPostcondition",
            message: "Bodyless method/lemma has an `ensures` postcondition assumed without proof".to_owned(),
            mitigation: "Provide a body to prove the postcondition or mark it intentionally with `{:axiom}` or `{:extern}`",
        });
    }

    if let Some(body) = &m.body {
        audit_block(body, &sym, out);
    }
}

fn audit_iterator_decl(i: &IteratorDecl, ctx: &AuditContext, out: &mut Vec<AuditFinding>) {
    let sym = qualify_sym(ctx, &i.name.name);
    check_attrs(&i.attrs, &sym, out);
    audit_specs(&i.specs, &sym, out);
    if let Some(body) = &i.body {
        audit_block(body, &sym, out);
    }
}

fn check_attrs(attrs: &[Attribute], sym: &str, out: &mut Vec<AuditFinding>) {
    for attr in attrs {
        match attr.name.as_str() {
            "axiom" => out.push(AuditFinding {
                span: attr.span,
                symbol: sym.to_owned(),
                category: "Axiom",
                message: "Declaration has `{:axiom}` attribute".to_owned(),
                mitigation: "Prove the declaration with a body or isolate trusted axioms",
            }),
            "extern" => out.push(AuditFinding {
                span: attr.span,
                symbol: sym.to_owned(),
                category: "Extern",
                message: "Declaration has `{:extern}` attribute".to_owned(),
                mitigation: "Audit the external implementation against its Dafny specification",
            }),
            "verify" if is_false_attr(attr) => out.push(AuditFinding {
                span: attr.span,
                symbol: sym.to_owned(),
                category: "Unverified",
                message: "Verification is disabled with `{:verify false}`".to_owned(),
                mitigation: "Remove `{:verify false}` and verify the declaration",
            }),
            "assumption" => out.push(AuditFinding {
                span: attr.span,
                symbol: sym.to_owned(),
                category: "AssumptionVariable",
                message: "Variable has `{:assumption}` attribute".to_owned(),
                mitigation: "Replace `{:assumption}` with verified proof steps",
            }),
            _ => {}
        }
        for arg in &attr.args {
            audit_expr(arg, sym, out);
        }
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

fn has_ensures(specs: &[SpecClause]) -> bool {
    specs
        .iter()
        .any(|s| matches!(s, SpecClause::Ensures { .. }))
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
                    out.push(AuditFinding {
                        span: *span,
                        symbol: sym.to_owned(),
                        category: "FreeClause",
                        message:
                            "`free requires` clause is assumed at entry without caller obligation"
                                .to_owned(),
                        mitigation: "Remove `free` and prove the precondition at call sites",
                    });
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
                    out.push(AuditFinding {
                        span: *span,
                        symbol: sym.to_owned(),
                        category: "FreeClause",
                        message: "`free ensures` clause is assumed without proof".to_owned(),
                        mitigation: "Remove `free` and prove the postcondition",
                    });
                }
                audit_expr(expr, sym, out);
            }
            SpecClause::Decreases { attrs, items, .. } => {
                check_attrs(attrs, sym, out);
                for item in items {
                    match item {
                        DecreasesItem::Star(star_span) => out.push(AuditFinding {
                            span: *star_span,
                            symbol: sym.to_owned(),
                            category: "NonTermination",
                            message: "`decreases *` disables termination verification".to_owned(),
                            mitigation: "Provide an explicit decreasing metric or verify termination",
                        }),
                        DecreasesItem::Expr(expr) => audit_expr(expr, sym, out),
                    }
                }
            }
            SpecClause::Invariant { attrs, expr, .. } => {
                check_attrs(attrs, sym, out);
                audit_expr(expr, sym, out);
            }
            SpecClause::Reads { attrs, .. } | SpecClause::Modifies { attrs, .. } => {
                check_attrs(attrs, sym, out);
            }
        }
    }
}

fn audit_block(block: &BlockStmt, sym: &str, out: &mut Vec<AuditFinding>) {
    for stmt in &block.stmts {
        audit_stmt(stmt, sym, out);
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
                        has_assume,
                        pred,
                    } => {
                        check_attrs(attrs, sym, out);
                        if *has_assume {
                            out.push(AuditFinding {
                                span: stmt_span(stmt),
                                symbol: sym.to_owned(),
                                category: "AssumeStatement",
                                message: "`:| assume` skips existence proof for variable binding"
                                    .to_owned(),
                                mitigation: "Remove `assume` and prove witness existence",
                            });
                        }
                        audit_expr(pred, sym, out);
                    }
                }
            }
        }
        Stmt::Assign { lhs, rhs, .. } => {
            for e in lhs {
                audit_expr(e, sym, out);
            }
            for r in rhs {
                audit_assign_rhs(r, sym, out);
            }
        }
        Stmt::AssignSuchThat {
            lhs,
            attrs,
            predicate,
            ..
        } => {
            check_attrs(attrs, sym, out);
            for e in lhs {
                audit_expr(e, sym, out);
            }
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
            if let Some(c) = cond {
                audit_expr(c, sym, out);
            }
            audit_block(then_branch, sym, out);
            if let Some(el) = else_branch {
                audit_stmt(el, sym, out);
            }
        }
        Stmt::IfCase { cases, .. } => {
            for (_, g, body, _) in cases {
                audit_expr(g, sym, out);
                for s in body {
                    audit_stmt(s, sym, out);
                }
            }
        }
        Stmt::While {
            cond, specs, body, ..
        } => {
            if let Some(c) = cond {
                audit_expr(c, sym, out);
            }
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
            if let Some(e) = end {
                audit_expr(e, sym, out);
            }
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
                for s in &c.body {
                    audit_stmt(s, sym, out);
                }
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
            out.push(AuditFinding {
                span: *span,
                symbol: sym.to_owned(),
                category: "AssumeStatement",
                message: "`assume` statement introduces an unverified assumption".to_owned(),
                mitigation: "Replace `assume` with `assert` and prove the property",
            });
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
            if let Some(m) = msg {
                audit_expr(m, sym, out);
            }
            if let Some(b) = by_block {
                audit_block(b, sym, out);
            }
        }
        Stmt::Calc { op_k, lines, .. } => {
            if let Some(k) = op_k {
                audit_expr(k, sym, out);
            }
            for line in lines {
                audit_expr(&line.expr, sym, out);
                if let Some(k) = &line.op_k {
                    audit_expr(k, sym, out);
                }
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
            if let Some(r) = range {
                audit_expr(r, sym, out);
            }
            for (ea, ee) in ensures {
                check_attrs(ea, sym, out);
                audit_expr(ee, sym, out);
            }
            if let Some(b) = body {
                audit_block(b, sym, out);
            }
        }
        Stmt::Label { stmt: inner, .. } => audit_stmt(inner, sym, out),
        Stmt::Modify { attrs, body, .. } => {
            check_attrs(attrs, sym, out);
            if let Some(b) = body {
                audit_block(b, sym, out);
            }
        }
        Stmt::Opaque { specs, body, .. } => {
            audit_specs(specs, sym, out);
            audit_block(body, sym, out);
        }
        Stmt::Return { values, .. } | Stmt::Yield { values, .. } => {
            for v in values {
                audit_expr(v, sym, out);
            }
        }
        Stmt::Print { args, .. } | Stmt::Reveal { targets: args, .. } => {
            for a in args {
                audit_expr(a, sym, out);
            }
        }
        Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::New(_) | Stmt::Skeleton(_) => {}
    }
}

fn audit_assign_rhs(rhs: &AssignRhs, sym: &str, out: &mut Vec<AuditFinding>) {
    match rhs {
        AssignRhs::Expr(e) | AssignRhs::BindOrReturn(e) => audit_expr(e, sym, out),
        AssignRhs::New {
            attrs, dims, init, ..
        } => {
            check_attrs(attrs, sym, out);
            for d in dims {
                audit_expr(d, sym, out);
            }
            if let Some(i) = init {
                audit_expr(i, sym, out);
            }
        }
        AssignRhs::Expect {
            attrs,
            expr,
            msg,
            by_block,
            ..
        } => {
            check_attrs(attrs, sym, out);
            audit_expr(expr, sym, out);
            if let Some(m) = msg {
                audit_expr(m, sym, out);
            }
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
        | Expr::MultisetDisplay { elems, .. } => {
            for e in elems {
                audit_expr(e, sym, out);
            }
        }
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
            if let Some(r) = range {
                audit_expr(r, sym, out);
            }
            if let Some(t) = term {
                audit_expr(t, sym, out);
            }
            if let Some(m) = map_val {
                audit_expr(m, sym, out);
            }
        }
        Expr::ChainedRel { first, ops, .. } => {
            audit_expr(first, sym, out);
            for (_, r) in ops {
                audit_expr(r, sym, out);
            }
        }
        Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } => {
            audit_expr(callee, sym, out);
            for a in args {
                audit_expr(a, sym, out);
            }
        }
        Expr::Index {
            receiver, indices, ..
        }
        | Expr::MultiIndexUpdate {
            receiver, indices, ..
        } => {
            audit_expr(receiver, sym, out);
            for i in indices {
                audit_expr(i, sym, out);
            }
            if let Expr::MultiIndexUpdate { value, .. } = expr {
                audit_expr(value, sym, out);
            }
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
            if let Some(s) = start {
                audit_expr(s, sym, out);
            }
            if let Some(e) = end {
                audit_expr(e, sym, out);
            }
        }
        Expr::SubseqLengths {
            receiver, lengths, ..
        } => {
            audit_expr(receiver, sym, out);
            for l in lengths {
                audit_expr(l, sym, out);
            }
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
            for r in rhs {
                audit_expr(r, sym, out);
            }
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
            if let Some(r) = range {
                audit_expr(r, sym, out);
            }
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
            for a in args {
                audit_expr(a, sym, out);
            }
        }
        Expr::New {
            attrs, dims, init, ..
        } => {
            check_attrs(attrs, sym, out);
            for d in dims {
                audit_expr(d, sym, out);
            }
            if let Some(i) = init {
                audit_expr(i, sym, out);
            }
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
            if let Some(r) = receiver {
                audit_expr(r, sym, out);
            }
            for idx in indices {
                audit_expr(idx, sym, out);
            }
        }
    }
}

const fn stmt_span(stmt: &Stmt) -> Span {
    match stmt {
        Stmt::Block(b) => b.span,
        Stmt::VarDecl { span, .. }
        | Stmt::Assign { span, .. }
        | Stmt::AssignSuchThat { span, .. }
        | Stmt::CallOrExpr { span, .. }
        | Stmt::If { span, .. }
        | Stmt::IfCase { span, .. }
        | Stmt::While { span, .. }
        | Stmt::For { span, .. }
        | Stmt::Match { span, .. }
        | Stmt::Assert { span, .. }
        | Stmt::Assume { span, .. }
        | Stmt::Expect { span, .. }
        | Stmt::Reveal { span, .. }
        | Stmt::Calc { span, .. }
        | Stmt::Forall { span, .. }
        | Stmt::Return { span, .. }
        | Stmt::Yield { span, .. }
        | Stmt::Break { span, .. }
        | Stmt::Continue { span, .. }
        | Stmt::Label { span, .. }
        | Stmt::Modify { span, .. }
        | Stmt::Print { span, .. }
        | Stmt::Opaque { span, .. }
        | Stmt::New(span)
        | Stmt::Skeleton(span) => *span,
    }
}

fn qualify_sym(ctx: &AuditContext, name: &str) -> String {
    if ctx.module_prefix.is_empty() {
        name.to_owned()
    } else {
        format!("{}.{name}", ctx.module_prefix)
    }
}

fn format_location(span: Span, sources: &SourceMap, use_basename: bool) -> String {
    sources.get(span.file).map_or_else(
        || "<unknown>".to_owned(),
        |f| {
            let lc = f.line_col(span.start);
            let path = if use_basename {
                f.basename()
            } else {
                f.path.to_string_lossy().into_owned()
            };
            format!("{path}({},{})", lc.line, lc.col_zero_based)
        },
    )
}

fn render_audit_report(
    findings: &[AuditFinding],
    sources: &SourceMap,
    opts: &DafnyOptions,
) -> String {
    match opts.audit_report_format.as_str() {
        "markdown" => render_markdown_report(findings, sources, opts.use_basename_for_filename),
        "html" => render_html_report(findings, sources, opts.use_basename_for_filename),
        _ => render_text_report(findings, sources, opts.use_basename_for_filename),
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
        let msg = escape_md(&f.message);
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
        let msg = escape_html(&f.message);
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

fn escape_html(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn write_report_file(path: &Path, content: &str) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, content)
}
