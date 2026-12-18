use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MethodHir, TypedAssignLhs, TypedAssignRhs,
    TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, Ty};
use bayleaf_syntax::{BinOp, ForDir, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CodeWriter, CodegenCtx, GO_RESERVED, LoopFrame, NamingConfig, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_method_outs, exec_pattern_ctor_args, exec_return_values,
    exec_var_decl_inits, is_ghost_stmt_in, merge_or_bindings,
};
use crate::dast::{CompiledProgram, escape_go_rune_lit, escape_string_lit, sanitize_ident};

const GO_CFG: NamingConfig = NamingConfig {
    reserved: GO_RESERVED,
    main_name: "DafnyMain",
    indent_unit: "\t",
    fn_prefix: "dafnyFn_",
    method_prefix: "dafnyMethod_",
    const_prefix: "dafnyConst_",
    top_level_static_members: true,
    top_level_datatype_members: true,
};

const NEED_MATH: u8 = 1 << 0;
const NEED_REFLECT: u8 = 1 << 1;
const NEED_SEQ_PREFIX: u8 = 1 << 2;
const NEED_TUPLE: u8 = 1 << 3;

struct GoGen<'a> {
    ctx: CodegenCtx<'a>,
    helpers: u8,
}

const GO_HELPERS_BASE: &str = r"func dafnyDiv(a int64, b int64) int64 {
	q := a / b
	r := a % b
	if r < 0 {
		if b < 0 {
			return q + 1
		}
		return q - 1
	}
	return q
}

func dafnyMod(a int64, b int64) int64 {
	r := a % b
	if r < 0 {
		if b < 0 {
			return r - b
		}
		return r + b
	}
	return r
}

func dafnyPrint(args ...any) {
	for _, a := range args {
		fmt.Print(a)
	}
}

func dafnyExpect(cond bool, msg string) {
	if !cond {
		panic(msg)
	}
}
";

const GO_HELPER_EQ: &str = r"func dafnyEq(a any, b any) bool {
	if a == nil || b == nil {
		return a == b
	}
	va := reflect.ValueOf(a)
	vb := reflect.ValueOf(b)
	if va.Type() != vb.Type() {
		return false
	}
	switch va.Kind() {
	case reflect.Ptr:
		return va.Pointer() == vb.Pointer()
	case reflect.Slice:
		if va.Len() != vb.Len() {
			return false
		}
		for i := 0; i < va.Len(); i++ {
			if !dafnyEq(va.Index(i).Interface(), vb.Index(i).Interface()) {
				return false
			}
		}
		return true
	case reflect.Struct:
		for i := 0; i < va.NumField(); i++ {
			if !dafnyEq(va.Field(i).Interface(), vb.Field(i).Interface()) {
				return false
			}
		}
		return true
	case reflect.Map:
		if va.Len() != vb.Len() {
			return false
		}
		for _, k := range va.MapKeys() {
			bv := vb.MapIndex(k)
			if !bv.IsValid() || !dafnyEq(va.MapIndex(k).Interface(), bv.Interface()) {
				return false
			}
		}
		return true
	default:
		return a == b
	}
}
";

const GO_HELPER_SEQ_PREFIX: &str = r"func dafnySeqPrefix[T any](a []T, b []T, strict bool) bool {
	if strict {
		if len(a) >= len(b) {
			return false
		}
	} else if len(a) > len(b) {
		return false
	}
	for i := 0; i < len(a); i++ {
		if !dafnyEq(a[i], b[i]) {
			return false
		}
	}
	return true
}
";

const GO_HELPER_TUPLE: &str = "type DafnyTuple struct {\n\tElems []any\n}\n";

/// Emit a complete self-contained Go `package main` source file.
///
/// # Errors
/// Returns an error if code generation fails.
pub fn emit_go(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut g = GoGen {
        ctx: CodegenCtx::new(cp, GO_CFG),
        helpers: 0,
    };

    for dt in &cp.program.datatypes {
        if !dt.is_codatatype {
            emit_datatype(&mut g, dt)?;
        }
    }
    for cls in &cp.program.classes {
        emit_class(&mut g, cls)?;
    }
    for c in &cp.program.consts {
        if g.ctx.is_const_emitted(c) {
            emit_const(&mut g, c)?;
        }
    }
    for f in &cp.program.functions {
        if f.enclosing_datatype.is_none() && g.ctx.is_fn_emitted(f) {
            emit_function(&mut g, f, None)?;
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && g.ctx.is_method_emitted(m) {
            emit_method(&mut g, m, None)?;
        }
    }

    emit_go_main(&mut g, opts);
    let body = g.ctx.writer.finish();

    let mut out = String::with_capacity(body.len() + 1024);
    out.push_str("package main\n\nimport (\n\t\"fmt\"\n");
    if (g.helpers & NEED_MATH) != 0 {
        out.push_str("\t\"math\"\n");
    }
    if opts.test_mode {
        out.push_str("\t\"os\"\n");
    }
    if (g.helpers & NEED_REFLECT) != 0 {
        out.push_str("\t\"reflect\"\n");
    }
    out.push_str(")\n\n");
    out.push_str(GO_HELPERS_BASE);
    if (g.helpers & NEED_TUPLE) != 0 {
        out.push('\n');
        out.push_str(GO_HELPER_TUPLE);
    }
    if (g.helpers & NEED_REFLECT) != 0 {
        out.push('\n');
        out.push_str(GO_HELPER_EQ);
    }
    if (g.helpers & NEED_SEQ_PREFIX) != 0 {
        out.push('\n');
        out.push_str(GO_HELPER_SEQ_PREFIX);
    }
    out.push('\n');
    out.push_str(&body);
    Ok(out)
}

fn emit_go_main(g: &mut GoGen<'_>, opts: &CodegenOptions) {
    g.ctx.line("func main() {");
    g.ctx.indent();
    if opts.test_mode {
        g.ctx.line("passed, failed := 0, 0");
        for tm in g.ctx.cp.test_methods.clone() {
            let mname = g.ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            g.ctx.line("func() {");
            g.ctx.indent();
            g.ctx.line("defer func() {");
            g.ctx.indent();
            g.ctx.line("if r := recover(); r != nil {");
            g.ctx.indent();
            g.ctx
                .line(&format!("fmt.Printf(\"FAIL %s: %v\\n\", \"{label}\", r)"));
            g.ctx.line("failed++");
            g.ctx.dedent();
            g.ctx.line("}");
            g.ctx.dedent();
            g.ctx.line("}()");
            g.ctx.line(&format!("{mname}()"));
            g.ctx.line(&format!("fmt.Println(\"PASS {label}\")"));
            g.ctx.line("passed++");
            g.ctx.dedent();
            g.ctx.line("}()");
        }
        g.ctx
            .line("fmt.Printf(\"Test summary: %d passed, %d failed\\n\", passed, failed)");
        g.ctx.line("if failed > 0 { os.Exit(1) }");
    } else if let Some(main_m) = g.ctx.cp.main_method {
        g.ctx.line(&format!("{}()", g.ctx.method_name(main_m.id)));
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype(g: &mut GoGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    g.ctx
        .line(&format!("type {dt_name} interface {{ is{dt_name}() }}"));
    for ctor in &dt.ctors {
        let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, GO_RESERVED));
        g.ctx.line(&format!("type {cname} struct {{"));
        g.ctx.indent();
        for p in &ctor.params {
            if !p.is_ghost {
                let pname = sanitize_ident(&p.name, GO_RESERVED);
                let pty = go_ty(g, &p.ty);
                g.ctx.line(&format!("{pname} {pty}"));
            }
        }
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.line(&format!("func ({cname}) is{dt_name}() {{}}"));
    }
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, Some(&dt_name))?;
        }
    }
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, Some(&dt_name))?;
        }
    }
    g.ctx.blank();
    Ok(())
}

fn emit_class(g: &mut GoGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    g.ctx.line(&format!("type {cname} struct {{"));
    g.ctx.indent();
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, GO_RESERVED);
            let fty = go_ty(g, &fld.ty);
            g.ctx.line(&format!("{fname} {fty}"));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    for fid in &cls.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, Some(&cname))?;
        }
    }
    for mid in &cls.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, Some(&cname))?;
        }
    }
    g.ctx.blank();
    Ok(())
}

fn emit_const(g: &mut GoGen<'_>, c: &ConstHir) -> Result<(), String> {
    let Some(init) = &c.init else {
        return Ok(());
    };
    let name = g.ctx.const_name(c.id);
    let ty = go_ty(g, &c.ty);
    let val = go_expr(g, init)?;
    g.ctx.line(&format!("var {name} {ty} = {val}"));
    Ok(())
}

fn emit_function(g: &mut GoGen<'_>, f: &FunctionHir, owner: Option<&str>) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let fname = g.ctx.fn_name(f.id);
    let is_dt_member = f
        .enclosing_datatype
        .is_some_and(|oid| g.ctx.cp.datatypes.contains_key(&oid));
    let recv = if is_dt_member {
        String::new()
    } else {
        owner
            .filter(|_| !f.is_static)
            .map_or_else(String::new, |o| format!("(this *{o}) "))
    };
    let mut params = Vec::new();
    if is_dt_member
        && !f.is_static
        && let Some(o) = owner
    {
        params.push(format!("this {o}"));
    }
    for p in &f.params {
        if !p.is_ghost {
            params.push(format!("{} {}", g.ctx.local_name(p), go_ty(g, &p.ty)));
        }
    }
    let rty = go_ty(g, &f.return_ty);
    g.ctx.line(&format!(
        "func {recv}{fname}({}) {rty} {{",
        params.join(", ")
    ));
    g.ctx.indent();
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            let rn = g.ctx.local_name(rv);
            let def = go_default(g, &rv.ty);
            g.ctx.line(&format!("{rn} := {def}"));
        }
        for s in stmts {
            emit_stmt(g, s, &rets, None)?;
        }
        if let Some(rv) = &f.return_var {
            let rn = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rn}"));
        }
    } else if let Some(body) = &f.body {
        let b = go_expr(g, body)?;
        g.ctx.line(&format!("return {b}"));
    } else {
        let def = go_default(g, &f.return_ty);
        g.ctx.line(&format!("return {def}"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_method(g: &mut GoGen<'_>, m: &MethodHir, owner: Option<&str>) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let mname = g.ctx.method_name(m.id);
    let is_dt_member = m
        .enclosing_datatype
        .is_some_and(|oid| g.ctx.cp.datatypes.contains_key(&oid));
    let recv = if is_dt_member {
        String::new()
    } else {
        owner
            .filter(|_| !m.is_static)
            .map_or_else(String::new, |o| format!("(this *{o}) "))
    };
    let mut params = Vec::new();
    if is_dt_member
        && !m.is_static
        && let Some(o) = owner
    {
        params.push(format!("this {o}"));
    }
    for p in &m.params {
        if !p.is_ghost {
            params.push(format!("{} {}", g.ctx.local_name(p), go_ty(g, &p.ty)));
        }
    }
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_sig = if rets.is_empty() {
        String::new()
    } else if rets.len() == 1 {
        format!(" {}", go_ty(g, &rets[0].ty))
    } else {
        let rs: Vec<String> = rets.iter().map(|r| go_ty(g, &r.ty)).collect();
        format!(" ({})", rs.join(", "))
    };
    g.ctx.line(&format!(
        "func {recv}{mname}({}){ret_sig} {{",
        params.join(", ")
    ));
    g.ctx.indent();
    for r in &rets {
        let rn = g.ctx.local_name(r);
        let def = go_default(g, &r.ty);
        let rty = go_ty(g, &r.ty);
        g.ctx.line(&format!("var {rn} {rty} = {def}"));
        g.ctx.line(&format!("_ = {rn}"));
    }
    if let Some(body) = &m.body {
        for s in body {
            emit_stmt(g, s, &m.returns, None)?;
        }
    }
    if !rets.is_empty() {
        let rs: Vec<String> = rets.iter().map(|r| g.ctx.local_name(r)).collect();
        g.ctx.line(&format!("return {}", rs.join(", ")));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_stmt(
    g: &mut GoGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if is_ghost_stmt_in(g.ctx.cp, stmt) {
        return Ok(());
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => emit_block_stmt(g, stmts, all_returns),
        TypedStmtKind::VarDecl { vars, init } => emit_var_decl(g, vars, init.as_ref()),
        TypedStmtKind::Assign { lhs, rhs } => emit_assign(g, lhs, rhs),
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } => emit_method_call(g, *method, receiver.as_ref(), args, outs),
        TypedStmtKind::ExprStmt(e) => {
            let es = go_expr(g, e)?;
            g.ctx.line(&format!("_ = {es}"));
            Ok(())
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => emit_if_stmt(
            g,
            cond.as_ref(),
            then_branch,
            else_branch.as_deref(),
            all_returns,
        ),
        TypedStmtKind::IfCase { cases } => emit_if_case_stmt(g, cases, all_returns),
        TypedStmtKind::While { cond, body, .. } => {
            emit_while_stmt(g, cond.as_ref(), body.as_deref(), all_returns, dafny_label)
        }
        TypedStmtKind::For {
            var,
            start,
            dir,
            end,
            body,
            ..
        } => {
            let spec = ForLoopSpec {
                var,
                start,
                dir: *dir,
                end: end.as_ref(),
                body: body.as_deref(),
                dafny_label,
            };
            emit_for_stmt(g, &spec, all_returns)
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            emit_match_stmt(g, scrutinee, cases, all_returns)
        }
        _ => emit_stmt_tail(g, stmt, all_returns),
    }
}

fn emit_stmt_tail(
    g: &mut GoGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            let es = go_expr(g, expr)?;
            let ms = match msg.as_ref() {
                None => "\"expectation violation\"".to_owned(),
                Some(m) => format!("fmt.Sprint({})", go_expr(g, m)?),
            };
            g.ctx.line(&format!("dafnyExpect({es}, {ms})"));
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => {
            if let Some(frame) = g.ctx.resolve_break_target(label.as_deref(), *count) {
                if label.is_some() || *count > 1 {
                    let lbl = frame.break_label.clone();
                    g.ctx.line(&format!("break {lbl}"));
                } else {
                    g.ctx.line("break");
                }
                Ok(())
            } else if label.is_none() && *count <= 1 {
                g.ctx.line("break");
                Ok(())
            } else {
                Err("unresolved `break` target in Go codegen".to_owned())
            }
        }
        TypedStmtKind::Continue { label, count } => {
            if let Some(frame) = g.ctx.resolve_continue_target(label.as_deref(), *count) {
                if label.is_some() || *count > 1 {
                    let lbl = frame.continue_label.clone();
                    g.ctx.line(&format!("continue {lbl}"));
                } else {
                    g.ctx.line("continue");
                }
                Ok(())
            } else if label.is_none() && *count <= 1 {
                g.ctx.line("continue");
                Ok(())
            } else {
                Err("unresolved `continue` target in Go codegen".to_owned())
            }
        }
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt(g, stmt, all_returns, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args
                .iter()
                .map(|a| go_expr(g, a))
                .collect::<Result<_, _>>()?;
            g.ctx.line(&format!("dafnyPrint({})", ps.join(", ")));
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { .. } => Err(
            "executable assign-such-that (`:|`) statement is not supported in Go codegen"
                .to_owned(),
        ),
        _ => Ok(()),
    }
}

fn emit_if_stmt(
    g: &mut GoGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => go_expr(g, c)?,
    };
    g.ctx.line(&format!("if {cs} {{"));
    g.ctx.indent();
    for s in then_branch {
        emit_stmt(g, s, all_returns, None)?;
    }
    g.ctx.dedent();
    if let Some(el) = else_branch {
        g.ctx.line("} else {");
        g.ctx.indent();
        emit_stmt(g, el, all_returns, None)?;
        g.ctx.dedent();
    }
    g.ctx.line("}");
    Ok(())
}

fn emit_if_case_stmt<S>(
    g: &mut GoGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let kw = if idx == 0 { "if" } else { "} else if" };
        let gs = go_expr(g, guard)?;
        g.ctx.line(&format!("{kw} {gs} {{"));
        g.ctx.indent();
        for s in body {
            emit_stmt(g, s, all_returns, None)?;
        }
        g.ctx.dedent();
    }
    if !cases.is_empty() {
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_while_stmt(
    g: &mut GoGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => go_expr(g, c)?,
    };
    let lbl = g.ctx.fresh_tmp("_loop");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: lbl.clone(),
        continue_label: lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    g.ctx.line(&format!("{lbl}:"));
    g.ctx.line(&format!("for {cs} {{"));
    g.ctx.indent();
    g.ctx.line(&format!("if false {{ break {lbl} }}"));
    if let Some(b) = body {
        for s in b {
            emit_stmt(g, s, all_returns, None)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    Ok(())
}

struct ForLoopSpec<'a> {
    var: &'a VarDeclHir,
    start: &'a TypedExpr,
    dir: ForDir,
    end: Option<&'a TypedExpr>,
    body: Option<&'a [TypedStmt]>,
    dafny_label: Option<String>,
}

fn emit_for_stmt(
    g: &mut GoGen<'_>,
    spec: &ForLoopSpec<'_>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let Some(end_e) = spec.end else {
        return Err(
            "unbounded `for` loop without a bound is not supported in Go codegen".to_owned(),
        );
    };
    let vn = g.ctx.local_name(spec.var);
    let ss = go_expr(g, spec.start)?;
    let es = go_expr(g, end_e)?;
    let lim = g.ctx.fresh_tmp("_end");
    let lbl = g.ctx.fresh_tmp("_for");
    g.ctx.line(&format!("var {vn} int64 = {ss}"));
    g.ctx.line(&format!("{lim} := {es}"));
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: lbl.clone(),
        continue_label: lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    g.ctx.line(&format!("{lbl}:"));
    if spec.dir == ForDir::To {
        g.ctx.line(&format!("for ; {vn} < {lim}; {vn}++ {{"));
        g.ctx.indent();
    } else {
        g.ctx.line(&format!("for ; {vn} > {lim}; {{"));
        g.ctx.indent();
        g.ctx.line(&format!("{vn}--"));
    }
    g.ctx.line(&format!("if false {{ break {lbl} }}"));
    if let Some(b) = spec.body {
        for s in b {
            emit_stmt(g, s, all_returns, None)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    Ok(())
}

fn emit_block_stmt(
    g: &mut GoGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    g.ctx.line("{");
    g.ctx.indent();
    for s in stmts {
        emit_stmt(g, s, all_returns, None)?;
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_var_decl(
    g: &mut GoGen<'_>,
    vars: &[VarDeclHir],
    init: Option<&TypedVarInit>,
) -> Result<(), String> {
    let exec: Vec<&VarDeclHir> = vars.iter().filter(|v| !v.is_ghost).collect();
    if exec.is_empty() {
        return Ok(());
    }
    match init {
        Some(TypedVarInit::Assign(rhss)) => {
            if let Some(pairs) = exec_var_decl_inits(vars, rhss) {
                for (v, r) in pairs {
                    let vn = g.ctx.local_name(v);
                    let rs = match r {
                        TypedAssignRhs::Expr(e) => go_expr(g, e)?,
                        TypedAssignRhs::Havoc(_) => go_default(g, &v.ty),
                    };
                    let vty = go_ty(g, &v.ty);
                    g.ctx.line(&format!("var {vn} {vty} = {rs}"));
                    g.ctx.line(&format!("_ = {vn}"));
                }
            } else {
                for v in exec {
                    let vn = g.ctx.local_name(v);
                    let def = go_default(g, &v.ty);
                    let vty = go_ty(g, &v.ty);
                    g.ctx.line(&format!("var {vn} {vty} = {def}"));
                    g.ctx.line(&format!("_ = {vn}"));
                }
            }
        }
        Some(TypedVarInit::SuchThat { .. }) => {
            return Err(
                "executable variable assign-such-that (`:|`) is not supported in Go codegen"
                    .to_owned(),
            );
        }
        None => {
            for v in exec {
                let vn = g.ctx.local_name(v);
                let def = go_default(g, &v.ty);
                let vty = go_ty(g, &v.ty);
                g.ctx.line(&format!("var {vn} {vty} = {def}"));
                g.ctx.line(&format!("_ = {vn}"));
            }
        }
    }
    Ok(())
}

fn emit_assign(
    g: &mut GoGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
) -> Result<(), String> {
    let mut tmps = Vec::with_capacity(rhs.len());
    for (i, r) in rhs.iter().enumerate() {
        let tmp = g.ctx.fresh_tmp(&format!("_rhs_{i}"));
        let rs = match r {
            TypedAssignRhs::Expr(e) => go_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => lhs
                .get(i)
                .map_or_else(|| "nil".to_owned(), |l| go_default(g, l.ty())),
        };
        g.ctx.line(&format!("{tmp} := {rs}"));
        tmps.push(tmp);
    }
    for (l, t) in lhs.iter().zip(tmps.iter()) {
        emit_single_lhs_assign(g, l, t)?;
    }
    Ok(())
}

fn emit_method_call(
    g: &mut GoGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    let cargs: Vec<String> = exec_call_args(m_hir.map(|m| m.params.as_slice()), args)
        .into_iter()
        .map(|a| go_expr(g, a))
        .collect::<Result<_, _>>()?;
    let is_dt_member = m_hir
        .and_then(|m| m.enclosing_datatype)
        .is_some_and(|oid| g.ctx.cp.datatypes.contains_key(&oid));
    let call = if let Some(recv) = receiver
        && m_hir.is_some_and(|m| !m.is_static)
    {
        let r_s = go_expr(g, recv)?;
        if is_dt_member {
            let mut full = vec![r_s];
            full.extend(cargs);
            format!("{mname}({})", full.join(", "))
        } else {
            format!("{r_s}.{mname}({})", cargs.join(", "))
        }
    } else {
        format!("{mname}({})", cargs.join(", "))
    };

    let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
    if exec_outs.is_empty() {
        g.ctx.line(&call);
    } else {
        let tmps: Vec<String> = (0..exec_outs.len())
            .map(|i| g.ctx.fresh_tmp(&format!("_call_{i}")))
            .collect();
        g.ctx.line(&format!("{} := {call}", tmps.join(", ")));
        for (l, t) in exec_outs.iter().zip(tmps.iter()) {
            emit_single_lhs_assign(g, l, t)?;
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut GoGen<'_>,
    values: &[TypedExpr],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    if values.is_empty() {
        let rs: Vec<String> = all_returns
            .iter()
            .filter(|r| !r.is_ghost)
            .map(|r| g.ctx.local_name(r))
            .collect();
        if rs.is_empty() {
            g.ctx.line("return");
        } else {
            g.ctx.line(&format!("return {}", rs.join(", ")));
        }
        return Ok(());
    }
    let exec_vals = exec_return_values(all_returns, values);
    let vs: Vec<String> = exec_vals
        .iter()
        .map(|v| go_expr(g, v))
        .collect::<Result<_, _>>()?;
    if vs.is_empty() {
        g.ctx.line("return");
    } else {
        g.ctx.line(&format!("return {}", vs.join(", ")));
    }
    Ok(())
}

fn emit_single_lhs_assign(
    g: &mut GoGen<'_>,
    lhs: &TypedAssignLhs,
    val: &str,
) -> Result<(), String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            g.ctx
                .line(&format!("{} = {val}", g.ctx.lookup_local(*id, name)));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = go_expr(g, receiver)?;
            let fn_s = sanitize_ident(field, GO_RESERVED);
            g.ctx.line(&format!("{rs}.{fn_s} = {val}"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = go_expr(g, receiver)?;
            let i0 = match indices.first() {
                None => "0".to_owned(),
                Some(i) => go_expr(g, i)?,
            };
            if matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Array { .. }) {
                g.ctx.line(&format!("(*({rs}))[{i0}] = {val}"));
            } else {
                g.ctx.line(&format!("{rs}[{i0}] = {val}"));
            }
        }
    }
    Ok(())
}

fn emit_match_stmt(
    g: &mut GoGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp("_m");
    let sc = go_expr(g, scrutinee)?;
    g.ctx.line(&format!("{sc_tmp} := {sc}"));
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut bindings = Vec::new();
        let cond = go_pattern_cond(g, &sc_tmp, &c.pattern, &mut bindings)?;
        let kw = if idx == 0 { "if" } else { "} else if" };
        g.ctx.line(&format!("{kw} {cond} {{"));
        g.ctx.indent();
        for (name, val_expr, _) in bindings {
            g.ctx.line(&format!("{name} := {val_expr}"));
            g.ctx.line(&format!("_ = {name}"));
        }
        for s in &c.body {
            emit_stmt(g, s, all_returns, None)?;
        }
        g.ctx.dedent();
    }
    if !cases.is_empty() {
        g.ctx.line("}");
    }
    Ok(())
}

fn go_pattern_cond(
    g: &mut GoGen<'_>,
    scrut: &str,
    pat: &TypedPattern,
    bindings: &mut Vec<(String, String, String)>,
) -> Result<String, String> {
    match pat {
        TypedPattern::Wildcard(_, _) => Ok("true".to_owned()),
        TypedPattern::Var(v) => {
            if !v.is_ghost {
                let vty = go_ty(g, &v.ty);
                bindings.push((g.ctx.local_name(v), scrut.to_owned(), vty));
            }
            Ok("true".to_owned())
        }
        TypedPattern::Lit(e) => {
            let ls = go_expr(g, e)?;
            g.helpers |= NEED_REFLECT;
            Ok(format!("dafnyEq({scrut}, {ls})"))
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Go pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Go pattern".to_owned());
            };
            let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, GO_RESERVED));
            let mut conds = vec![format!(
                "func() bool {{ _, _ok := ({scrut}).({cname}); return _ok }}()"
            )];
            for (f, subpat) in exec_pattern_ctor_args(ctor, args) {
                let fname = sanitize_ident(&f.name, GO_RESERVED);
                let access = format!("({scrut}).({cname}).{fname}");
                conds.push(go_pattern_cond(g, &access, subpat, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Tuple { elems, .. } => {
            g.helpers |= NEED_TUPLE;
            let mut conds = vec![format!("len(({scrut}).Elems) == {}", elems.len())];
            for (i, sub) in elems.iter().enumerate() {
                let elem_ty = pattern_ty(sub);
                let gty = go_ty(g, elem_ty);
                let access = format!("(({scrut}).Elems[{i}]).({gty})");
                conds.push(go_pattern_cond(g, &access, sub, bindings)?);
            }
            Ok(conds.join(" && "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = go_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = go_pattern_cond(g, scrut, right, &mut rb)?;
            let lb_pairs: Vec<(String, String)> =
                lb.iter().map(|(n, e, _)| (n.clone(), e.clone())).collect();
            let rb_pairs: Vec<(String, String)> =
                rb.iter().map(|(n, e, _)| (n.clone(), e.clone())).collect();
            let rb_tys: HashMap<&str, &str> = rb
                .iter()
                .map(|(n, _, t)| (n.as_str(), t.as_str()))
                .collect();
            let merged = merge_or_bindings(&lc, &lb_pairs, &rb_pairs, |cond, l_e, r_e| {
                format!("if {cond} {{ return {l_e} }}; return {r_e}")
            });
            for (name, expr_or_body) in merged {
                let vty = rb_tys.get(name.as_str()).copied().unwrap_or("any");
                let full_expr = if expr_or_body.starts_with("if ") {
                    format!("func() {vty} {{ {expr_or_body} }}()")
                } else {
                    expr_or_body
                };
                bindings.push((name, full_expr, vty.to_owned()));
            }
            Ok(format!("(({lc}) || ({rc}))"))
        }
    }
}

fn pattern_ty(pat: &TypedPattern) -> &Ty {
    match pat {
        TypedPattern::Wildcard(t, _)
        | TypedPattern::Ctor { ty: t, .. }
        | TypedPattern::Tuple { ty: t, .. }
        | TypedPattern::Or { ty: t, .. } => t,
        TypedPattern::Var(v) => &v.ty,
        TypedPattern::Lit(e) => &e.ty,
    }
}

fn go_ty(g: &mut GoGen<'_>, ty: &Ty) -> String {
    match g.ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "bool".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "int64".to_owned(),
        Ty::Real => "float64".to_owned(),
        Ty::Char => "rune".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "string".to_owned()
            } else {
                format!("[]{}", go_ty(g, inner))
            }
        }
        Ty::Set(inner) | Ty::ISet(inner) => format!("map[{}]struct{{}}", go_ty(g, inner)),
        Ty::MultiSet(inner) => format!("map[{}]int64", go_ty(g, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => format!("map[{}]{}", go_ty(g, k), go_ty(g, v)),
        Ty::Tuple(_) => {
            g.helpers |= NEED_TUPLE;
            "DafnyTuple".to_owned()
        }
        Ty::Datatype { id, .. } => g.ctx.ty_name(*id),
        Ty::Class { id, .. } => format!("*{}", g.ctx.ty_name(*id)),
        Ty::Array { elem, .. } => format!("*[]{}", go_ty(g, elem)),
        Ty::Arrow { params, ret, .. } => {
            let ps: Vec<String> = params.iter().map(|p| go_ty(g, p)).collect();
            format!("func({}) {}", ps.join(", "), go_ty(g, ret))
        }
        _ => "any".to_owned(),
    }
}

fn go_default(g: &mut GoGen<'_>, ty: &Ty) -> String {
    match g.ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "0".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "'\\x00'".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "\"\"".to_owned()
            } else {
                format!("[]{}{{}}", go_ty(g, inner))
            }
        }
        Ty::Set(inner) | Ty::ISet(inner) => format!("map[{}]struct{{}}{{}}", go_ty(g, inner)),
        Ty::MultiSet(inner) => format!("map[{}]int64{{}}", go_ty(g, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => format!("map[{}]{}{{}}", go_ty(g, k), go_ty(g, v)),
        Ty::Tuple(_) => {
            g.helpers |= NEED_TUPLE;
            "DafnyTuple{}".to_owned()
        }
        _ => "nil".to_owned(),
    }
}

fn go_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Ok(b.to_string()),
        TypedExprKind::IntLit(s) => Ok(format!("int64({s})")),
        TypedExprKind::RealLit(s) => Ok(format!("float64({s})")),
        TypedExprKind::CharLit(s, _) => Ok(format!("'{}'", escape_go_rune_lit(s))),
        TypedExprKind::StringLit(s, _) => Ok(format!("\"{}\"", escape_string_lit(s, false))),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, _) => Ok(g.ctx.const_name(*id)),
        TypedExprKind::This => Ok("this".to_owned()),
        TypedExprKind::Null => Ok("nil".to_owned()),
        TypedExprKind::Tuple(elems) => {
            g.helpers |= NEED_TUPLE;
            let es: Vec<String> = elems
                .iter()
                .map(|e| go_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("DafnyTuple{{Elems: []any{{{}}}}}", es.join(", ")))
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            let r_s = go_expr(g, receiver)?;
            let ety = go_ty(g, &expr.ty);
            Ok(format!("(({r_s}).Elems[{index}]).({ety})"))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MapDisplay { .. } => go_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => {
            let ins = go_expr(g, inner)?;
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::Seq(el) if matches!(el.as_ref(), Ty::Char))
            {
                Ok(format!("int64(len([]rune({ins})))"))
            } else {
                Ok(format!("int64(len({ins}))"))
            }
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let s = go_expr(g, inner)?;
            match op {
                UnOp::Not => Ok(format!("!({s})")),
                UnOp::Neg => Ok(format!("-({s})")),
                UnOp::BitNot => Ok(format!("^({s})")),
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            let ls = go_expr(g, left)?;
            let rs = go_expr(g, right)?;
            go_binary_parts(g, *op, &ls, &left.ty, &rs, &right.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => go_chained_rel(g, first, ops),
        TypedExprKind::Cast { expr: inner, to } => go_cast_expr(g, inner, to),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. } => go_datatype_expr(g, expr),
        TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::Index { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::RealFloor(_)
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => go_call_and_heap_expr(g, expr),
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. } => go_control_expr(g, expr),
        _ => go_unsupported_expr(&expr.kind),
    }
}

fn go_collection_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| go_expr(g, e))
                .collect::<Result<_, _>>()?;
            if expr.ty.is_string() {
                if es.is_empty() {
                    Ok("\"\"".to_owned())
                } else {
                    Ok(format!("string([]rune{{{}}})", es.join(", ")))
                }
            } else {
                let elem_ty = match g.ctx.cp.unwrap_ty(&expr.ty) {
                    Ty::Seq(inner) => go_ty(g, inner),
                    _ => "any".to_owned(),
                };
                Ok(format!("[]{elem_ty}{{{}}}", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = go_expr(g, len)?;
            let is = go_expr(g, init)?;
            let elem_ty = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Seq(inner) => go_ty(g, inner),
                _ => "any".to_owned(),
            };
            Ok(format!(
                "func() []{elem_ty} {{ _n := {ls}; _a := make([]{elem_ty}, _n); _f := {is}; for _i := int64(0); _i < _n; _i++ {{ _a[_i] = _f(_i) }}; return _a }}()"
            ))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in Go codegen".to_owned());
            }
            let elem_ty = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Set(inner) | Ty::ISet(inner) => go_ty(g, inner),
                _ => "any".to_owned(),
            };
            let es: Vec<String> = elems
                .iter()
                .map(|e| Ok(format!("{}: struct{{}}{{}}", go_expr(g, e)?)))
                .collect::<Result<_, String>>()?;
            Ok(format!("map[{elem_ty}]struct{{}}{{{}}}", es.join(", ")))
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in Go codegen".to_owned());
            }
            let (kt, vt) = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Map(k, v) | Ty::IMap(k, v) => (go_ty(g, k), go_ty(g, v)),
                _ => ("any".to_owned(), "any".to_owned()),
            };
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| Ok(format!("{}: {}", go_expr(g, k)?, go_expr(g, v)?)))
                .collect::<Result<_, String>>()?;
            Ok(format!("map[{kt}]{vt}{{{}}}", es.join(", ")))
        }
        _ => Err("internal error in go_collection_expr".to_owned()),
    }
}

fn go_unsupported_expr(kind: &TypedExprKind) -> Result<String, String> {
    match kind {
        TypedExprKind::MultiSetDisplay(_) | TypedExprKind::MultiSetFrom(_) => {
            Err("multiset is not supported in Go codegen".to_owned())
        }
        TypedExprKind::IndexUpdate { .. } | TypedExprKind::MapMember { .. } => {
            Err("collection index update / map member is not supported in Go codegen".to_owned())
        }
        TypedExprKind::SetComprehension { .. } => {
            Err("set/map comprehension is not supported in executable Go codegen".to_owned())
        }
        TypedExprKind::Quantifier { .. } => {
            Err("quantifier expression is not supported in executable Go codegen".to_owned())
        }
        TypedExprKind::IsType { .. } => {
            Err("runtime `is` type test is not supported in Go codegen".to_owned())
        }
        _ => Err("ghost or invalid expression encountered in executable Go codegen".to_owned()),
    }
}

fn go_chained_rel(
    g: &mut GoGen<'_>,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("true".to_owned());
    }
    if ops.len() == 1 {
        let ls = go_expr(g, first)?;
        let rs = go_expr(g, &ops[0].1)?;
        return go_binary_parts(g, ops[0].0, &ls, &first.ty, &rs, &ops[0].1.ty);
    }
    let mut binds = Vec::with_capacity(ops.len());
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_s = go_expr(g, first)?;
    binds.push(format!("{first_tmp} := {first_s}"));
    let mut prev_var = first_tmp;
    let mut prev_ty = &first.ty;
    let mut checks = Vec::with_capacity(ops.len());
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        if idx + 1 < ops.len() {
            let tmp = g.ctx.fresh_tmp("_cr");
            let rs = go_expr(g, rhs)?;
            binds.push(format!("{tmp} := {rs}"));
            checks.push(format!(
                "({})",
                go_binary_parts(g, *op, &prev_var, prev_ty, &tmp, &rhs.ty)?
            ));
            prev_var = tmp;
            prev_ty = &rhs.ty;
        } else {
            let rs = go_expr(g, rhs)?;
            checks.push(format!(
                "({})",
                go_binary_parts(g, *op, &prev_var, prev_ty, &rs, &rhs.ty)?
            ));
        }
    }
    Ok(format!(
        "func() bool {{ {}; return {} }}()",
        binds.join("; "),
        checks.join(" && ")
    ))
}

fn go_cast_expr(g: &mut GoGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let ins = go_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat) => Ok(format!("int64({ins})")),
        (Ty::Int | Ty::Nat, Ty::Char) => Ok(format!("rune({ins})")),
        (_, Ty::Real) => Ok(format!("float64({ins})")),
        (Ty::Real, Ty::Int | Ty::Nat) => {
            g.helpers |= NEED_MATH;
            Ok(format!("int64(math.Floor({ins}))"))
        }
        _ => Ok(ins),
    }
}

fn go_datatype_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Go constructor".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Go datatype".to_owned());
            };
            let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, GO_RESERVED));
            let binds: Vec<String> = exec_ctor_args(ctor, args)
                .into_iter()
                .map(|(p, a)| {
                    Ok(format!(
                        "{}: {}",
                        sanitize_ident(&p.name, GO_RESERVED),
                        go_expr(g, a)?
                    ))
                })
                .collect::<Result<_, String>>()?;
            Ok(format!("{cname}{{{}}}", binds.join(", ")))
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Go discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Go discriminator".to_owned());
            };
            let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, GO_RESERVED));
            let r_s = go_expr(g, receiver)?;
            Ok(format!(
                "func() bool {{ _, _ok := ({r_s}).({cname}); return _ok }}()"
            ))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Go destructor".to_owned());
            };
            let r_s = go_expr(g, receiver)?;
            let f_ident = sanitize_ident(field_name, GO_RESERVED);
            let rty = go_ty(g, &expr.ty);
            let mut arms = Vec::new();
            for ctor in &dt.ctors {
                if ctor
                    .params
                    .iter()
                    .any(|p| !p.is_ghost && p.name == *field_name)
                {
                    let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, GO_RESERVED));
                    arms.push(format!("case {cname}: return _v.{f_ident}"));
                }
            }
            if arms.is_empty() {
                return Err(format!("destructor `{field_name}` has no non-ghost fields"));
            }
            Ok(format!(
                "func() {rty} {{ switch _v := ({r_s}).(type) {{ {} }}; panic(\"invalid destructor\") }}()",
                arms.join("; ")
            ))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => go_datatype_update(g, receiver, *datatype, updates, &expr.ty),
        _ => Err("internal error in go_datatype_expr".to_owned()),
    }
}

fn go_datatype_update(
    g: &mut GoGen<'_>,
    receiver: &TypedExpr,
    datatype: DefId,
    updates: &[(String, TypedExpr)],
    result_ty: &Ty,
) -> Result<String, String> {
    let r_s = go_expr(g, receiver)?;
    let dt_name = g.ctx.ty_name(datatype);
    let Some(dt) = g.ctx.cp.datatypes.get(&datatype) else {
        return Err("missing datatype in Go update".to_owned());
    };
    let mut non_ghost_names = HashSet::new();
    for c in &dt.ctors {
        for p in &c.params {
            if !p.is_ghost {
                non_ghost_names.insert(p.name.as_str());
            }
        }
    }
    let mut upd_map: HashMap<String, String> = HashMap::new();
    for (k, v) in updates {
        if non_ghost_names.contains(k.as_str()) {
            upd_map.insert(sanitize_ident(k, GO_RESERVED), go_expr(g, v)?);
        }
    }
    if upd_map.is_empty() {
        return Ok(r_s);
    }
    let rty = go_ty(g, result_ty);
    let mut arms = Vec::new();
    for ctor in &dt.ctors {
        let fields: Vec<String> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| sanitize_ident(&p.name, GO_RESERVED))
            .collect();
        if !upd_map.keys().all(|k| fields.contains(k)) {
            continue;
        }
        let cname = format!("{dt_name}_{}", sanitize_ident(&ctor.name, GO_RESERVED));
        let assigns: Vec<String> = upd_map
            .iter()
            .map(|(k, v)| format!("_v.{k} = {v}"))
            .collect();
        arms.push(format!("case {cname}: {}; return _v", assigns.join("; ")));
    }
    if arms.is_empty() {
        return Err("datatype update matches no constructors".to_owned());
    }
    Ok(format!(
        "func() {rty} {{ switch _v := ({r_s}).(type) {{ {} }}; panic(\"invalid datatype update\") }}()",
        arms.join("; ")
    ))
}

fn go_call_and_heap_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => go_fn_call_expr(g, *func, receiver.as_deref(), args),
        TypedExprKind::Apply { callee, args } => {
            let cs = go_expr(g, callee)?;
            let as_s: Vec<String> = args
                .iter()
                .map(|a| go_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("({cs})({})", as_s.join(", ")))
        }
        TypedExprKind::Index { receiver, indices } => {
            let rs = go_expr(g, receiver)?;
            let i0 = match indices.first() {
                None => "0".to_owned(),
                Some(i) => go_expr(g, i)?,
            };
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Array { .. } => Ok(format!("(*({rs}))[{i0}]")),
                Ty::Seq(el) if matches!(el.as_ref(), Ty::Char) => Ok(format!("[]rune({rs})[{i0}]")),
                _ => Ok(format!("({rs})[{i0}]")),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = go_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => String::new(),
                Some(s) => go_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => String::new(),
                Some(e) => go_expr(g, e)?,
            };
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Array { .. } => Ok(format!("(*({rs}))[{ss}:{es}]")),
                Ty::Seq(el) if matches!(el.as_ref(), Ty::Char) => {
                    Ok(format!("string([]rune({rs})[{ss}:{es}])"))
                }
                _ => Ok(format!("({rs})[{ss}:{es}]")),
            }
        }
        TypedExprKind::RealFloor(inner) => {
            g.helpers |= NEED_MATH;
            Ok(format!("int64(math.Floor({}))", go_expr(g, inner)?))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => Ok(format!(
            "({}).{}",
            go_expr(g, receiver)?,
            sanitize_ident(field, GO_RESERVED)
        )),
        TypedExprKind::ArrayLength { receiver, .. } => {
            Ok(format!("int64(len(*({})))", go_expr(g, receiver)?))
        }
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            args,
            ..
        } => go_new_object(g, *class_id, *ctor_id, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => go_new_array(g, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in go_call_and_heap_expr".to_owned()),
    }
}

fn go_fn_call_expr(
    g: &mut GoGen<'_>,
    func: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
) -> Result<String, String> {
    let fname = g.ctx.fn_name(func);
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    let cargs: Vec<String> = exec_call_args(f_hir.map(|f| f.params.as_slice()), args)
        .into_iter()
        .map(|a| go_expr(g, a))
        .collect::<Result<_, _>>()?;
    let is_dt_member = f_hir
        .and_then(|f| f.enclosing_datatype)
        .is_some_and(|oid| g.ctx.cp.datatypes.contains_key(&oid));
    if let Some(recv) = receiver
        && f_hir.is_some_and(|f| !f.is_static)
    {
        let r_s = go_expr(g, recv)?;
        if is_dt_member {
            let mut full = vec![r_s];
            full.extend(cargs);
            Ok(format!("{fname}({})", full.join(", ")))
        } else {
            Ok(format!("{r_s}.{fname}({})", cargs.join(", ")))
        }
    } else {
        Ok(format!("{fname}({})", cargs.join(", ")))
    }
}

fn go_new_object(
    g: &mut GoGen<'_>,
    class_id: Option<DefId>,
    ctor_id: Option<DefId>,
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("nil".to_owned());
    };
    let cname = g.ctx.ty_name(cid);
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(format!("&{cname}{{}}"));
        }
        let mname = g.ctx.method_name(ctor);
        let cargs: Vec<String> = exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args)
            .into_iter()
            .map(|a| go_expr(g, a))
            .collect::<Result<_, _>>()?;
        let obj = g.ctx.fresh_tmp("_o");
        Ok(format!(
            "func() *{cname} {{ {obj} := &{cname}{{}}; {obj}.{mname}({}); return {obj} }}()",
            cargs.join(", ")
        ))
    } else {
        Ok(format!("&{cname}{{}}"))
    }
}

fn go_new_array(
    g: &mut GoGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    let ety = go_ty(g, elem_ty);
    if dims.is_empty() {
        match init {
            None => Ok(format!(
                "func() *[]{ety} {{ _a := []{ety}{{}}; return &_a }}()"
            )),
            Some(e) => {
                let es = go_expr(g, e)?;
                Ok(format!("func() *[]{ety} {{ _a := {es}; return &_a }}()"))
            }
        }
    } else {
        let d0 = match dims.first() {
            None => "0".to_owned(),
            Some(d) => go_expr(g, d)?,
        };
        if let Some(e) = init {
            let f_s = go_expr(g, e)?;
            Ok(format!(
                "func() *[]{ety} {{ _n := {d0}; _a := make([]{ety}, _n); _f := {f_s}; for _i := int64(0); _i < _n; _i++ {{ _a[_i] = _f(_i) }}; return &_a }}()"
            ))
        } else {
            Ok(format!(
                "func() *[]{ety} {{ _a := make([]{ety}, {d0}); return &_a }}()"
            ))
        }
    }
}

fn go_control_expr(g: &mut GoGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let rty = go_ty(g, &expr.ty);
            Ok(format!(
                "func() {rty} {{ if {} {{ return {} }} else {{ return {} }} }}()",
                go_expr(g, cond)?,
                go_expr(g, then_branch)?,
                go_expr(g, else_branch)?
            ))
        }
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            if *is_such_that {
                return Err(
                    "executable let-such-that (`:|`) expression is not supported in Go codegen"
                        .to_owned(),
                );
            }
            let rty = go_ty(g, &expr.ty);
            let mut stmts = Vec::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vn = g.ctx.local_name(v);
                let rs = go_expr(g, r)?;
                stmts.push(format!("{vn} := {rs}; _ = {vn}"));
            }
            let bs = go_expr(g, body)?;
            if stmts.is_empty() {
                Ok(bs)
            } else {
                Ok(format!(
                    "func() {rty} {{ {}; return {bs} }}()",
                    stmts.join("; ")
                ))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => go_match_expr(g, scrutinee, cases, &expr.ty),
        TypedExprKind::Lambda { params, body, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| format!("{} {}", g.ctx.local_name(p), go_ty(g, &p.ty)))
                .collect();
            let rty = go_ty(g, &body.ty);
            let bs = go_expr(g, body)?;
            Ok(format!("func({}) {rty} {{ return {bs} }}", ps.join(", ")))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) {
                return go_expr(g, inner);
            }
            let rty = go_ty(g, &expr.ty);
            let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("\t", 256));
            let res = (|| -> Result<String, String> {
                emit_stmt(g, stmt, &[], None)?;
                go_expr(g, inner)
            })();
            let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
            let inner_s = res?;
            let stmt_s = body_writer.finish();
            Ok(format!("func() {rty} {{ {stmt_s} return {inner_s} }}()"))
        }
        _ => Err("internal error in go_control_expr".to_owned()),
    }
}

fn go_match_expr(
    g: &mut GoGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
    result_ty: &Ty,
) -> Result<String, String> {
    let sc = go_expr(g, scrutinee)?;
    let rty = go_ty(g, result_ty);
    let scrut_var = g.ctx.fresh_tmp("_gm");
    let mut out = format!("func({scrut_var} any) {rty} {{ ");
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = go_pattern_cond(g, &scrut_var, &c.pattern, &mut binds)?;
        let kw = if idx == 0 { "if" } else { "else if" };
        let mut decls = String::new();
        for (n, e, _) in &binds {
            let _ = write!(decls, "{n} := {e}; _ = {n}; ");
        }
        let body_s = go_expr(g, &c.body)?;
        let _ = write!(out, "{kw} {cond} {{ {decls}return {body_s} }} ");
    }
    out.push_str("panic(\"non-exhaustive match\") }(");
    out.push_str(&sc);
    out.push(')');
    Ok(out)
}

fn go_binary_parts(
    g: &mut GoGen<'_>,
    op: BinOp,
    ls: &str,
    lty_raw: &Ty,
    rs: &str,
    rty_raw: &Ty,
) -> Result<String, String> {
    let lty = g.ctx.cp.unwrap_ty(lty_raw);
    let rty = g.ctx.cp.unwrap_ty(rty_raw);
    match op {
        BinOp::Equiv | BinOp::Eq => {
            if is_go_native_eq(lty) {
                Ok(format!("(({ls}) == ({rs}))"))
            } else {
                g.helpers |= NEED_REFLECT;
                Ok(format!("dafnyEq({ls}, {rs})"))
            }
        }
        BinOp::Neq => {
            if is_go_native_eq(lty) {
                Ok(format!("(({ls}) != ({rs}))"))
            } else {
                g.helpers |= NEED_REFLECT;
                Ok(format!("!dafnyEq({ls}, {rs})"))
            }
        }
        BinOp::Implies => Ok(format!("(!({ls}) || ({rs}))")),
        BinOp::Explies => Ok(format!("(({ls}) || !({rs}))")),
        BinOp::And => Ok(format!("(({ls}) && ({rs}))")),
        BinOp::Or => Ok(format!("(({ls}) || ({rs}))")),
        BinOp::Lt => match lty {
            Ty::Seq(el) if !matches!(el.as_ref(), Ty::Char) => {
                g.helpers |= NEED_REFLECT | NEED_SEQ_PREFIX;
                Ok(format!("dafnySeqPrefix({ls}, {rs}, true)"))
            }
            Ty::Seq(_) => Ok(format!(
                "(len({ls}) < len({rs}) && ({rs})[:len({ls})] == ({ls}))"
            )),
            _ => Ok(format!("(({ls}) < ({rs}))")),
        },
        BinOp::Le => match lty {
            Ty::Seq(el) if !matches!(el.as_ref(), Ty::Char) => {
                g.helpers |= NEED_REFLECT | NEED_SEQ_PREFIX;
                Ok(format!("dafnySeqPrefix({ls}, {rs}, false)"))
            }
            Ty::Seq(_) => Ok(format!(
                "(len({ls}) <= len({rs}) && ({rs})[:len({ls})] == ({ls}))"
            )),
            _ => Ok(format!("(({ls}) <= ({rs}))")),
        },
        BinOp::Gt => Ok(format!("(({ls}) > ({rs}))")),
        BinOp::Ge => Ok(format!("(({ls}) >= ({rs}))")),
        BinOp::In => match rty {
            Ty::Set(_) | Ty::ISet(_) | Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!(
                "func() bool {{ _, _ok := ({rs})[{ls}]; return _ok }}()"
            )),
            Ty::Seq(el) if !matches!(el.as_ref(), Ty::Char) => {
                g.helpers |= NEED_REFLECT;
                Ok(format!(
                    "func() bool {{ for _, _e := range {rs} {{ if dafnyEq(_e, {ls}) {{ return true }} }}; return false }}()"
                ))
            }
            _ => Err("unsupported `in` right-hand type in Go codegen".to_owned()),
        },
        BinOp::NotIn => match rty {
            Ty::Set(_) | Ty::ISet(_) | Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!(
                "func() bool {{ _, _ok := ({rs})[{ls}]; return !_ok }}()"
            )),
            Ty::Seq(el) if !matches!(el.as_ref(), Ty::Char) => {
                g.helpers |= NEED_REFLECT;
                Ok(format!(
                    "func() bool {{ for _, _e := range {rs} {{ if dafnyEq(_e, {ls}) {{ return false }} }}; return true }}()"
                ))
            }
            _ => Err("unsupported `!in` right-hand type in Go codegen".to_owned()),
        },
        BinOp::Add => match lty {
            Ty::Seq(el) if !matches!(el.as_ref(), Ty::Char) => {
                let ety = go_ty(g, el);
                Ok(format!("append(append([]{ety}(nil), {ls}...), {rs}...)"))
            }
            _ => Ok(format!("(({ls}) + ({rs}))")),
        },
        BinOp::Sub => Ok(format!("(({ls}) - ({rs}))")),
        BinOp::Mul => Ok(format!("(({ls}) * ({rs}))")),
        BinOp::Div => match lty {
            Ty::Real => Ok(format!("(({ls}) / ({rs}))")),
            _ => Ok(format!("dafnyDiv({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("dafnyMod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(format!("(({ls}) << ({rs}))")),
        BinOp::ShiftRight => Ok(format!("(({ls}) >> ({rs}))")),
        BinOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
        BinOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
        BinOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
        BinOp::Disjoint
        | BinOp::DecreasesTo
        | BinOp::NonincreasesTo
        | BinOp::BvRotateLeft
        | BinOp::BvRotateRight => Err("unsupported binary operator in Go codegen".to_owned()),
    }
}

fn is_go_native_eq(ty: &Ty) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int
        | Ty::Nat
        | Ty::BitVec(_)
        | Ty::Ordinal
        | Ty::Real
        | Ty::Char
        | Ty::Class { .. }
        | Ty::Array { .. } => true,
        Ty::Seq(inner) => matches!(inner.as_ref(), Ty::Char),
        _ => false,
    }
}
