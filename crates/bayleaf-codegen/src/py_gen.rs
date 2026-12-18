use std::collections::HashSet;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MapMemberKind, MethodHir, TypedAssignLhs,
    TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    VarDeclHir,
};
use bayleaf_resolve::types::{DefId, Ty};
use bayleaf_syntax::{BinOp, ForDir, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CodegenCtx, LoopFrame, NamingConfig, PY_RESERVED, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_method_outs, exec_pattern_ctor_args, exec_return_values,
    exec_var_decl_inits, is_ghost_stmt_in, merge_or_bindings,
};
use crate::dast::{CompiledProgram, escape_char_lit, escape_string_lit, sanitize_ident};

const PY_CFG: NamingConfig = NamingConfig {
    reserved: PY_RESERVED,
    main_name: "dafny_Main",
    indent_unit: "    ",
    fn_prefix: "dafny_fn_",
    method_prefix: "dafny_method_",
    const_prefix: "dafny_const_",
    top_level_static_members: false,
    top_level_datatype_members: false,
};

struct PyGen<'a> {
    ctx: CodegenCtx<'a>,
}

const PY_PRELUDE: &str = r#"from dataclasses import dataclass, replace
import math
import sys

class _DafnyArray(list):
    def __eq__(self, other):
        return self is other
    def __ne__(self, other):
        return self is not other
    __hash__ = object.__hash__

class _DafnyMultiSet:
    def __init__(self, counts=None):
        self._c = {k: v for k, v in (counts or {}).items() if v > 0}
    @classmethod
    def from_iter(cls, it):
        d = {}
        for x in it:
            d[x] = d.get(x, 0) + 1
        return cls(d)
    def count(self, k):
        return self._c.get(k, 0)
    def update(self, k, n):
        d = dict(self._c)
        if n <= 0:
            d.pop(k, None)
        else:
            d[k] = n
        return _DafnyMultiSet(d)
    def __len__(self):
        return sum(self._c.values())
    def __contains__(self, k):
        return self.count(k) > 0
    def __getitem__(self, k):
        return self.count(k)
    def __eq__(self, other):
        return isinstance(other, _DafnyMultiSet) and self._c == other._c
    def __add__(self, other):
        d = dict(self._c)
        for k, v in other._c.items():
            d[k] = d.get(k, 0) + v
        return _DafnyMultiSet(d)
    def __sub__(self, other):
        return _DafnyMultiSet({k: v - other.count(k) for k, v in self._c.items()})
    def __mul__(self, other):
        return _DafnyMultiSet({k: min(v, other.count(k)) for k, v in self._c.items()})
    def __le__(self, other):
        return all(v <= other.count(k) for k, v in self._c.items())
    def __lt__(self, other):
        return len(self) < len(other) and self <= other
    def __ge__(self, other):
        return other <= self
    def __gt__(self, other):
        return other < self
    def isdisjoint(self, other):
        return all(other.count(k) == 0 for k in self._c)
    def _dafny_repr(self):
        items = []
        for k, cnt in self._c.items():
            for _ in range(cnt):
                items.append(_dafny_str(k))
        return "multiset{" + ", ".join(items) + "}"

def _dafny_str(v):
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, str):
        return v
    if isinstance(v, list):
        return "[" + ", ".join(_dafny_str(x) for x in v) + "]"
    if isinstance(v, tuple):
        return "(" + ", ".join(_dafny_str(x) for x in v) + ")"
    if isinstance(v, frozenset):
        return "{" + ", ".join(_dafny_str(x) for x in sorted(v, key=_dafny_str)) + "}"
    if isinstance(v, dict):
        return "map[" + ", ".join(f"{_dafny_str(k)} := {_dafny_str(val)}" for k, val in v.items()) + "]"
    if hasattr(v, "_dafny_repr"):
        return v._dafny_repr()
    return str(v)

def _dafny_print(*args):
    sys.stdout.write("".join(_dafny_str(a) for a in args))

def _dafny_div(a, b):
    if isinstance(a, int) and isinstance(b, int):
        r = a % b
        if r < 0:
            r += abs(b)
        return (a - r) // b
    return a // b

def _dafny_mod(a, b):
    r = a % b
    if r < 0:
        r += abs(b)
    return r

def _dafny_expect(cond, msg="expectation violation"):
    if not cond:
        raise AssertionError(_dafny_str(msg))

def _dafny_seq_prefix(a, b, strict):
    if len(a) >= len(b) if strict else len(a) > len(b):
        return False
    return b[:len(a)] == a

def _dafny_seq_update(s, idx, val):
    if isinstance(s, str):
        return s[:idx] + val + s[idx + 1:]
    c = list(s)
    c[idx] = val
    return c

def _dafny_map_update(m, k, v):
    c = dict(m)
    c[k] = v
    return c
"#;

/// Emit a complete self-contained Python 3 source file for a resolved Dafny program.
///
/// # Errors
/// Returns an error if an unsupported construct is encountered.
pub fn emit_python(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut g = PyGen {
        ctx: CodegenCtx::new(cp, PY_CFG),
    };
    g.ctx.writer.push_str(PY_PRELUDE);
    g.ctx.blank();
    g.ctx
        .line("sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))");
    g.ctx.blank();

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
            emit_function(&mut g, f, false)?;
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && g.ctx.is_method_emitted(m) {
            emit_method(&mut g, m, false)?;
        }
    }

    emit_py_main(&mut g, opts);
    Ok(g.ctx.writer.finish())
}

fn emit_py_main(g: &mut PyGen<'_>, opts: &CodegenOptions) {
    g.ctx.line("if __name__ == \"__main__\":");
    g.ctx.indent();
    if opts.test_mode {
        g.ctx.line("_passed = 0");
        g.ctx.line("_failed = 0");
        for tm in g.ctx.cp.test_methods.clone() {
            let mname = g.ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, false);
            g.ctx.line("try:");
            g.ctx.indent();
            g.ctx.line(&format!("{mname}()"));
            g.ctx.line(&format!("print(\"PASS {label}\")"));
            g.ctx.line("_passed += 1");
            g.ctx.dedent();
            g.ctx.line("except Exception as _err:");
            g.ctx.indent();
            g.ctx
                .line(&format!("print(\"FAIL {label}: \" + str(_err))"));
            g.ctx.line("_failed += 1");
            g.ctx.dedent();
        }
        g.ctx
            .line("print(f\"Test summary: {_passed} passed, {_failed} failed\")");
        g.ctx.line("if _failed > 0:");
        g.ctx.line("    sys.exit(1)");
    } else if let Some(main_m) = g.ctx.cp.main_method {
        g.ctx.line(&format!("{}()", g.ctx.method_name(main_m.id)));
    } else {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
}

fn emit_datatype(g: &mut PyGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let dt_name = g.ctx.ty_name(dt.id);
    g.ctx.line(&format!("class {dt_name}:"));
    g.ctx.indent();
    let before = g.ctx.writer.len();
    for fid in &dt.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, true)?;
        }
    }
    for mid in &dt.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, true)?;
        }
    }
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, PY_RESERVED);
        let raw_cname = escape_string_lit(&ctor.name, false);
        let fields: Vec<String> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| sanitize_ident(&p.name, PY_RESERVED))
            .collect();
        let sub_cls = format!("_{dt_name}_{cname}");
        g.ctx.line("@dataclass(frozen=True)");
        g.ctx.line(&format!("class {sub_cls}({dt_name}):"));
        g.ctx.indent();
        if fields.is_empty() {
            g.ctx
                .line(&format!("def _dafny_repr(self): return \"{raw_cname}\""));
        } else {
            for f in &fields {
                g.ctx.line(&format!("{f}: object"));
            }
            let fmt_args = fields
                .iter()
                .map(|f| format!("_dafny_str(self.{f})"))
                .collect::<Vec<_>>()
                .join(", ");
            g.ctx.line(&format!(
                "def _dafny_repr(self): return \"{raw_cname}(\" + \", \".join([{fmt_args}]) + \")\""
            ));
        }
        g.ctx.dedent();
        g.ctx.line(&format!("{dt_name}.{cname} = {sub_cls}"));
    }
    g.ctx.blank();
    Ok(())
}

fn emit_class(g: &mut PyGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let cname = g.ctx.ty_name(cls.id);
    g.ctx.line(&format!("class {cname}:"));
    g.ctx.indent();
    g.ctx.line("def __init__(self):");
    g.ctx.indent();
    let before = g.ctx.writer.len();
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, PY_RESERVED);
            let def = py_default(g.ctx.cp, &fld.ty);
            g.ctx.line(&format!("self.{fname} = {def}"));
        }
    }
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
    for fid in &cls.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
        {
            emit_function(g, f, true)?;
        }
    }
    for mid in &cls.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
        {
            emit_method(g, m, true)?;
        }
    }
    g.ctx.dedent();
    g.ctx.blank();
    Ok(())
}

fn emit_const(g: &mut PyGen<'_>, c: &ConstHir) -> Result<(), String> {
    let Some(init) = &c.init else {
        return Ok(());
    };
    let name = g.ctx.const_name(c.id);
    let e = py_expr(g, init)?;
    g.ctx.line(&format!("{name} = {e}"));
    Ok(())
}

fn emit_function(g: &mut PyGen<'_>, f: &FunctionHir, in_class: bool) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let fname = g.ctx.fn_name(f.id);
    let mut params = Vec::new();
    if in_class {
        if f.is_static {
            g.ctx.line("@staticmethod");
        } else {
            params.push("self".to_owned());
        }
    }
    for p in &f.params {
        if !p.is_ghost {
            params.push(g.ctx.local_name(p));
        }
    }
    g.ctx.line(&format!("def {fname}({}):", params.join(", ")));
    g.ctx.indent();
    let before = g.ctx.writer.len();
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            let rn = g.ctx.local_name(rv);
            let def = py_default(g.ctx.cp, &rv.ty);
            g.ctx.line(&format!("{rn} = {def}"));
        }
        for s in stmts {
            emit_stmt(g, s, &rets, None)?;
        }
        if let Some(rv) = &f.return_var {
            let rn = g.ctx.local_name(rv);
            g.ctx.line(&format!("return {rn}"));
        }
    } else if let Some(body) = &f.body {
        let b = py_expr(g, body)?;
        g.ctx.line(&format!("return {b}"));
    } else {
        let def = py_default(g.ctx.cp, &f.return_ty);
        g.ctx.line(&format!("return {def}"));
    }
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
    g.ctx.blank();
    Ok(())
}

fn emit_method(g: &mut PyGen<'_>, m: &MethodHir, in_class: bool) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let mname = g.ctx.method_name(m.id);
    let mut params = Vec::new();
    if in_class {
        if m.is_static {
            g.ctx.line("@staticmethod");
        } else {
            params.push("self".to_owned());
        }
    }
    for p in &m.params {
        if !p.is_ghost {
            params.push(g.ctx.local_name(p));
        }
    }
    g.ctx.line(&format!("def {mname}({}):", params.join(", ")));
    g.ctx.indent();
    let before = g.ctx.writer.len();
    let rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    for r in &rets {
        let rn = g.ctx.local_name(r);
        let def = py_default(g.ctx.cp, &r.ty);
        g.ctx.line(&format!("{rn} = {def}"));
    }
    if let Some(body) = &m.body {
        for s in body {
            emit_stmt(g, s, &m.returns, None)?;
        }
    }
    if rets.len() == 1 {
        let rn = g.ctx.local_name(rets[0]);
        g.ctx.line(&format!("return {rn}"));
    } else if rets.len() > 1 {
        let rs: Vec<String> = rets.iter().map(|r| g.ctx.local_name(r)).collect();
        g.ctx.line(&format!("return ({})", rs.join(", ")));
    }
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
    g.ctx.blank();
    Ok(())
}

fn emit_stmt(
    g: &mut PyGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if is_ghost_stmt_in(g.ctx.cp, stmt) {
        return Ok(());
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                emit_stmt(g, s, all_returns, None)?;
            }
            Ok(())
        }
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
            let es = py_expr(g, e)?;
            g.ctx.line(&es);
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
        TypedStmtKind::Expect { expr, msg } => emit_py_expect(g, expr, msg.as_ref()),
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => emit_py_break(g, label.as_deref(), *count),
        TypedStmtKind::Continue { label, count } => emit_py_continue(g, label.as_deref(), *count),
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt(g, stmt, all_returns, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            let ps: Vec<String> = args
                .iter()
                .map(|a| py_expr(g, a))
                .collect::<Result<_, _>>()?;
            g.ctx.line(&format!("_dafny_print({})", ps.join(", ")));
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { .. } => Err(
            "executable assign-such-that (`:|`) statement is not supported in Python codegen"
                .to_owned(),
        ),
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Yield(_)
        | TypedStmtKind::Opaque { .. } => Ok(()),
    }
}

fn emit_py_expect(
    g: &mut PyGen<'_>,
    expr: &TypedExpr,
    msg: Option<&TypedExpr>,
) -> Result<(), String> {
    let es = py_expr(g, expr)?;
    match msg {
        Some(m) => {
            let ms = py_expr(g, m)?;
            g.ctx.line(&format!("_dafny_expect({es}, {ms})"));
        }
        None => g.ctx.line(&format!("_dafny_expect({es})")),
    }
    Ok(())
}

fn emit_if_stmt(
    g: &mut PyGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let cs = match cond {
        None => "True".to_owned(),
        Some(c) => py_expr(g, c)?,
    };
    g.ctx.line(&format!("if {cs}:"));
    g.ctx.indent();
    emit_py_block_body(g, then_branch, all_returns)?;
    g.ctx.dedent();
    if let Some(el) = else_branch {
        g.ctx.line("else:");
        g.ctx.indent();
        emit_py_block_body(g, std::slice::from_ref(el), all_returns)?;
        g.ctx.dedent();
    }
    Ok(())
}

fn emit_if_case_stmt<S>(
    g: &mut PyGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let kw = if idx == 0 { "if" } else { "elif" };
        let gs = py_expr(g, guard)?;
        g.ctx.line(&format!("{kw} {gs}:"));
        g.ctx.indent();
        emit_py_block_body(g, body, all_returns)?;
        g.ctx.dedent();
    }
    Ok(())
}

fn emit_while_stmt(
    g: &mut PyGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = match cond {
        None => "True".to_owned(),
        Some(c) => py_expr(g, c)?,
    };
    let id = g.ctx.fresh_tmp("_loop");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: id.clone(),
        continue_label: id,
        is_loop: true,
        is_rust_for_step: false,
    });
    g.ctx.line(&format!("while {cs}:"));
    g.ctx.indent();
    if let Some(b) = body {
        emit_py_block_body(g, b, all_returns)?;
    } else {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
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
    g: &mut PyGen<'_>,
    spec: &ForLoopSpec<'_>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let Some(end_e) = spec.end else {
        return Err(
            "unbounded `for` loop without a bound is not supported in Python codegen".to_owned(),
        );
    };
    let vn = g.ctx.local_name(spec.var);
    let ss = py_expr(g, spec.start)?;
    let es = py_expr(g, end_e)?;
    let id = g.ctx.fresh_tmp("_for");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label: spec.dafny_label.clone(),
        break_label: id.clone(),
        continue_label: id,
        is_loop: true,
        is_rust_for_step: false,
    });
    if spec.dir == ForDir::To {
        g.ctx.line(&format!("for {vn} in range({ss}, {es}):"));
    } else {
        g.ctx
            .line(&format!("for {vn} in range(({ss}) - 1, ({es}) - 1, -1):"));
    }
    g.ctx.indent();
    if let Some(b) = spec.body {
        emit_py_block_body(g, b, all_returns)?;
    } else {
        g.ctx.line("pass");
    }
    g.ctx.dedent();
    g.ctx.loop_stack.pop();
    Ok(())
}

fn emit_py_break(g: &mut PyGen<'_>, label: Option<&str>, count: usize) -> Result<(), String> {
    if label.is_none() && count <= 1 {
        g.ctx.line("break");
        return Ok(());
    }
    if let Some(lbl) = label
        && let Some(top) = g.ctx.loop_stack.last()
        && top.dafny_label.as_deref() == Some(lbl)
    {
        g.ctx.line("break");
        return Ok(());
    }
    Err("multi-level or outer labeled `break` is not supported in Python codegen".to_owned())
}

fn emit_py_continue(g: &mut PyGen<'_>, label: Option<&str>, count: usize) -> Result<(), String> {
    if label.is_none() && count <= 1 {
        g.ctx.line("continue");
        return Ok(());
    }
    if let Some(lbl) = label
        && let Some(top) = g.ctx.loop_stack.iter().rev().find(|f| f.is_loop)
        && top.dafny_label.as_deref() == Some(lbl)
    {
        g.ctx.line("continue");
        return Ok(());
    }
    Err("multi-level or outer labeled `continue` is not supported in Python codegen".to_owned())
}

fn emit_py_block_body(
    g: &mut PyGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let before = g.ctx.writer.len();
    for s in stmts {
        emit_stmt(g, s, all_returns, None)?;
    }
    if g.ctx.writer.len() == before {
        g.ctx.line("pass");
    }
    Ok(())
}

fn emit_var_decl(
    g: &mut PyGen<'_>,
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
                        TypedAssignRhs::Expr(e) => py_expr(g, e)?,
                        TypedAssignRhs::Havoc(_) => py_default(g.ctx.cp, &v.ty),
                    };
                    g.ctx.line(&format!("{vn} = {rs}"));
                }
            } else {
                for v in exec {
                    let vn = g.ctx.local_name(v);
                    let def = py_default(g.ctx.cp, &v.ty);
                    g.ctx.line(&format!("{vn} = {def}"));
                }
            }
        }
        Some(TypedVarInit::SuchThat { .. }) => {
            return Err(
                "executable variable assign-such-that (`:|`) is not supported in Python codegen"
                    .to_owned(),
            );
        }
        None => {
            for v in exec {
                let vn = g.ctx.local_name(v);
                let def = py_default(g.ctx.cp, &v.ty);
                g.ctx.line(&format!("{vn} = {def}"));
            }
        }
    }
    Ok(())
}

fn emit_assign(
    g: &mut PyGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
) -> Result<(), String> {
    let mut tmps = Vec::with_capacity(rhs.len());
    for (i, r) in rhs.iter().enumerate() {
        let tmp = g.ctx.fresh_tmp("_rhs");
        let rs = match r {
            TypedAssignRhs::Expr(e) => py_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => lhs
                .get(i)
                .map_or_else(|| "None".to_owned(), |l| py_default(g.ctx.cp, l.ty())),
        };
        g.ctx.line(&format!("{tmp} = {rs}"));
        tmps.push(tmp);
    }
    for (l, t) in lhs.iter().zip(tmps.iter()) {
        emit_single_lhs_assign(g, l, t)?;
    }
    Ok(())
}

fn emit_method_call(
    g: &mut PyGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    let cargs: Vec<String> = exec_call_args(m_hir.map(|m| m.params.as_slice()), args)
        .into_iter()
        .map(|a| py_expr(g, a))
        .collect::<Result<_, _>>()?;
    let call = if let Some(recv) = receiver
        && m_hir.is_some_and(|m| !m.is_static)
    {
        format!("{}.{mname}({})", py_expr(g, recv)?, cargs.join(", "))
    } else if let Some(oid) = m_hir.and_then(|m| m.enclosing_datatype) {
        format!("{}.{mname}({})", g.ctx.ty_name(oid), cargs.join(", "))
    } else {
        format!("{mname}({})", cargs.join(", "))
    };
    let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
    if exec_outs.is_empty() {
        g.ctx.line(&call);
    } else if exec_outs.len() == 1 {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("{tmp} = {call}"));
        emit_single_lhs_assign(g, exec_outs[0], &tmp)?;
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("{tmp} = {call}"));
        for (i, l) in exec_outs.iter().enumerate() {
            emit_single_lhs_assign(g, l, &format!("{tmp}[{i}]"))?;
        }
    }
    Ok(())
}

fn emit_return_stmt(
    g: &mut PyGen<'_>,
    values: &[TypedExpr],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    if values.is_empty() {
        let exec_rets: Vec<String> = all_returns
            .iter()
            .filter(|r| !r.is_ghost)
            .map(|r| g.ctx.local_name(r))
            .collect();
        if exec_rets.is_empty() {
            g.ctx.line("return");
        } else if exec_rets.len() == 1 {
            g.ctx.line(&format!("return {}", exec_rets[0]));
        } else {
            g.ctx.line(&format!("return ({})", exec_rets.join(", ")));
        }
        return Ok(());
    }
    let exec_vals = exec_return_values(all_returns, values);
    if exec_vals.is_empty() {
        g.ctx.line("return");
    } else if exec_vals.len() == 1 {
        let v = py_expr(g, exec_vals[0])?;
        g.ctx.line(&format!("return {v}"));
    } else {
        let vs: Vec<String> = exec_vals
            .iter()
            .map(|v| py_expr(g, v))
            .collect::<Result<_, _>>()?;
        g.ctx.line(&format!("return ({})", vs.join(", ")));
    }
    Ok(())
}

fn emit_match_stmt(
    g: &mut PyGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let sc_tmp = g.ctx.fresh_tmp("_m");
    let sc = py_expr(g, scrutinee)?;
    g.ctx.line(&format!("{sc_tmp} = {sc}"));
    for (idx, c) in cases.iter().enumerate() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let kw = if idx == 0 { "if" } else { "elif" };
        let mut binds = Vec::new();
        let cond = py_pattern_cond(g, &sc_tmp, &c.pattern, &mut binds)?;
        g.ctx.line(&format!("{kw} {cond}:"));
        g.ctx.indent();
        let before = g.ctx.writer.len();
        for (name, e) in binds {
            g.ctx.line(&format!("{name} = {e}"));
        }
        for s in &c.body {
            emit_stmt(g, s, all_returns, None)?;
        }
        if g.ctx.writer.len() == before {
            g.ctx.line("pass");
        }
        g.ctx.dedent();
    }
    Ok(())
}

fn emit_single_lhs_assign(
    g: &mut PyGen<'_>,
    lhs: &TypedAssignLhs,
    val: &str,
) -> Result<(), String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            let lname = g.ctx.lookup_local(*id, name);
            g.ctx.line(&format!("{lname} = {val}"));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let rs = py_expr(g, receiver)?;
            let fn_s = sanitize_ident(field, PY_RESERVED);
            g.ctx.line(&format!("{rs}.{fn_s} = {val}"));
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = py_expr(g, receiver)?;
            let i0 = match indices.first() {
                None => "0".to_owned(),
                Some(i) => py_expr(g, i)?,
            };
            g.ctx.line(&format!("{rs}[{i0}] = {val}"));
        }
    }
    Ok(())
}

fn py_pattern_cond(
    g: &mut PyGen<'_>,
    scrut: &str,
    pat: &TypedPattern,
    bindings: &mut Vec<(String, String)>,
) -> Result<String, String> {
    match pat {
        TypedPattern::Wildcard(_, _) => Ok("True".to_owned()),
        TypedPattern::Var(v) => {
            if !v.is_ghost {
                bindings.push((g.ctx.local_name(v), scrut.to_owned()));
            }
            Ok("True".to_owned())
        }
        TypedPattern::Lit(e) => {
            let ls = py_expr(g, e)?;
            Ok(format!("({scrut} == {ls})"))
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Python pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Python pattern".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, PY_RESERVED);
            let mut conds = vec![format!("isinstance({scrut}, {dt_name}.{cname})")];
            for (f, sub) in exec_pattern_ctor_args(ctor, args) {
                let fname = sanitize_ident(&f.name, PY_RESERVED);
                let access = format!("{scrut}.{fname}");
                conds.push(py_pattern_cond(g, &access, sub, bindings)?);
            }
            Ok(conds.join(" and "))
        }
        TypedPattern::Tuple { elems, .. } => {
            let mut conds = vec![format!("isinstance({scrut}, tuple)")];
            for (i, sub) in elems.iter().enumerate() {
                conds.push(py_pattern_cond(g, &format!("{scrut}[{i}]"), sub, bindings)?);
            }
            Ok(conds.join(" and "))
        }
        TypedPattern::Or { left, right, .. } => {
            let mut lb = Vec::new();
            let lc = py_pattern_cond(g, scrut, left, &mut lb)?;
            let mut rb = Vec::new();
            let rc = py_pattern_cond(g, scrut, right, &mut rb)?;
            let merged = merge_or_bindings(&lc, &lb, &rb, |cond, l_e, r_e| {
                format!("(({l_e}) if ({cond}) else ({r_e}))")
            });
            bindings.extend(merged);
            Ok(format!("(({lc}) or ({rc}))"))
        }
    }
}

fn py_default(cp: &CompiledProgram<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "False".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "0".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "\"\\0\"".to_owned(),
        Ty::Seq(inner) => {
            if matches!(inner.as_ref(), Ty::Char) {
                "\"\"".to_owned()
            } else {
                "[]".to_owned()
            }
        }
        Ty::Set(_) | Ty::ISet(_) => "frozenset()".to_owned(),
        Ty::MultiSet(_) => "_DafnyMultiSet()".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "{}".to_owned(),
        _ => "None".to_owned(),
    }
}

fn py_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Ok(if *b { "True" } else { "False" }.to_owned()),
        TypedExprKind::IntLit(s) | TypedExprKind::RealLit(s) => Ok(s.clone()),
        TypedExprKind::CharLit(s, _) => Ok(format!("'{}'", escape_char_lit(s, false))),
        TypedExprKind::StringLit(s, _) => Ok(format!("\"{}\"", escape_string_lit(s, false))),
        TypedExprKind::Local(id, name) => Ok(g.ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, _) => Ok(g.ctx.const_name(*id)),
        TypedExprKind::This => Ok("self".to_owned()),
        TypedExprKind::Null => Ok("None".to_owned()),
        TypedExprKind::Tuple(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| py_expr(g, e))
                .collect::<Result<_, _>>()?;
            if es.len() == 1 {
                Ok(format!("({},)", es[0]))
            } else {
                Ok(format!("({})", es.join(", ")))
            }
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            Ok(format!("({})[{index}]", py_expr(g, receiver)?))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => py_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => Ok(format!("len({})", py_expr(g, inner)?)),
        TypedExprKind::Unary { op, expr: inner } => {
            let s = py_expr(g, inner)?;
            match op {
                UnOp::Not => Ok(format!("(not ({s}))")),
                UnOp::Neg => Ok(format!("-({s})")),
                UnOp::BitNot => Ok(format!("~({s})")),
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            let ls = py_expr(g, left)?;
            let rs = py_expr(g, right)?;
            py_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => py_chained_rel(g, first, ops),
        TypedExprKind::Cast { expr: inner, to } => py_cast_expr(g, inner, to),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. } => py_datatype_expr(g, expr),
        TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => py_call_and_heap_expr(g, expr),
        TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. }
        | TypedExprKind::RealFloor(_) => py_index_and_member_expr(g, expr),
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. } => py_control_expr(g, expr),
        TypedExprKind::SetComprehension { .. } => {
            Err("set/map comprehension is not supported in executable Python codegen".to_owned())
        }
        TypedExprKind::Quantifier { .. } => {
            Err("quantifier expression is not supported in executable Python codegen".to_owned())
        }
        TypedExprKind::IsType { .. } => {
            Err("runtime `is` type test is not supported in Python codegen".to_owned())
        }
        TypedExprKind::ArrowRequires { .. }
        | TypedExprKind::ArrowReads { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::PrefixEq { .. }
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {
            Err("ghost or invalid expression encountered in executable Python codegen".to_owned())
        }
    }
}

fn py_collection_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| py_expr(g, e))
                .collect::<Result<_, _>>()?;
            if expr.ty.is_string() {
                Ok(format!("\"\".join([{}])", es.join(", ")))
            } else {
                Ok(format!("[{}]", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = py_expr(g, len)?;
            let is = py_expr(g, init)?;
            Ok(format!("[({is})(_i) for _i in range({ls})]"))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in Python codegen".to_owned());
            }
            let es: Vec<String> = elems
                .iter()
                .map(|e| py_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("frozenset([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| py_expr(g, e))
                .collect::<Result<_, _>>()?;
            Ok(format!("_DafnyMultiSet.from_iter([{}])", es.join(", ")))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = py_expr(g, inner)?;
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::MultiSet(_)) {
                Ok(ins)
            } else {
                Ok(format!("_DafnyMultiSet.from_iter({ins})"))
            }
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in Python codegen".to_owned());
            }
            let es: Vec<String> = entries
                .iter()
                .map(|(k, v)| Ok(format!("{}: {}", py_expr(g, k)?, py_expr(g, v)?)))
                .collect::<Result<_, String>>()?;
            Ok(format!("{{{}}}", es.join(", ")))
        }
        _ => Err("internal error in py_collection_expr".to_owned()),
    }
}

fn py_chained_rel(
    g: &mut PyGen<'_>,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("True".to_owned());
    }
    if ops.len() == 1 {
        let ls = py_expr(g, first)?;
        let rs = py_expr(g, &ops[0].1)?;
        return py_binary_parts(g.ctx.cp, ops[0].0, &ls, &first.ty, &rs, &ops[0].1.ty);
    }
    let mut tmps = Vec::with_capacity(ops.len());
    let mut arg_exprs = Vec::with_capacity(ops.len());
    let first_tmp = g.ctx.fresh_tmp("_cr");
    tmps.push(first_tmp.clone());
    arg_exprs.push(py_expr(g, first)?);

    let mut prev_var = first_tmp;
    let mut prev_ty = &first.ty;
    let mut checks = Vec::with_capacity(ops.len());
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        if idx + 1 < ops.len() {
            let tmp = g.ctx.fresh_tmp("_cr");
            arg_exprs.push(py_expr(g, rhs)?);
            checks.push(format!(
                "({})",
                py_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &tmp, &rhs.ty)?
            ));
            tmps.push(tmp.clone());
            prev_var = tmp;
            prev_ty = &rhs.ty;
        } else {
            let rs = py_expr(g, rhs)?;
            checks.push(format!(
                "({})",
                py_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &rs, &rhs.ty)?
            ));
        }
    }
    Ok(format!(
        "(lambda {}: {})({})",
        tmps.join(", "),
        checks.join(" and "),
        arg_exprs.join(", ")
    ))
}

fn py_cast_expr(g: &mut PyGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let s = py_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat) => Ok(format!("ord({s})")),
        (Ty::Int | Ty::Nat, Ty::Char) => Ok(format!("chr({s})")),
        (_, Ty::Real) => Ok(format!("float({s})")),
        (Ty::Real, Ty::Int | Ty::Nat) => Ok(format!("math.floor({s})")),
        _ => Ok(s),
    }
}

fn py_datatype_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Python constructor".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Python datatype".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, PY_RESERVED);
            let cargs: Vec<String> = exec_ctor_args(ctor, args)
                .into_iter()
                .map(|(_, a)| py_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("{dt_name}.{cname}({})", cargs.join(", ")))
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Python discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Python discriminator".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, PY_RESERVED);
            Ok(format!(
                "isinstance({}, {dt_name}.{cname})",
                py_expr(g, receiver)?
            ))
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            field_name,
            ..
        } => Ok(format!(
            "({}).{}",
            py_expr(g, receiver)?,
            sanitize_ident(field_name, PY_RESERVED)
        )),
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let r_s = py_expr(g, receiver)?;
            let mut non_ghost_names = HashSet::new();
            if let Some(dt) = g.ctx.cp.datatypes.get(datatype) {
                for c in &dt.ctors {
                    for p in &c.params {
                        if !p.is_ghost {
                            non_ghost_names.insert(p.name.as_str());
                        }
                    }
                }
            }
            let mut kw_args = Vec::new();
            for (k, v) in updates {
                if non_ghost_names.is_empty() || non_ghost_names.contains(k.as_str()) {
                    kw_args.push(format!(
                        "{}={}",
                        sanitize_ident(k, PY_RESERVED),
                        py_expr(g, v)?
                    ));
                }
            }
            if kw_args.is_empty() {
                Ok(r_s)
            } else {
                Ok(format!("replace({r_s}, {})", kw_args.join(", ")))
            }
        }
        _ => Err("internal error in py_datatype_expr".to_owned()),
    }
}

fn py_call_and_heap_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            let fname = g.ctx.fn_name(*func);
            let f_hir = g.ctx.cp.functions.get(func).copied();
            let cargs: Vec<String> = exec_call_args(f_hir.map(|f| f.params.as_slice()), args)
                .into_iter()
                .map(|a| py_expr(g, a))
                .collect::<Result<_, _>>()?;
            if let Some(recv) = receiver
                && f_hir.is_some_and(|f| !f.is_static)
            {
                Ok(format!(
                    "{}.{fname}({})",
                    py_expr(g, recv)?,
                    cargs.join(", ")
                ))
            } else if let Some(oid) = f_hir.and_then(|f| f.enclosing_datatype) {
                Ok(format!(
                    "{}.{fname}({})",
                    g.ctx.ty_name(oid),
                    cargs.join(", ")
                ))
            } else {
                Ok(format!("{fname}({})", cargs.join(", ")))
            }
        }
        TypedExprKind::Apply { callee, args } => {
            let cs = py_expr(g, callee)?;
            let as_s: Vec<String> = args
                .iter()
                .map(|a| py_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("({cs})({})", as_s.join(", ")))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => Ok(format!(
            "({}).{}",
            py_expr(g, receiver)?,
            sanitize_ident(field, PY_RESERVED)
        )),
        TypedExprKind::ArrayLength { receiver, .. } => {
            Ok(format!("len({})", py_expr(g, receiver)?))
        }
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            args,
            ..
        } => py_new_object(g, *class_id, *ctor_id, args),
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => py_new_array(g, elem_ty, dims, init.as_deref()),
        _ => Err("internal error in py_call_and_heap_expr".to_owned()),
    }
}

fn py_index_and_member_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = py_expr(g, receiver)?;
            let i0 = match indices.first() {
                None => "0".to_owned(),
                Some(i) => py_expr(g, i)?,
            };
            Ok(format!("({rs})[{i0}]"))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = py_expr(g, receiver)?;
            let is = py_expr(g, index)?;
            let vs = py_expr(g, value)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => {
                    Ok(format!("_dafny_map_update({rs}, {is}, {vs})"))
                }
                Ty::MultiSet(_) => Ok(format!("({rs}).update({is}, {vs})")),
                _ => Ok(format!("_dafny_seq_update({rs}, {is}, {vs})")),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = py_expr(g, receiver)?;
            let ss = match start.as_ref() {
                None => String::new(),
                Some(s) => py_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => String::new(),
                Some(e) => py_expr(g, e)?,
            };
            Ok(format!("({rs})[{ss}:{es}]"))
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = py_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!("frozenset(({rs}).keys())")),
                MapMemberKind::Values => Ok(format!("frozenset(({rs}).values())")),
                MapMemberKind::Items => Ok(format!("frozenset(({rs}).items())")),
            }
        }
        TypedExprKind::RealFloor(inner) => Ok(format!("math.floor({})", py_expr(g, inner)?)),
        _ => Err("internal error in py_index_and_member_expr".to_owned()),
    }
}

fn py_new_object(
    g: &mut PyGen<'_>,
    class_id: Option<DefId>,
    ctor_id: Option<DefId>,
    args: &[TypedExpr],
) -> Result<String, String> {
    let Some(cid) = class_id else {
        return Ok("None".to_owned());
    };
    let cname = g.ctx.ty_name(cid);
    if let Some(ctor) = ctor_id {
        let ctor_hir = g.ctx.cp.methods.get(&ctor).copied();
        if ctor_hir.is_some_and(|m| m.is_ghost) {
            return Ok(format!("{cname}()"));
        }
        let mname = g.ctx.method_name(ctor);
        let cargs: Vec<String> = exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args)
            .into_iter()
            .map(|a| py_expr(g, a))
            .collect::<Result<_, _>>()?;
        let obj = g.ctx.fresh_tmp("_o");
        Ok(format!(
            "(lambda {obj}: ({obj}.{mname}({}), {obj})[1])({cname}())",
            cargs.join(", ")
        ))
    } else {
        Ok(format!("{cname}()"))
    }
}

fn py_new_array(
    g: &mut PyGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    if dims.is_empty() {
        match init {
            None => Ok("_DafnyArray()".to_owned()),
            Some(e) => Ok(format!("_DafnyArray({})", py_expr(g, e)?)),
        }
    } else {
        let d0 = match dims.first() {
            None => "0".to_owned(),
            Some(d) => py_expr(g, d)?,
        };
        if let Some(e) = init {
            let f_s = py_expr(g, e)?;
            Ok(format!("_DafnyArray([({f_s})(_i) for _i in range({d0})])"))
        } else {
            let val = py_default(g.ctx.cp, elem_ty);
            Ok(format!("_DafnyArray([{val} for _ in range({d0})])"))
        }
    }
}

fn py_control_expr(g: &mut PyGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(({}) if ({}) else ({}))",
            py_expr(g, then_branch)?,
            py_expr(g, cond)?,
            py_expr(g, else_branch)?
        )),
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            if *is_such_that {
                return Err(
                    "executable let-such-that (`:|`) expression is not supported in Python codegen"
                        .to_owned(),
                );
            }
            let mut params = Vec::new();
            let mut args = Vec::new();
            for (v, r) in exec_let_bindings(vars, rhs) {
                params.push(g.ctx.local_name(v));
                args.push(py_expr(g, r)?);
            }
            let bs = py_expr(g, body)?;
            if params.is_empty() {
                Ok(bs)
            } else {
                Ok(format!(
                    "(lambda {}: {bs})({})",
                    params.join(", "),
                    args.join(", ")
                ))
            }
        }
        TypedExprKind::Match { scrutinee, cases } => py_match_expr(g, scrutinee, cases),
        TypedExprKind::Lambda { params, body, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| g.ctx.local_name(p))
                .collect();
            Ok(format!("(lambda {}: {})", ps.join(", "), py_expr(g, body)?))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) {
                py_expr(g, inner)
            } else {
                Err(
                    "non-ghost statement expression is not supported in Python expressions"
                        .to_owned(),
                )
            }
        }
        _ => Err("internal error in py_control_expr".to_owned()),
    }
}

fn py_match_expr(
    g: &mut PyGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let sc = py_expr(g, scrutinee)?;
    let scrut_var = g.ctx.fresh_tmp("_pm");
    let mut acc = "(_dafny_expect(False, \"non-exhaustive match\"))".to_owned();
    for c in cases.iter().rev() {
        g.ctx.register_pattern_aliases(&c.pattern);
        let mut binds = Vec::new();
        let cond = py_pattern_cond(g, &scrut_var, &c.pattern, &mut binds)?;
        let body_s = py_expr(g, &c.body)?;
        let branch = if binds.is_empty() {
            body_s
        } else {
            let ps: Vec<&str> = binds.iter().map(|(n, _)| n.as_str()).collect();
            let es: Vec<&str> = binds.iter().map(|(_, e)| e.as_str()).collect();
            format!("(lambda {}: {body_s})({})", ps.join(", "), es.join(", "))
        };
        acc = format!("(({branch}) if ({cond}) else ({acc}))");
    }
    Ok(format!("(lambda {scrut_var}: {acc})({sc})"))
}

fn py_binary_parts(
    cp: &CompiledProgram<'_>,
    op: BinOp,
    ls: &str,
    lty_raw: &Ty,
    rs: &str,
    _rty_raw: &Ty,
) -> Result<String, String> {
    let lty = cp.unwrap_ty(lty_raw);
    match op {
        BinOp::Equiv | BinOp::Eq => Ok(format!("(({ls}) == ({rs}))")),
        BinOp::Neq => Ok(format!("(({ls}) != ({rs}))")),
        BinOp::Implies => Ok(format!("((not ({ls})) or ({rs}))")),
        BinOp::Explies => Ok(format!("(({ls}) or (not ({rs})))")),
        BinOp::And => Ok(format!("(({ls}) and ({rs}))")),
        BinOp::Or => Ok(format!("(({ls}) or ({rs}))")),
        BinOp::Lt => match lty {
            Ty::Seq(_) => Ok(format!("_dafny_seq_prefix({ls}, {rs}, True)")),
            _ => Ok(format!("(({ls}) < ({rs}))")),
        },
        BinOp::Le => match lty {
            Ty::Seq(_) => Ok(format!("_dafny_seq_prefix({ls}, {rs}, False)")),
            _ => Ok(format!("(({ls}) <= ({rs}))")),
        },
        BinOp::Gt => Ok(format!("(({ls}) > ({rs}))")),
        BinOp::Ge => Ok(format!("(({ls}) >= ({rs}))")),
        BinOp::Disjoint => Ok(format!("(({ls}).isdisjoint({rs}))")),
        BinOp::In => Ok(format!("(({ls}) in ({rs}))")),
        BinOp::NotIn => Ok(format!("(({ls}) not in ({rs}))")),
        BinOp::Add => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("(({ls}) | ({rs}))")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("({{**({ls}), **({rs})}})")),
            _ => Ok(format!("(({ls}) + ({rs}))")),
        },
        BinOp::Sub => match lty {
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!(
                "({{_k: _v for _k, _v in ({ls}).items() if _k not in ({rs})}})"
            )),
            _ => Ok(format!("(({ls}) - ({rs}))")),
        },
        BinOp::Mul => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("(({ls}) & ({rs}))")),
            _ => Ok(format!("(({ls}) * ({rs}))")),
        },
        BinOp::Div => match lty {
            Ty::Real => Ok(format!("(({ls}) / ({rs}))")),
            _ => Ok(format!("_dafny_div({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("_dafny_mod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(format!("(({ls}) << ({rs}))")),
        BinOp::ShiftRight => Ok(format!("(({ls}) >> ({rs}))")),
        BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            Err("bitvector rotate is not supported in executable Python codegen".to_owned())
        }
        BinOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
        BinOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
        BinOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => Err(
            "decreases relation operator is not supported in executable Python codegen".to_owned(),
        ),
    }
}
