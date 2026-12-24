//! The entry point of `dafny test`: it runs each `{:test}` method and prints the result.

use bayleaf_resolve::hir::{
    MethodHir, TypedAssignLhs, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind, VarDeclHir,
};
use bayleaf_resolve::types::{LocalId, Ty};

use crate::common::CodegenCtx;
use crate::dast::CompiledProgram;

/// The statements that differ between the targets.
pub struct TestSyntax {
    /// Declares the variable that tells if all tests passed.
    pub begin: &'static str,
    pub try_open: &'static str,
    /// The lines from the end of the `try` body to the end of the handler of a halt.
    pub catch: &'static [&'static str],
    pub if_open: (&'static str, &'static str),
    pub if_else: &'static str,
    pub if_close: &'static str,
    /// Records that a test failed.
    pub fail: &'static str,
    /// Halts with the text between the two parts if a test failed.
    pub finish: (&'static str, &'static str),
}

/// A code generator that can emit the entry point of `dafny test`.
pub trait TestTarget<'a> {
    const SYNTAX: TestSyntax;
    fn ctx(&mut self) -> &mut CodegenCtx<'a>;
    fn emit_stmts(&mut self, stmts: &[TypedStmt]) -> Result<(), String>;
    fn emit_expr(&mut self, e: &TypedExpr) -> Result<String, String>;
}

/// Emits the calls of all tests, in the order and with the output of Dafny.
pub fn emit_tests<'a, G: TestTarget<'a>>(g: &mut G) -> Result<(), String> {
    let cp = g.ctx().cp;
    let line = |g: &mut G, text: &str| {
        if !text.is_empty() {
            g.ctx().line(text);
        }
    };
    line(g, G::SYNTAX.begin);
    for (idx, method) in cp.test_methods.iter().enumerate() {
        g.emit_stmts(&[print_stmt(
            method,
            vec![text(method, &format!("{}: ", method.full_name))],
        )])?;
        line(g, G::SYNTAX.try_open);
        g.ctx().indent();
        let passed = print_stmt(method, vec![text(method, "PASSED\n")]);
        let (call, result) = call_stmts(cp, method, idx);
        g.emit_stmts(&call)?;
        let is_failure = result.as_ref().and_then(|r| is_failure_call(cp, r));
        if let (Some(result), Some(is_failure)) = (result, is_failure) {
            let cond = g.emit_expr(&is_failure)?;
            let (pre, post) = G::SYNTAX.if_open;
            line(g, &format!("{pre}{cond}{post}"));
            g.ctx().indent();
            let parts = vec![text(method, "FAILED\n\t"), result, text(method, "\n")];
            g.emit_stmts(&[print_stmt(method, parts)])?;
            line(g, G::SYNTAX.fail);
            g.ctx().dedent();
            line(g, G::SYNTAX.if_else);
            g.ctx().indent();
            g.emit_stmts(&[passed])?;
            g.ctx().dedent();
            line(g, G::SYNTAX.if_close);
        } else {
            g.emit_stmts(&[passed])?;
        }
        g.ctx().dedent();
        for text in G::SYNTAX.catch {
            line(g, text);
        }
    }
    let at = crate::dast::escape_string_lit(&cp.first_token_prefix(), false);
    let (pre, post) = G::SYNTAX.finish;
    line(
        g,
        &format!("{pre}{at}Test failures occurred: see above.\\n{post}"),
    );
    Ok(())
}

fn text(method: &MethodHir, s: &str) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::StringLit(s.to_owned(), None),
        ty: Ty::Seq(Box::new(Ty::Char)),
        span: method.span,
    }
}

fn print_stmt(method: &MethodHir, args: Vec<TypedExpr>) -> TypedStmt {
    TypedStmt {
        kind: TypedStmtKind::Print(args),
        span: method.span,
    }
}

/// The call of a test, and the variable that holds its result.
fn call_stmts(
    cp: &CompiledProgram<'_>,
    method: &MethodHir,
    idx: usize,
) -> (Vec<TypedStmt>, Option<TypedExpr>) {
    let stmt = |kind| TypedStmt {
        kind,
        span: method.span,
    };
    let mut stmts = Vec::new();
    let mut outs = Vec::new();
    let mut result = None;
    if let Some(ret) = method.returns.first().filter(|r| !r.is_ghost) {
        let offset = u32::try_from(idx).unwrap_or(0);
        let id = LocalId(cp.program.next_local_id.saturating_add(offset));
        let name = format!("result{idx}");
        stmts.push(stmt(TypedStmtKind::VarDecl {
            vars: vec![VarDeclHir {
                id,
                name: name.clone(),
                ..ret.clone()
            }],
            init: None,
        }));
        outs.push(TypedAssignLhs::Local(
            id,
            name.clone(),
            ret.ty.clone(),
            method.span,
        ));
        result = Some(TypedExpr {
            kind: TypedExprKind::Local(id, name),
            ty: ret.ty.clone(),
            span: method.span,
        });
    }
    stmts.push(stmt(TypedStmtKind::MethodCall {
        method: method.id,
        type_args: Vec::new(),
        receiver: None,
        prefix_k: None,
        args: Vec::new(),
        outs,
        by_block: None,
    }));
    (stmts, result)
}

/// The call `result.IsFailure()`, if the type of `result` has that member.
fn is_failure_call(cp: &CompiledProgram<'_>, result: &TypedExpr) -> Option<TypedExpr> {
    let owner = match cp.unwrap_ty(&result.ty) {
        Ty::Datatype { id, .. } | Ty::Class { id, .. } | Ty::Trait { id, .. } => *id,
        _ => return None,
    };
    let func = (cp.program.functions.iter())
        .find(|f| f.enclosing_datatype == Some(owner) && f.name == "IsFailure")?;
    Some(TypedExpr {
        kind: TypedExprKind::FunctionCall {
            func: func.id,
            type_args: Vec::new(),
            receiver: Some(Box::new(result.clone())),
            prefix_k: None,
            args: Vec::new(),
        },
        ty: Ty::Bool,
        span: result.span,
    })
}

/// The byte offset of the first token of a file, after white space and comments.
pub fn first_token_offset(text: &str) -> u32 {
    let mut chars = text.char_indices().peekable();
    let mut depth = 0_usize;
    let mut in_line_comment = false;
    while let Some((at, c)) = chars.next() {
        let next = chars.peek().map(|(_, n)| *n);
        if in_line_comment {
            in_line_comment = c != '\n';
        } else if c == '/' && next == Some('*') {
            depth += 1;
            chars.next();
        } else if depth > 0 {
            if c == '*' && next == Some('/') {
                depth -= 1;
                chars.next();
            }
        } else if c == '/' && next == Some('/') {
            in_line_comment = true;
        } else if !c.is_whitespace() {
            return u32::try_from(at).unwrap_or(0);
        }
    }
    0
}
