//! The entry point of `dafny test`: it runs each `{:test}` method and prints the result.

use bayleaf_resolve::hir::{
    MethodHir, ResolvedProgram, TypedAssignLhs, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind,
    VarDeclHir,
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
            vec![text(
                method,
                &format!("{}: ", qualified_name(cp.program, method)),
            )],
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

/// The name of a method with its modules and its type.
pub fn qualified_name(program: &ResolvedProgram, method: &MethodHir) -> String {
    let owner = method.enclosing_datatype.and_then(|id| {
        let class = (program.classes.iter()).find(|c| c.id == id);
        (class.map(|c| &c.name))
            .or_else(|| {
                let datatype = program.datatypes.iter().find(|d| d.id == id);
                datatype.map(|d| &d.name)
            })
            .or_else(|| program.traits.iter().find(|t| t.id == id).map(|t| &t.name))
            .or_else(|| (program.newtypes.iter().find(|n| n.id == id)).map(|n| &n.name))
            .or_else(|| program.opaques.iter().find(|o| o.id == id).map(|o| &o.name))
    });
    let Some(owner) = owner else {
        return method.full_name.clone();
    };
    (method.module_path.iter().chain([owner, &method.name]))
        .map(String::as_str)
        .collect::<Vec<_>>()
        .join(".")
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
    let ret = method.returns.first().filter(|r| !r.is_ghost);
    let result = ret.map(|ret| {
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
        TypedExpr {
            kind: TypedExprKind::Local(id, name),
            ty: ret.ty.clone(),
            span: method.span,
        }
    });
    stmts.push(stmt(TypedStmtKind::MethodCall {
        at_label: None,
        method: method.id,
        owner_args: Vec::new(),
        type_args: Vec::new(),
        receiver: None,
        prefix_k: None,
        args: Vec::new(),
        outs,
        by_block: None,
    }));
    (stmts, result)
}

/// The call `result.IsFailure()`, if Dafny checks the type of `result` for a failure. Dafny looks at
/// the declaration that the type names: a subset type and a non-null class type have no members.
fn is_failure_call(cp: &CompiledProgram<'_>, result: &TypedExpr) -> Option<TypedExpr> {
    let mut ty = &result.ty;
    while let Ty::Opaque { id, .. } = ty {
        ty = cp.program.refined_opaque_tys.get(id)?;
    }
    let owner = match ty {
        Ty::Datatype { id, .. }
        | Ty::Newtype { id, .. }
        | Ty::Class {
            id, nullable: true, ..
        }
        | Ty::Trait {
            id, nullable: true, ..
        } => *id,
        _ => return None,
    };
    let func = (cp.program.functions.iter())
        .find(|f| f.enclosing_datatype == Some(owner) && f.name == "IsFailure")?;
    Some(TypedExpr {
        kind: TypedExprKind::FunctionCall {
            at_label: None,
            func: func.id,
            owner_args: Vec::new(),
            type_args: Vec::new(),
            receiver: Some(Box::new(result.clone())),
            prefix_k: None,
            args: Vec::new(),
        },
        ty: Ty::Bool,
        span: result.span,
    })
}
