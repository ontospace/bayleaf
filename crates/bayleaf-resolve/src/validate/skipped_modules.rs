//! Modules that Dafny does not check because a module that they import or contain has errors.

use std::collections::{HashMap, HashSet};

use bayleaf_core::{Diagnostic, Span};
use bayleaf_syntax::{Ident, LoadedUnit, ModuleDecl, TopDecl};

use super::duplicate_names::find_duplicate_names;
use crate::model::scope::ResolverCtx;
use crate::passes::decl_resolve::PendingUnits;

/// Removes the errors of modules that Dafny does not check. A module that contains the failed one
/// gets an error about that, unless there is nothing to check in it.
pub fn skip_dependent_modules(ctx: &mut ResolverCtx, pending: &PendingUnits, units: &[LoadedUnit]) {
    let duplicates = find_duplicate_names(pending, units);
    if ctx.diagnostics.is_empty() && duplicates.is_empty() {
        return;
    }
    // Dafny looks for the imported modules only if their names in this module are right.
    if (ctx.diagnostics.iter()).any(|error| is_naming_error(&error.message)) {
        ctx.diagnostics
            .retain(|error| is_naming_error(&error.message));
        return;
    }
    if (ctx.diagnostics.iter()).any(|error| is_structure_error(&error.message)) {
        // The errors of the merge of refining modules come before these errors.
        let mut merge_errors = pending.merge_errors;
        ctx.diagnostics.retain(|error| {
            let is_merge_error = merge_errors > 0;
            merge_errors = merge_errors.saturating_sub(1);
            is_merge_error || is_structure_error(&error.message)
        });
        return;
    }
    let mut declarations = Declarations::default();
    for unit in units {
        declarations.add(ctx, pending, 0, &unit.program.decls);
    }
    let modules = &ctx.modules;
    let module_of = |diagnostic: &Diagnostic| {
        let module = pending.module_spans.module_at(diagnostic.span);
        // The second declaration of a module is an error of the module around it.
        let is_redeclared = (diagnostic.message.starts_with("to redeclare and refine ")
            || diagnostic.message.starts_with("a module ("))
            && (declarations.names.get(&module)).is_some_and(|n| n.span == diagnostic.span);
        let outer = modules[module].parent.filter(|_| is_redeclared);
        outer.unwrap_or(module)
    };
    let with_errors: HashSet<usize> = (ctx.diagnostics.iter())
        .filter(|error| !is_unknown_nested_module(&error.message))
        .map(module_of)
        .chain(duplicates.iter().map(|duplicate| duplicate.module))
        .collect();
    let mut modules = Modules {
        ctx,
        declarations: &declarations,
        with_errors: &with_errors,
        states: HashMap::new(),
    };
    for module in 0..ctx.modules.len() {
        modules.state(module);
    }
    let states = modules.states;
    ctx.skipped_modules = states
        .iter()
        .filter(|(_, state)| state.is_skipped)
        .map(|(&module, _)| module)
        .collect();
    let with_early_errors: HashSet<usize> = (duplicates.iter())
        .filter(|duplicate| !duplicate.is_member)
        .map(|duplicate| duplicate.module)
        .chain(
            (ctx.diagnostics.iter())
                .filter(|error| is_early_error(&error.message))
                .map(module_of),
        )
        .collect();
    // An unknown type in a declaration hides the errors in all bodies of the module.
    let with_unknown_types: HashSet<usize> = (ctx.diagnostics.iter())
        .take(ctx.declaration_error_count)
        .filter(|error| is_unknown_type(&error.message))
        .map(module_of)
        .collect();
    let mut declaration_errors = ctx.declaration_error_count;
    (ctx.diagnostics).retain(|diagnostic| {
        let module = module_of(diagnostic);
        let is_in_declaration = declaration_errors > 0;
        declaration_errors = declaration_errors.saturating_sub(1);
        let is_shown = !with_early_errors.contains(&module)
            || is_early_error(&diagnostic.message)
            || (is_in_declaration && is_unknown_type(&diagnostic.message));
        let is_shown = is_shown && (is_in_declaration || !with_unknown_types.contains(&module));
        !states[&module].is_skipped && is_shown
    });
    for duplicate in duplicates {
        if !duplicate.is_nullable_type || !states[&duplicate.module].is_skipped {
            ctx.error(duplicate.span, duplicate.message);
        }
    }
    let mut messages: Vec<(usize, usize)> = (states.iter())
        .filter(|(module, _)| declarations.with_content.contains(*module))
        .filter_map(|(module, state)| Some((*module, state.failed_nested?)))
        .collect();
    messages.sort_unstable();
    for (module, nested) in messages {
        let name = |module: usize| (declarations.names.get(&module)).map_or("_module", |n| &n.name);
        let message = format!(
            "not resolving module '{}' because there were errors in resolving its nested module '{}'",
            name(module),
            name(nested)
        );
        let position = declarations.names.get(&nested).map(|name| name.span);
        ctx.error(position.unwrap_or_else(Span::dummy), message);
    }
}

/// Whether an error stops the check of the module before Dafny resolves its bodies.
fn is_early_error(message: &str) -> bool {
    message.contains(" can only extend traits (found ")
        || message.contains(" is in a different module than trait ")
}

fn is_unknown_type(message: &str) -> bool {
    message.starts_with("Type or type parameter is not declared in this scope: ")
        || message.contains("' does not declare a type '")
        || message.starts_with("Wrong number of type arguments (")
        || message.starts_with("Type parameter expects no type arguments: ")
}

/// Whether an error is about the names of modules and imports.
fn is_naming_error(message: &str) -> bool {
    let starts = [
        "Duplicate module name: ",
        "Duplicate name of import: ",
        "Import declaration uses same name as a module",
    ];
    starts.iter().any(|start| message.starts_with(start))
}

/// Whether an error is about the structure of the modules. Dafny checks nothing else then.
fn is_structure_error(message: &str) -> bool {
    let starts = [
        "The abstract import named ",
        "a compiled module (",
        "module definition contains a cycle",
        "module import cycle",
        "cyclic module refinement",
    ];
    let is_unknown_module = message.starts_with("module ")
        && (message.ends_with(" does not exist") || message.contains(" exist (position 0 in "));
    is_unknown_module || starts.iter().any(|start| message.starts_with(start))
}

/// Whether the error is about `C` in `import B.C`. It does not stop the check of other modules.
fn is_unknown_nested_module(message: &str) -> bool {
    message.starts_with("module ") && message.contains(" does not exist (position ")
}

enum Dependency<'a> {
    Nested(usize),
    /// The local name of an import.
    Import(&'a str),
}

#[derive(Default)]
struct Declarations<'a> {
    names: HashMap<usize, &'a Ident>,
    /// The modules in each module and its imports, in the order of their declaration.
    dependencies: HashMap<usize, Vec<Dependency<'a>>>,
    /// The modules with declarations that need a check.
    with_content: HashSet<usize>,
}

impl<'a> Declarations<'a> {
    fn add(
        &mut self,
        ctx: &ResolverCtx,
        pending: &PendingUnits,
        module: usize,
        decls: &'a [TopDecl],
    ) {
        for decl in decls {
            match decl {
                TopDecl::Module(nested) => self.add_module(ctx, pending, nested),
                TopDecl::Import(import) => {
                    if let Some(name) = import.local_name.as_ref().or_else(|| import.target.last())
                    {
                        let dependencies = self.dependencies.entry(module).or_default();
                        dependencies.push(Dependency::Import(&name.name));
                    }
                }
                _ if is_empty(decl) => {}
                _ => {
                    self.with_content.insert(module);
                }
            }
        }
    }

    fn add_module(&mut self, ctx: &ResolverCtx, pending: &PendingUnits, decl: &'a ModuleDecl) {
        let module = pending.module_spans.module_at(decl.span);
        let mut current = module;
        // `module A.B` also declares `A`.
        for name in decl.name.iter().rev() {
            let outer = ctx.modules[current].parent.unwrap_or(0);
            if self.names.insert(current, name).is_none() {
                let dependencies = self.dependencies.entry(outer).or_default();
                dependencies.push(Dependency::Nested(current));
            }
            current = outer;
        }
        self.add(ctx, pending, module, &decl.decls);
    }
}

/// Whether Dafny has nothing to check in `decl`.
fn is_empty(decl: &TopDecl) -> bool {
    match decl {
        TopDecl::Module(_) | TopDecl::Import(_) | TopDecl::Export(_) => true,
        TopDecl::Class(c) => {
            c.members.is_empty()
                && c.extends.is_empty()
                && (c.attrs.is_empty() || !c.type_params.is_empty())
        }
        TopDecl::Trait(t) => {
            t.members.is_empty()
                && t.extends.is_empty()
                && (t.attrs.is_empty() || !t.type_params.is_empty())
        }
        TopDecl::Datatype(d) => {
            d.members.is_empty()
                && d.extends.is_empty()
                && (d.attrs.is_empty() || !d.type_params.is_empty())
                && d.ctors.iter().all(|ctor| ctor.params.is_empty())
        }
        TopDecl::TypeDecl(t) => {
            (t.attrs.is_empty() || !t.type_params.is_empty())
                && t.members.is_empty()
                && t.rhs.is_none()
        }
        _ => false,
    }
}

#[derive(Clone, Copy, Default)]
struct State {
    has_failed: bool,
    is_skipped: bool,
    failed_nested: Option<usize>,
}

struct Modules<'a> {
    ctx: &'a ResolverCtx,
    declarations: &'a Declarations<'a>,
    with_errors: &'a HashSet<usize>,
    states: HashMap<usize, State>,
}

impl Modules<'_> {
    fn state(&mut self, module: usize) -> State {
        if let Some(state) = self.states.get(&module) {
            return *state;
        }
        // This entry stops the recursion if modules depend on each other.
        self.states.insert(module, State::default());
        let declarations = self.declarations;
        let imports = &self.ctx.modules[module].alias_imports;
        let mut is_skipped = false;
        let mut failed_nested = None;
        for dependency in (declarations.dependencies.get(&module).into_iter()).flatten() {
            let target = match dependency {
                Dependency::Nested(nested) => Some(*nested),
                Dependency::Import(name) => imports.get(*name).map(|import| {
                    let source = self.ctx.modules[*import].export_source_mod;
                    source.unwrap_or(*import)
                }),
            };
            if let Some(target) = target
                && self.state(target).has_failed
            {
                is_skipped = true;
                failed_nested = matches!(dependency, Dependency::Nested(_)).then_some(target);
                break;
            }
        }
        // The errors of a refined module are also errors of the refining one, which is checked.
        let refined = self.ctx.modules[module].refined_module;
        let state = State {
            has_failed: is_skipped
                || self.with_errors.contains(&module)
                || refined.is_some_and(|refined| self.state(refined).has_failed),
            is_skipped,
            failed_nested,
        };
        self.states.insert(module, state);
        state
    }
}
