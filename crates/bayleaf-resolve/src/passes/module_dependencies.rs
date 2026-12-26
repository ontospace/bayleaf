//! The graph of the modules and their imports.
//!
//! As in Dafny, the names of the modules and the cycles are checked before a module is merged with
//! the module that it refines, and before any other declaration is resolved.

use std::collections::HashMap;

use bayleaf_core::{Diagnostic, Span};
use bayleaf_syntax::{Ident, ImportDecl, LoadedUnit, ModuleDecl, TopDecl};

use crate::model::scope::ResolverCtx;

/// A module or an import.
struct Node<'a> {
    label: String,
    at: Span,
    /// The module that contains the declaration.
    scope: usize,
    import: Option<&'a ImportDecl>,
    refining: Option<&'a ModuleDecl>,
    /// The refined module, or the first module in the path of the import.
    target: Option<usize>,
    children: Vec<usize>,
}

struct Graph<'a> {
    nodes: Vec<Node<'a>>,
    /// The nodes of the modules, by their index in the resolver.
    modules: HashMap<usize, usize>,
    /// The nodes of the imports, by module and name.
    imports: HashMap<(usize, &'a str), usize>,
}

/// Returns the names of the modules in the order in which Dafny resolves them. Each module comes after
/// the modules that it contains, refines or imports.
///
/// # Errors
/// Returns the errors after which Dafny does not resolve the program.
pub fn order_modules(
    ctx: &ResolverCtx,
    units: &[LoadedUnit],
) -> Result<Vec<Span>, Vec<Diagnostic>> {
    let Some(first) = units.first() else {
        return Ok(Vec::new());
    };
    let root = Node {
        label: String::new(),
        at: Span::new(first.file_id, 0, 0),
        scope: 0,
        import: None,
        refining: None,
        target: None,
        children: Vec::new(),
    };
    let mut graph = Graph {
        nodes: vec![root],
        modules: HashMap::from([(0, 0)]),
        imports: HashMap::new(),
    };
    for has_prefix in [false, true] {
        for unit in units {
            graph.collect(ctx, &unit.program.decls, 0, has_prefix);
        }
    }
    let mut errors = graph.find_targets(ctx);
    let (order, cycles) = graph.order();
    errors.extend(cycles);
    if errors.is_empty() {
        Ok(order)
    } else {
        Err(errors)
    }
}

/// The name that an import gives to its module.
fn import_name(import: &ImportDecl) -> Option<&Ident> {
    import.local_name.as_ref().or_else(|| import.target.last())
}

fn joined(path: &[Ident]) -> String {
    let names: Vec<&str> = path.iter().map(|part| part.name.as_str()).collect();
    names.join(".")
}

impl<'a> Graph<'a> {
    /// Dafny adds modules with a prefix, such as `module A.B`, after the other declarations.
    fn collect(&mut self, ctx: &ResolverCtx, decls: &'a [TopDecl], scope: usize, has_prefix: bool) {
        for decl in decls {
            match decl {
                TopDecl::Module(module) if (module.name.len() > 1) == has_prefix => {
                    if let Some((idx, node)) = self.module_node(ctx, module, scope) {
                        if let Some(name) = module.name.last() {
                            self.nodes[node].at = name.span;
                        }
                        if module.refines.is_some() {
                            self.nodes[node].refining = Some(module);
                        }
                        self.collect(ctx, &module.decls, idx, false);
                        self.collect(ctx, &module.decls, idx, true);
                    }
                }
                TopDecl::Import(import) if !has_prefix => {
                    let Some(name) = import_name(import) else {
                        continue;
                    };
                    let node = self.add(format!("import {}", name.name), name.span, scope);
                    self.nodes[node].import = Some(import);
                    self.imports.entry((scope, &name.name)).or_insert(node);
                }
                _ => {}
            }
        }
    }

    /// Returns the module and its node. `module A.B` also makes a node for `A`.
    fn module_node(
        &mut self,
        ctx: &ResolverCtx,
        module: &ModuleDecl,
        scope: usize,
    ) -> Option<(usize, usize)> {
        let mut found = None;
        let mut at = scope;
        for part in &module.name {
            let idx = *ctx.modules.get(at)?.submodules.get(&part.name)?;
            let node = match self.modules.get(&idx) {
                Some(&node) => node,
                None => self.add(format!("module {}", part.name), part.span, at),
            };
            self.modules.insert(idx, node);
            found = Some((idx, node));
            at = idx;
        }
        found
    }

    fn add(&mut self, label: String, at: Span, scope: usize) -> usize {
        let node = self.nodes.len();
        self.nodes.push(Node {
            label,
            at,
            scope,
            import: None,
            refining: None,
            target: None,
            children: Vec::new(),
        });
        if let Some(&parent) = self.modules.get(&scope) {
            self.nodes[parent].children.push(node);
        }
        node
    }

    /// Looks for `name` in `scope` and in the modules around it. An import sees the other imports of
    /// its own module only, and only if it does not name an export set.
    fn find(&self, ctx: &ResolverCtx, scope: usize, name: &str, node: usize) -> Option<usize> {
        let sees_import = |at: usize, other: usize| {
            self.nodes[node].import.is_none_or(|import| {
                at == self.nodes[node].scope && import.export_sets.is_empty() && other != node
            })
        };
        std::iter::successors(Some(scope), |&at| ctx.modules.get(at)?.parent).find_map(|at| {
            let module = ctx.modules.get(at)?.submodules.get(name);
            if let Some(found) = module.and_then(|idx| self.modules.get(idx)) {
                return Some(*found);
            }
            let import = self.imports.get(&(at, name)).copied();
            import.filter(|&other| sees_import(at, other))
        })
    }

    fn find_targets(&mut self, ctx: &ResolverCtx) -> Vec<Diagnostic> {
        let mut errors = Vec::new();
        let mut open = vec![0];
        while let Some(node) = open.pop() {
            let scope = self.nodes[node].scope;
            if let Some(module) = self.nodes[node].refining {
                let path = module.refines.as_deref().unwrap_or_default();
                if let Some(first) = path.first() {
                    let target = self.find(ctx, scope, &first.name, node);
                    let name = joined(path);
                    if target.is_none() {
                        let message =
                            format!("module {name} named as refinement base does not exist");
                        errors.push(Diagnostic::error(first.span, message));
                    } else if target == Some(node) {
                        let message = format!("module cannot refine itself: {name}");
                        errors.push(Diagnostic::error(first.span, message));
                    }
                    self.nodes[node].target = target.filter(|&t| t != node);
                }
            }
            if let Some(import) = self.nodes[node].import
                && let (Some(first), Some(last)) = (import.target.first(), import.target.last())
            {
                let target = self.find(ctx, scope, &first.name, node);
                self.nodes[node].target = target;
                let is_abstract = ctx.modules.get(scope).is_some_and(|m| m.is_abstract);
                if target.is_none() {
                    let at = if import.is_abstract {
                        self.nodes[node].at
                    } else {
                        last.span
                    };
                    errors.push(Diagnostic::error(at, missing_module(&import.target, 0)));
                } else if import.is_abstract && !is_abstract {
                    let name = import_name(import).map_or("", |n| n.name.as_str());
                    let message = format!(
                        "The abstract import named {name} (using :) may only be used in an abstract or replaceable module declaration"
                    );
                    errors.push(Diagnostic::error(self.nodes[node].at, message));
                }
            }
            open.extend(self.nodes[node].children.iter().rev());
        }
        errors
    }

    /// The names of the modules, each after those it depends on, and the errors for a maximal set of
    /// cycles that have no node in common.
    fn order(&self) -> (Vec<Span>, Vec<Diagnostic>) {
        #[derive(Clone, Copy, PartialEq)]
        enum State {
            New,
            Open,
            Done,
        }
        let successor = |node: usize, i: usize| -> Option<usize> {
            let Node {
                target, children, ..
            } = &self.nodes[node];
            target.iter().chain(children).nth(i).copied()
        };
        let mut errors = Vec::new();
        let mut order = Vec::new();
        let mut state = vec![State::New; self.nodes.len()];
        state[0] = State::Open;
        let mut stack = vec![(0, 0)];
        while let Some((node, i)) = stack.last_mut() {
            let Some(next) = successor(*node, *i) else {
                state[*node] = State::Done;
                if *node != 0 && self.nodes[*node].import.is_none() {
                    order.push(self.nodes[*node].at);
                }
                stack.pop();
                continue;
            };
            *i += 1;
            match state[next] {
                State::Done => {}
                State::New => {
                    state[next] = State::Open;
                    stack.push((next, 0));
                }
                State::Open => {
                    // A node that is `Done` here is part of a cycle that is already reported.
                    let open = stack
                        .iter()
                        .rev()
                        .take_while(|(n, _)| state[*n] == State::Open);
                    let mut cycle: Vec<usize> = open.map(|(n, _)| *n).collect();
                    let Some(start) = cycle.iter().position(|&n| n == next) else {
                        continue;
                    };
                    cycle.truncate(start + 1);
                    cycle.reverse();
                    for &n in &cycle {
                        state[n] = State::Done;
                    }
                    let labels: Vec<&str> = (cycle.iter().chain([&next]))
                        .map(|&n| self.nodes[n].label.as_str())
                        .collect();
                    errors.push(Diagnostic::error(
                        self.nodes[next].at,
                        format!(
                            "module definition contains a cycle (note: parent modules implicitly depend on submodules): {}",
                            labels.join(" -> ")
                        ),
                    ));
                }
            }
        }
        (order, errors)
    }
}

/// The error for the part of `path` at `position`.
pub(crate) fn missing_module(path: &[Ident], position: usize) -> String {
    let name = path.get(position).map_or("", |part| part.name.as_str());
    if path.len() == 1 {
        return format!("module {name} does not exist");
    }
    format!(
        "module {name} does not exist (position {position} in path {})",
        joined(path)
    )
}
