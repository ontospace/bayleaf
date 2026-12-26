//! The order in which Dafny translates the members of a program.
//!
//! A module comes after its nested modules and after those that it imports. In a module, the
//! members that are in no type come first.

use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_syntax::{Ident, LoadedUnit, TopDecl};

type Path = Vec<String>;

struct Module<'a> {
    path: Path,
    decls: &'a [TopDecl],
    refines: Option<Path>,
}

/// The position of each method and function in the translated program.
pub(super) fn member_order(units: &[LoadedUnit]) -> HashMap<Span, usize> {
    let mut modules = Vec::new();
    let (roots, included): (Vec<_>, Vec<_>) = units.iter().partition(|u| u.is_root);
    for unit in roots.into_iter().chain(included) {
        collect(&unit.program.decls, &Vec::new(), &mut modules);
    }
    let index: HashMap<&Path, usize> = modules.iter().zip(0..).map(|(m, i)| (&m.path, i)).collect();
    let mut order = Vec::new();
    let mut seen = HashSet::new();
    for start in 0..modules.len() {
        visit(start, &modules, &index, &mut seen, &mut order);
    }
    let mut out = HashMap::new();
    for module in order {
        let (members, types): (Vec<_>, Vec<_>) =
            modules[module].decls.iter().partition(|d| is_member(d));
        let in_types = types.into_iter().flat_map(type_members);
        for member in members.into_iter().chain(in_types) {
            let span = match member {
                TopDecl::Method(m) => m.span,
                TopDecl::Function(f) => f.span,
                _ => continue,
            };
            let next = out.len();
            out.insert(span, next);
        }
    }
    out
}

fn names(path: &[Ident]) -> Path {
    path.iter().map(|n| n.name.clone()).collect()
}

fn collect<'a>(decls: &'a [TopDecl], prefix: &Path, out: &mut Vec<Module<'a>>) {
    for decl in decls {
        if let TopDecl::Module(m) = decl {
            let path = [prefix.clone(), names(&m.name)].concat();
            out.push(Module {
                path: path.clone(),
                decls: &m.decls,
                refines: m.refines.as_deref().map(names),
            });
            collect(&m.decls, &path, out);
        }
    }
}

fn visit(
    at: usize,
    modules: &[Module<'_>],
    index: &HashMap<&Path, usize>,
    seen: &mut HashSet<usize>,
    order: &mut Vec<usize>,
) {
    if !seen.insert(at) {
        return;
    }
    let module = &modules[at];
    let mut needed: Vec<usize> = module
        .refines
        .iter()
        .filter_map(|target| find(target, &module.path, index))
        .collect();
    for decl in module.decls {
        match decl {
            TopDecl::Import(import) => {
                needed.extend(find(&names(&import.target), &module.path, index));
            }
            TopDecl::Module(nested) => {
                let path = [module.path.clone(), names(&nested.name)].concat();
                needed.extend(index.get(&path));
            }
            _ => {}
        }
    }
    for next in needed {
        visit(next, modules, index, seen, order);
    }
    order.push(at);
}

/// The module `target` as a module at `from` sees it: the innermost scope that has it.
fn find(target: &Path, from: &Path, index: &HashMap<&Path, usize>) -> Option<usize> {
    (0..=from.len()).rev().find_map(|depth| {
        let scope: Path = from.iter().take(depth).cloned().collect();
        index.get(&[scope, target.clone()].concat()).copied()
    })
}

fn is_member(decl: &TopDecl) -> bool {
    type_members(decl).is_empty()
}

fn type_members(decl: &TopDecl) -> &[TopDecl] {
    match decl {
        TopDecl::Class(d) => &d.members,
        TopDecl::Trait(d) => &d.members,
        TopDecl::Datatype(d) => &d.members,
        TopDecl::Newtype(d) => &d.members,
        TopDecl::TypeDecl(d) => &d.members,
        _ => &[],
    }
}
