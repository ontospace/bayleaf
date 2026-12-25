//! The order in which Dafny compiles modules. It decides the order of tests.

use std::collections::{HashMap, HashSet};

use bayleaf_syntax::{Ident, ModuleDecl, Program, TopDecl};

/// Lists the paths of all modules. A module comes after the modules in it and after the modules
/// that it imports or refines, in the order of their declarations.
#[must_use]
pub fn module_order<'a>(programs: impl IntoIterator<Item = &'a Program>) -> Vec<Vec<String>> {
    let mut modules = Modules::default();
    for program in programs {
        modules.collect(&program.decls, &[]);
    }
    let mut order = Vec::new();
    let mut seen = HashSet::new();
    for path in &modules.paths {
        modules.visit(path, &mut seen, &mut order);
    }
    order
}

#[derive(Default)]
struct Modules<'a> {
    /// In the order of the source text, a module before the modules in it.
    paths: Vec<Vec<String>>,
    by_path: HashMap<Vec<String>, &'a ModuleDecl>,
}

fn names(path: &[Ident]) -> Vec<String> {
    path.iter().map(|part| part.name.clone()).collect()
}

impl<'a> Modules<'a> {
    fn collect(&mut self, decls: &'a [TopDecl], scope: &[String]) {
        for decl in decls {
            if let TopDecl::Module(module) = decl {
                let path = [scope, &names(&module.name)].concat();
                self.paths.push(path.clone());
                self.by_path.insert(path.clone(), module);
                self.collect(&module.decls, &path);
            }
        }
    }

    fn visit(&self, path: &[String], seen: &mut HashSet<Vec<String>>, out: &mut Vec<Vec<String>>) {
        let Some(module) = self.by_path.get(path) else {
            return;
        };
        if !seen.insert(path.to_vec()) {
            return;
        }
        if let Some(target) = &module.refines {
            self.visit_target(path, target, seen, out);
        }
        for decl in &module.decls {
            match decl {
                TopDecl::Import(import) => self.visit_target(path, &import.target, seen, out),
                TopDecl::Module(nested) => {
                    self.visit(&[path, &names(&nested.name)].concat(), seen, out);
                }
                _ => {}
            }
        }
        out.push(path.to_vec());
    }

    /// Visits the module that the first name of `target` gives in the innermost scope around `from`.
    fn visit_target(
        &self,
        from: &[String],
        target: &[Ident],
        seen: &mut HashSet<Vec<String>>,
        out: &mut Vec<Vec<String>>,
    ) {
        let target = names(target);
        for depth in (0..=from.len()).rev() {
            for length in 1..=target.len() {
                let path = [&from[..depth], &target[..length]].concat();
                if self.by_path.contains_key(&path) {
                    self.visit(&path, seen, out);
                    return;
                }
            }
        }
    }
}
