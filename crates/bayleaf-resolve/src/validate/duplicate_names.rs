//! Declarations with the same name in a module.

use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_syntax::{Ident, LoadedUnit, TopDecl};

use super::meta::is_inc;
use crate::passes::decl_resolve::{PendingUnits, undeclared_type};

pub struct DuplicateName {
    pub module: usize,
    pub span: Span,
    pub message: String,
    /// Dafny does not find `C?` if there is a second declaration of the class `C`. It reports this
    /// when it checks the module, thus not if it skips the module.
    pub is_nullable_type: bool,
    /// Whether the name is of a function, method or constant. The module is checked nevertheless.
    pub is_member: bool,
}

pub fn find_duplicate_names(pending: &PendingUnits, units: &[LoadedUnit]) -> Vec<DuplicateName> {
    let mut duplicates = Vec::new();
    let decls = units.iter().flat_map(|unit| &unit.program.decls).collect();
    // The modules that still need a check, with their declarations.
    let mut modules: Vec<(usize, Vec<&TopDecl>)> = vec![(0, decls)];
    while let Some((module, decls)) = modules.pop() {
        for decl in &decls {
            if let TopDecl::Module(nested) = decl {
                let nested_module = pending.module_spans.module_at(nested.span);
                modules.push((nested_module, nested.decls.iter().collect()));
            }
        }
        let mut errors = DuplicatesInModule {
            pending,
            module,
            duplicates: &mut duplicates,
        };
        errors.check(&decls);
    }
    duplicates
}

struct DuplicatesInModule<'a> {
    pending: &'a PendingUnits,
    module: usize,
    duplicates: &'a mut Vec<DuplicateName>,
}

impl DuplicatesInModule<'_> {
    fn check(&mut self, decls: &[&TopDecl]) {
        let mut members = HashSet::new();
        for name in decls.iter().filter_map(|decl| member_name(decl)) {
            if !members.insert(name.name.as_str()) {
                self.report(
                    name.span,
                    format!("Duplicate member name: {}", name.name),
                    false,
                );
            }
        }
        // Dafny declares the functions, methods and constants first.
        let mut counts: HashMap<&str, usize> = members.into_iter().map(|name| (name, 1)).collect();
        let modules: HashSet<&str> = (decls.iter())
            .filter(|decl| matches!(decl, TopDecl::Module(_)))
            .filter_map(|decl| Some(declaration_name(decl)?.name.as_str()))
            .collect();
        for decl in decls {
            let Some(name) = declaration_name(decl) else {
                continue;
            };
            let position = match decl {
                // `import opened A` is allowed beside the module `A`.
                TopDecl::Import(import)
                    if import.opened && modules.contains(name.name.as_str()) =>
                {
                    continue;
                }
                TopDecl::Import(import) if import.local_name.is_none() => import.span,
                _ => name.span,
            };
            let count = counts.entry(&name.name).or_default();
            *count += 1;
            if *count > 1 {
                let message = format!("duplicate name of top-level declaration: {}", name.name);
                self.report(position, message, false);
            }
        }
        for decl in decls {
            let name = match decl {
                TopDecl::Class(class) => &class.name,
                TopDecl::Trait(decl) => &decl.name,
                TopDecl::Iterator(iterator) => &iterator.name,
                _ => continue,
            };
            if counts
                .get(name.name.as_str())
                .is_some_and(|count| *count > 1)
            {
                self.report(name.span, undeclared_type(&format!("{}?", name.name)), true);
            }
        }
    }

    fn report(&mut self, span: Span, message: String, is_nullable_type: bool) {
        if !is_inc(self.pending, span) {
            self.duplicates.push(DuplicateName {
                module: self.module,
                span,
                is_nullable_type,
                is_member: message.starts_with("Duplicate member name"),
                message,
            });
        }
    }
}

/// The name of a function, method or constant outside of a type.
fn member_name(decl: &TopDecl) -> Option<&Ident> {
    match decl {
        TopDecl::Const(constant) => Some(&constant.name),
        TopDecl::Function(function) => Some(&function.name),
        TopDecl::Method(method) => method.name.as_ref(),
        _ => None,
    }
}

fn declaration_name(decl: &TopDecl) -> Option<&Ident> {
    match decl {
        TopDecl::Module(module) => match module.name.as_slice() {
            [name] => Some(name),
            _ => None,
        },
        TopDecl::Import(import) => import.local_name.as_ref().or_else(|| import.target.last()),
        TopDecl::Datatype(datatype) => Some(&datatype.name),
        TopDecl::Class(class) => Some(&class.name),
        TopDecl::Trait(decl) => Some(&decl.name),
        TopDecl::TypeDecl(decl) => Some(&decl.name),
        TopDecl::Newtype(newtype) => Some(&newtype.name),
        TopDecl::Iterator(iterator) => Some(&iterator.name),
        TopDecl::Export(_)
        | TopDecl::Const(_)
        | TopDecl::Field(_)
        | TopDecl::Function(_)
        | TopDecl::Method(_) => None,
    }
}
