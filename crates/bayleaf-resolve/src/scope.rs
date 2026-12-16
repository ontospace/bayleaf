use std::collections::HashMap;

use bayleaf_core::{Diagnostic, FileId, Span};

use crate::hir::{
    ConstHir, DatatypeHir, FunctionHir, MethodHir, OpaqueTypeHir, ResolvedProgram, SubsetTypeHir,
};
use crate::types::{DefId, LocalId, Ty};
use crate::unify::TypeUnifier;

#[derive(Debug, Clone)]
pub enum TypeDef {
    Datatype(DefId),
    Subset(DefId),
    Opaque(DefId),
    Synonym { param_ids: Vec<u32>, rhs: Ty },
    Newtype { id: DefId, name: String, base: Ty },
    Class { id: DefId, name: String },
    Trait { id: DefId, name: String },
}

#[derive(Debug, Clone)]
pub enum ValueDef {
    Const(DefId),
    Function(DefId),
    Method(DefId),
    DatatypeCtor {
        datatype: DefId,
        ctor_idx: usize,
        ambiguous: bool,
    },
    Overloaded(Vec<Self>),
    Module(usize),
}

impl ModuleScope {
    pub fn insert_value(&mut self, name: String, def: ValueDef) {
        match self.values.remove(&name) {
            None => {
                self.values.insert(name, def);
            }
            Some(ValueDef::Overloaded(mut list)) => {
                list.push(def);
                self.values.insert(name, ValueDef::Overloaded(list));
            }
            Some(existing) => {
                self.values
                    .insert(name, ValueDef::Overloaded(vec![existing, def]));
            }
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct ModuleScope {
    pub path: Vec<String>,
    pub types: HashMap<String, TypeDef>,
    pub values: HashMap<String, ValueDef>,
    pub submodules: HashMap<String, usize>,
    pub opened_imports: Vec<usize>,
    pub alias_imports: HashMap<String, usize>,
}

#[derive(Debug, Clone)]
pub struct LocalBinding {
    pub id: LocalId,
    pub ty: Ty,
    pub is_ghost: bool,
}

/// Shared resolution state across all compilation units.
pub struct ResolverCtx {
    pub modules: Vec<ModuleScope>,
    pub unifier: TypeUnifier,
    pub program: ResolvedProgram,
    pub diagnostics: Vec<Diagnostic>,
    next_def_id: u32,
    next_local_id: u32,
    next_type_param_id: u32,
}

impl Default for ResolverCtx {
    fn default() -> Self {
        Self::new()
    }
}

impl ResolverCtx {
    #[must_use]
    pub fn new() -> Self {
        let root_mod = ModuleScope {
            path: Vec::new(),
            ..ModuleScope::default()
        };
        Self {
            modules: vec![root_mod],
            unifier: TypeUnifier::new(),
            program: ResolvedProgram::default(),
            diagnostics: Vec::new(),
            next_def_id: 0,
            next_local_id: 0,
            next_type_param_id: 0,
        }
    }

    pub fn alloc_def(&mut self) -> DefId {
        let id = DefId(self.next_def_id);
        self.next_def_id = self.next_def_id.saturating_add(1);
        id
    }

    pub fn alloc_local(&mut self) -> LocalId {
        let id = LocalId(self.next_local_id);
        self.next_local_id = self.next_local_id.saturating_add(1);
        id
    }

    pub fn alloc_type_param(&mut self) -> u32 {
        let id = self.next_type_param_id;
        self.next_type_param_id = self.next_type_param_id.saturating_add(1);
        id
    }

    pub fn error(&mut self, span: Span, msg: impl Into<String>) {
        self.diagnostics.push(Diagnostic::error(span, msg));
    }

    pub fn get_or_create_module(&mut self, parent_idx: usize, path: &[String]) -> usize {
        let mut cur = parent_idx;
        for seg in path {
            if let Some(&existing) = self.modules[cur].submodules.get(seg) {
                cur = existing;
                continue;
            }
            let mut next_path = self.modules[cur].path.clone();
            next_path.push(seg.clone());
            let new_idx = self.modules.len();
            self.modules.push(ModuleScope {
                path: next_path,
                ..ModuleScope::default()
            });
            self.modules[cur].submodules.insert(seg.clone(), new_idx);
            self.modules[cur]
                .values
                .insert(seg.clone(), ValueDef::Module(new_idx));
            cur = new_idx;
        }
        cur
    }

    #[must_use]
    pub fn lookup_module_path(&self, start_mod: usize, path: &[String]) -> Option<usize> {
        if path.is_empty() {
            return Some(start_mod);
        }
        let first = path.first()?;
        if let Some(&alias) = self.modules[start_mod].alias_imports.get(first) {
            return self.walk_submodules(alias, path.get(1..).unwrap_or(&[]));
        }
        if let Some(found) = self.walk_submodules(start_mod, path) {
            return Some(found);
        }
        if let Some(found) = self.walk_submodules(0, path) {
            return Some(found);
        }
        for &opened in &self.modules[start_mod].opened_imports {
            if let Some(found) = self.walk_submodules(opened, path) {
                return Some(found);
            }
        }
        None
    }

    fn walk_submodules(&self, mut cur: usize, rest: &[String]) -> Option<usize> {
        for seg in rest {
            if let Some(&sub) = self.modules[cur].submodules.get(seg) {
                cur = sub;
            } else if let Some(&alias) = self.modules[cur].alias_imports.get(seg) {
                cur = alias;
            } else {
                return None;
            }
        }
        Some(cur)
    }

    #[must_use]
    pub fn lookup_type_def(&self, mod_idx: usize, path: &[String]) -> Option<TypeDef> {
        let last = path.last()?;
        let target_mod = if path.len() == 1 {
            mod_idx
        } else {
            self.lookup_module_path(mod_idx, path.get(..path.len() - 1).unwrap_or(&[]))?
        };
        if let Some(td) = self.modules[target_mod].types.get(last) {
            return Some(td.clone());
        }
        for &opened in &self.modules[target_mod].opened_imports {
            if let Some(td) = self.modules[opened].types.get(last) {
                return Some(td.clone());
            }
        }
        if path.len() == 1 && mod_idx != 0 {
            if let Some(td) = self.modules[0].types.get(last) {
                return Some(td.clone());
            }
            for &opened in &self.modules[0].opened_imports {
                if let Some(td) = self.modules[opened].types.get(last) {
                    return Some(td.clone());
                }
            }
        }
        None
    }

    #[must_use]
    pub fn lookup_value_in_mod(&self, mod_idx: usize, name: &str) -> Option<ValueDef> {
        if let Some(vd) = self.modules[mod_idx].values.get(name) {
            return Some(vd.clone());
        }
        for &opened in &self.modules[mod_idx].opened_imports {
            if let Some(vd) = self.modules[opened].values.get(name) {
                return Some(vd.clone());
            }
        }
        if mod_idx != 0 {
            if let Some(vd) = self.modules[0].values.get(name) {
                return Some(vd.clone());
            }
            for &opened in &self.modules[0].opened_imports {
                if let Some(vd) = self.modules[opened].values.get(name) {
                    return Some(vd.clone());
                }
            }
        }
        None
    }

    #[must_use]
    pub fn datatype(&self, id: DefId) -> Option<&DatatypeHir> {
        self.program.datatypes.iter().find(|d| d.id == id)
    }

    #[must_use]
    pub fn subset(&self, id: DefId) -> Option<&SubsetTypeHir> {
        self.program.subsets.iter().find(|s| s.id == id)
    }

    #[must_use]
    pub fn opaque(&self, id: DefId) -> Option<&OpaqueTypeHir> {
        self.program.opaques.iter().find(|o| o.id == id)
    }

    #[must_use]
    pub fn const_decl(&self, id: DefId) -> Option<&ConstHir> {
        self.program.consts.iter().find(|c| c.id == id)
    }

    #[must_use]
    pub fn function(&self, id: DefId) -> Option<&FunctionHir> {
        self.program.functions.iter().find(|f| f.id == id)
    }

    #[must_use]
    pub fn method(&self, id: DefId) -> Option<&MethodHir> {
        self.program.methods.iter().find(|m| m.id == id)
    }

    pub fn function_mut(&mut self, id: DefId) -> Option<&mut FunctionHir> {
        self.program.functions.iter_mut().find(|f| f.id == id)
    }

    pub fn method_mut(&mut self, id: DefId) -> Option<&mut MethodHir> {
        self.program.methods.iter_mut().find(|m| m.id == id)
    }
}

/// Lexical scope stack for expressions, patterns, and statements inside a module.
#[derive(Debug, Clone)]
pub struct LocalScope {
    pub mod_idx: usize,
    pub file_id: FileId,
    pub is_included: bool,
    pub type_params: HashMap<String, u32>,
    pub frames: Vec<HashMap<String, LocalBinding>>,
    pub return_vars: Vec<LocalBinding>,
    pub enclosing_datatype: Option<DefId>,
    pub this_binding: Option<(Ty, Span)>,
}

impl LocalScope {
    #[must_use]
    pub fn new(mod_idx: usize, file_id: FileId, is_included: bool) -> Self {
        Self {
            mod_idx,
            file_id,
            is_included,
            type_params: HashMap::new(),
            frames: vec![HashMap::new()],
            return_vars: Vec::new(),
            enclosing_datatype: None,
            this_binding: None,
        }
    }

    pub fn push_frame(&mut self) {
        self.frames.push(HashMap::new());
    }

    pub fn pop_frame(&mut self) {
        if self.frames.len() > 1 {
            self.frames.pop();
        }
    }

    pub fn insert(&mut self, name: String, binding: LocalBinding) {
        if let Some(top) = self.frames.last_mut() {
            top.insert(name, binding);
        }
    }

    #[must_use]
    pub fn lookup(&self, name: &str) -> Option<&LocalBinding> {
        for frame in self.frames.iter().rev() {
            if let Some(b) = frame.get(name) {
                return Some(b);
            }
        }
        None
    }
}
