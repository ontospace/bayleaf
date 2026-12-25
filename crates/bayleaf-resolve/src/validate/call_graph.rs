//! The call graph of each module, as Dafny's `CallGraphBuilder` makes it.
//!
//! The nodes are the functions, methods, constants, datatypes, subset types, newtypes and
//! iterators, the `by method` bodies, and the prefix predicates and prefix lemmas. A call of a
//! member of another module gives no edge, except the call of a function of a trait.

use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_syntax::{FunctionKind, MethodKind};

use super::meta::is_inc;
use super::visitor::{HirVisitor, walk_expr, walk_method, walk_stmt};
use crate::model::hir::{
    ClassHir, ConstHir, FunctionHir, MethodHir, ResolvedProgram, TypedDecreases, TypedExpr,
    TypedExprKind, TypedStmt, TypedStmtKind, TypedWitness, VarDeclHir,
};
use crate::model::scc::tarjan_scc;
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::PendingUnits;

/// A declaration can have more than one node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Part {
    Declaration,
    ByMethod,
    Prefix,
}

type Node = (DefId, Part);

const fn declaration(id: DefId) -> Node {
    (id, Part::Declaration)
}

#[derive(Default)]
struct ModuleGraph {
    vertices: HashMap<Node, usize>,
    nodes: Vec<Node>,
    edges: Vec<Vec<usize>>,
    /// The nodes that call themselves. In the postcondition of a function, a call with the
    /// parameters is the result, and not a call.
    recursive: HashSet<Node>,
}

impl ModuleGraph {
    fn vertex(&mut self, node: Node) -> usize {
        *self.vertices.entry(node).or_insert_with(|| {
            self.nodes.push(node);
            self.edges.push(Vec::new());
            self.nodes.len() - 1
        })
    }

    fn add_edge(&mut self, from: Node, to: Node) {
        let (from, to) = (self.vertex(from), self.vertex(to));
        if !self.edges[from].contains(&to) {
            self.edges[from].push(to);
        }
    }

    fn components(&self) -> Vec<Vec<usize>> {
        tarjan_scc(self.nodes.len(), &self.edges)
    }
}

/// The call graphs of all modules.
pub(super) struct CallGraph {
    graphs: Vec<ModuleGraph>,
    /// The members of each component with more than one node, the components of all modules.
    cycles: Vec<Vec<Node>>,
    cycle_of: HashMap<Node, usize>,
}

impl CallGraph {
    pub(super) fn new(program: &ResolvedProgram, typed_locals: &HashSet<LocalId>) -> Self {
        let mut builder = Builder::new(program, typed_locals);
        builder.visit_program();
        builder.visit_prefix_lemmas();
        let mut graph = Self {
            graphs: builder.graphs,
            cycles: Vec::new(),
            cycle_of: HashMap::new(),
        };
        graph.find_cycles(program);
        // TEMPDUMP
        if std::env::var_os("SCCDUMP").is_some() {
            let names = names_of(program);
            let mut paths: HashMap<DefId, &Vec<String>> = HashMap::new();
            paths.extend(program.datatypes.iter().map(|d| (d.id, &d.module_path)));
            paths.extend(program.classes.iter().map(|d| (d.id, &d.module_path)));
            paths.extend(program.newtypes.iter().map(|d| (d.id, &d.module_path)));
            paths.extend(program.subsets.iter().map(|d| (d.id, &d.module_path)));
            paths.extend(program.consts.iter().map(|d| (d.id, &d.module_path)));
            paths.extend(program.functions.iter().map(|d| (d.id, &d.module_path)));
            paths.extend(program.methods.iter().map(|d| (d.id, &d.module_path)));
            for cycle in &graph.cycles {
                let module = cycle.iter().filter_map(|n| paths.get(&n.0)).next();
                let list: Vec<String> = (cycle.iter())
                    .map(|(id, part)| {
                        let suffix = match part {
                            Part::Prefix => "#",
                            Part::ByMethod => " (by method)",
                            Part::Declaration => "",
                        };
                        format!("{}{suffix}", names.get(id).map_or("?", String::as_str))
                    })
                    .collect();
                eprintln!("SCCDUMP {module:?}\t{}", list.join("\t"));
            }
        }
        graph
    }

    fn find_cycles(&mut self, program: &ResolvedProgram) {
        let modules = modules_of(program);
        for (module, graph) in self.graphs.iter().enumerate() {
            for component in graph.components() {
                if component.len() < 2 {
                    continue;
                }
                let cycle: Vec<Node> = component.into_iter().map(|i| graph.nodes[i]).collect();
                for node in &cycle {
                    // Dafny looks for the component in the module of the declaration.
                    if modules.ids.get(&node.0) == Some(&module) {
                        self.cycle_of.insert(*node, self.cycles.len());
                    }
                }
                self.cycles.push(cycle);
            }
        }
    }

    /// Whether the declarations are the same or are in a cycle.
    pub(super) fn in_same_component(&self, a: DefId, b: DefId) -> bool {
        a == b
            || (self.cycle_of.get(&declaration(a)))
                .is_some_and(|cycle| self.cycle_of.get(&declaration(b)) == Some(cycle))
    }

    /// The name of a declaration in its module.
    #[allow(clippy::unused_self)]
    pub(super) fn name(&self, program: &ResolvedProgram, id: DefId) -> String {
        names_of(program).remove(&id).unwrap_or_default()
    }

    /// The errors for calls from an extreme lemma that go back to it through other members.
    pub(super) fn extreme_lemma_errors(
        &self,
        ctx: &ResolverCtx,
        pending: &PendingUnits,
    ) -> Vec<(Span, String)> {
        let lemmas: HashSet<DefId> = (ctx.program.methods.iter())
            .filter(|m| is_extreme_lemma(m))
            .map(|m| m.id)
            .collect();
        let mut errors = Vec::new();
        for m in &ctx.program.methods {
            if !lemmas.contains(&m.id) || is_inc(pending, m.span) {
                continue;
            }
            let mut calls = ExtremeLemmaCalls {
                graph: self,
                lemma: m,
                lemmas: &lemmas,
                errors: &mut errors,
            };
            walk_method(&mut calls, m);
        }
        errors
    }

    fn calls_itself(&self, node: Node) -> bool {
        self.graphs.iter().any(|g| g.recursive.contains(&node))
    }

    /// Writes the components into the functions and methods. All components have different numbers.
    pub(super) fn store(&self, program: &mut ResolvedProgram) {
        let mut next = self.cycles.len();
        let mut number = |node: Node| {
            self.cycle_of.get(&node).copied().or_else(|| {
                self.calls_itself(node).then(|| {
                    next += 1;
                    next - 1
                })
            })
        };
        for f in &mut program.functions {
            f.scc_id = number(declaration(f.id));
            f.is_recursive = f.scc_id.is_some();
            f.by_method_scc_id = (f.by_method.is_some())
                .then(|| number((f.id, Part::ByMethod)))
                .flatten();
        }
        for m in &mut program.methods {
            m.scc_id = number(declaration(m.id));
            m.is_recursive = m.scc_id.is_some();
        }
        program.datatype_sccs = (program.datatypes.iter())
            .filter_map(|d| Some((d.id, number(declaration(d.id))?)))
            .collect();
        let functions: HashSet<DefId> = program.functions.iter().map(|f| f.id).collect();
        program.mutual_scc_count = self.cycles.len();
        program.mixed_sccs = (self.cycles.iter().enumerate())
            .filter(|(_, cycle)| {
                (cycle.iter()).any(|(id, part)| {
                    *part == Part::ByMethod || !functions.contains(id)
                })
            })
            .map(|(number, _)| number)
            .collect();
    }

    /// The errors for subset types and newtypes whose constraint depends on the type.
    pub(super) fn type_cycle_errors(
        &self,
        ctx: &ResolverCtx,
        pending: &PendingUnits,
        reported: &mut HashSet<usize>,
    ) -> Vec<(Span, String)> {
        let program = &ctx.program;
        let subsets = (program.subsets.iter()).map(|s| (s.id, s.span, "subset type"));
        let newtypes = (program.newtypes.iter()).map(|n| (n.id, n.span, "newtype"));
        let starts = (subsets.chain(newtypes)).map(|(id, span, kind)| {
            let message = format!("recursive constraint dependency involving a {kind}");
            (id, span, message)
        });
        self.cycle_errors(program, pending, starts.collect(), reported)
    }

    /// The errors for consts whose value depends on the const.
    pub(super) fn const_cycle_errors(
        &self,
        ctx: &ResolverCtx,
        pending: &PendingUnits,
        reported: &mut HashSet<usize>,
    ) -> Vec<(Span, String)> {
        let program = &ctx.program;
        let name_spans: HashMap<DefId, Span> = (pending.consts.iter())
            .map(|pc| (pc.id, pc.decl.name.span))
            .collect();
        let origin = |c: &ConstHir| name_spans.get(&c.id).copied().unwrap_or(c.span);
        let mut errors: Vec<(Span, String)> = (program.consts.iter())
            .filter(|c| !is_inc(pending, c.span) && self.calls_itself(declaration(c.id)))
            .map(|c| {
                let message = format!(
                    "recursive dependency involving constant initialization: {0} -> {0}",
                    c.name
                );
                (origin(c), message)
            })
            .collect();
        let starts = (program.consts.iter())
            .map(|c| {
                (
                    c.id,
                    origin(c),
                    "const definition contains a cycle".to_owned(),
                )
            })
            .collect();
        errors.extend(self.cycle_errors(program, pending, starts, reported));
        errors
    }

    /// One error for each cycle that contains one of `starts`, at the first of them in the text.
    fn cycle_errors(
        &self,
        program: &ResolvedProgram,
        pending: &PendingUnits,
        mut starts: Vec<(DefId, Span, String)>,
        reported: &mut HashSet<usize>,
    ) -> Vec<(Span, String)> {
        starts.retain(|(id, span, _)| {
            self.cycle_of.contains_key(&declaration(*id)) && !is_inc(pending, *span)
        });
        starts.sort_unstable_by_key(|(_, span, _)| (span.file, span.start));
        let mut errors = Vec::new();
        let mut names: Option<HashMap<DefId, String>> = None;
        for (id, span, message) in &starts {
            let Some(&cycle) = self.cycle_of.get(&declaration(*id)) else {
                continue;
            };
            if !reported.insert(cycle) {
                continue;
            }
            let names = names.get_or_insert_with(|| names_of(program));
            let members = &self.cycles[cycle];
            let position = (members.iter().rev())
                .position(|node| *node == declaration(*id))
                .unwrap_or_default();
            let path: Vec<String> = (members.iter().rev().cycle())
                .skip(position)
                .take(members.len() + 1)
                .map(|(id, part)| {
                    let name = names.get(id).map_or("", String::as_str);
                    let suffix = if *part == Part::Prefix { "#" } else { "" };
                    format!("{name}{suffix}")
                })
                .collect();
            errors.push((*span, format!("{message}: {}", path.join(" -> "))));
        }
        errors
    }
}

struct Modules {
    ids: HashMap<DefId, usize>,
    count: usize,
}

fn modules_of(program: &ResolvedProgram) -> Modules {
    let mut paths: HashMap<&[String], usize> = HashMap::new();
    let mut ids = HashMap::new();
    let decls = (program.datatypes.iter().map(|d| (d.id, &d.module_path)))
        .chain(program.classes.iter().map(|d| (d.id, &d.module_path)))
        .chain(program.newtypes.iter().map(|d| (d.id, &d.module_path)))
        .chain(program.subsets.iter().map(|d| (d.id, &d.module_path)))
        .chain(program.consts.iter().map(|d| (d.id, &d.module_path)))
        .chain(program.functions.iter().map(|d| (d.id, &d.module_path)))
        .chain(program.methods.iter().map(|d| (d.id, &d.module_path)));
    for (id, path) in decls {
        let next = paths.len();
        ids.insert(id, *paths.entry(path).or_insert(next));
    }
    Modules {
        ids,
        count: paths.len(),
    }
}

/// The names of all nodes. The name of a member contains the name of its type.
fn names_of(program: &ResolvedProgram) -> HashMap<DefId, String> {
    let mut names: HashMap<DefId, String> = (program.datatypes.iter())
        .map(|d| (d.id, d.name.clone()))
        .chain(program.classes.iter().map(|d| (d.id, d.name.clone())))
        .chain(program.traits.iter().map(|d| (d.id, d.name.clone())))
        .chain(program.newtypes.iter().map(|d| (d.id, d.name.clone())))
        .chain(program.subsets.iter().map(|d| (d.id, d.name.clone())))
        .chain(program.opaques.iter().map(|d| (d.id, d.name.clone())))
        .collect();
    let members: Vec<(DefId, String)> = (program.consts.iter())
        .map(|c| (c.id, c.enclosing_type, &c.name))
        .chain((program.functions.iter()).map(|f| (f.id, f.enclosing_datatype, &f.name)))
        .chain((program.methods.iter()).map(|m| (m.id, m.enclosing_datatype, &m.name)))
        .map(|(id, owner, name)| {
            let owner = owner.and_then(|owner| names.get(&owner));
            let name = owner.map_or_else(|| name.clone(), |owner| format!("{owner}.{name}"));
            (id, name)
        })
        .collect();
    names.extend(members);
    names
}

/// A function whose postcondition is visited: its id, its parameters, and whether it has `this`.
type OwnResult = (DefId, Vec<LocalId>);

struct Builder<'a> {
    program: &'a ResolvedProgram,
    typed_locals: &'a HashSet<LocalId>,
    modules: Modules,
    functions: HashMap<DefId, &'a FunctionHir>,
    trait_functions: HashSet<DefId>,
    extreme_lemmas: HashSet<DefId>,
    iterators: HashSet<DefId>,
    graphs: Vec<ModuleGraph>,
    module: usize,
    /// The node that makes the calls. An iterator makes them in its `MoveNext`.
    caller: Node,
    /// The node that mentions the types.
    type_user: Node,
    own_result: Option<OwnResult>,
    /// The body of a prefix lemma calls the prefix lemmas of these extreme lemmas.
    prefix_callees: HashSet<DefId>,
}

impl<'a> Builder<'a> {
    fn new(program: &'a ResolvedProgram, typed_locals: &'a HashSet<LocalId>) -> Self {
        let modules = modules_of(program);
        let graphs = (0..modules.count).map(|_| ModuleGraph::default()).collect();
        let nobody = declaration(DefId(u32::MAX));
        Self {
            program,
            typed_locals,
            modules,
            functions: program.functions.iter().map(|f| (f.id, f)).collect(),
            trait_functions: (program.traits.iter())
                .flat_map(|t| t.functions.iter().copied())
                .collect(),
            extreme_lemmas: (program.methods.iter())
                .filter(|m| is_extreme_lemma(m))
                .map(|m| m.id)
                .collect(),
            iterators: (program.classes.iter())
                .filter(|c| c.is_iterator)
                .map(|c| c.id)
                .collect(),
            graphs,
            module: 0,
            caller: nobody,
            type_user: nobody,
            own_result: None,
            prefix_callees: HashSet::new(),
        }
    }

    fn enter(&mut self, node: Node) {
        self.module = self.modules.ids.get(&node.0).copied().unwrap_or_default();
        self.caller = node;
        self.type_user = node;
        if let Some(graph) = self.graphs.get_mut(self.module) {
            graph.vertex(node);
        }
    }

    fn add_edge(&mut self, from: Node, to: Node) {
        if let Some(graph) = self.graphs.get_mut(self.module) {
            graph.add_edge(from, to);
        }
    }

    fn add_call(&mut self, callee: Node, is_own_result: bool) {
        let is_local = self.modules.ids.get(&callee.0) == Some(&self.module);
        if !is_local && !self.trait_functions.contains(&callee.0) {
            return;
        }
        let caller = self.caller;
        self.add_edge(caller, callee);
        if caller == callee
            && !is_own_result
            && let Some(graph) = self.graphs.get_mut(self.module)
        {
            graph.recursive.insert(caller);
        }
    }

    fn add_type(&mut self, ty: &Ty) {
        let named = match ty {
            Ty::Subset { id, .. } | Ty::Newtype { id, .. } | Ty::Datatype { id, .. } => Some(*id),
            Ty::Class { id, .. } if self.iterators.contains(id) => Some(*id),
            _ => None,
        };
        if let Some(id) = named
            && self.modules.ids.get(&id) == Some(&self.module)
        {
            let user = self.type_user;
            self.add_edge(user, declaration(id));
        }
        match ty {
            Ty::Seq(t)
            | Ty::Set(t)
            | Ty::ISet(t)
            | Ty::MultiSet(t)
            | Ty::Ghost(t)
            | Ty::Array { elem: t, .. } => self.add_type(t),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.add_type(k);
                self.add_type(v);
            }
            Ty::Arrow { params, ret, .. } => {
                for p in params {
                    self.add_type(p);
                }
                self.add_type(ret);
            }
            Ty::Tuple(args)
            | Ty::Subset { args, .. }
            | Ty::Datatype { args, .. }
            | Ty::Opaque { args, .. }
            | Ty::Class { args, .. }
            | Ty::Trait { args, .. } => {
                for arg in args {
                    self.add_type(arg);
                }
            }
            _ => {}
        }
    }

    fn visit_params(&mut self, params: &[VarDeclHir]) {
        for p in params {
            self.visit_var_decl(p);
        }
    }

    fn visit_exprs<'e>(&mut self, exprs: impl IntoIterator<Item = &'e TypedExpr>) {
        for e in exprs {
            self.visit_expr(e);
        }
    }

    fn visit_program(&mut self) {
        let program = self.program;
        for subset in &program.subsets {
            self.enter(declaration(subset.id));
            self.add_type(&subset.base);
            self.visit_expr(&subset.constraint);
            self.visit_witness(&subset.witness);
        }
        for newtype in &program.newtypes {
            self.enter(declaration(newtype.id));
            self.add_type(&newtype.base);
            self.visit_exprs(&newtype.constraint);
            self.visit_witness(&newtype.witness);
        }
        for datatype in &program.datatypes {
            self.enter(declaration(datatype.id));
            for field in datatype.ctors.iter().flat_map(|c| &c.params) {
                self.add_type(&field.ty);
            }
            self.visit_exprs(
                (datatype.ctors.iter())
                    .flat_map(|c| &c.params)
                    .filter_map(|field| field.default.as_deref()),
            );
        }
        for c in &program.consts {
            self.enter(declaration(c.id));
            self.add_type(&c.ty);
            self.visit_exprs(&c.init);
        }
        for f in &program.functions {
            self.visit_function(f);
        }
        for m in &program.methods {
            self.visit_method(m);
        }
        for class in program.classes.iter().filter(|c| c.is_iterator) {
            self.visit_iterator(class);
        }
        self.add_overrides();
    }

    fn visit_witness(&mut self, witness: &TypedWitness) {
        if let TypedWitness::Expr(e) | TypedWitness::Ghost(e) = witness {
            self.visit_expr(e);
        }
    }

    fn visit_function(&mut self, f: &FunctionHir) {
        let node = declaration(f.id);
        self.enter(node);
        self.visit_function_parts(f);
        if matches!(
            f.kind,
            FunctionKind::GreatestPredicate | FunctionKind::LeastPredicate
        ) {
            let prefix = (f.id, Part::Prefix);
            self.enter(prefix);
            self.add_edge(prefix, node);
            self.visit_function_parts(f);
        }
        if let Some(body) = &f.by_method {
            // The body has the contract of the function, and the function as its result.
            let by_method = (f.id, Part::ByMethod);
            self.enter(by_method);
            self.add_edge(by_method, node);
            self.visit_signature(f);
            for stmt in body {
                self.visit_stmt(stmt);
            }
        }
    }

    fn visit_signature(&mut self, f: &FunctionHir) {
        for p in &f.params {
            self.add_type(&p.ty);
        }
        self.add_type(&f.return_ty);
        self.visit_params(&f.params);
        self.visit_exprs(f.requires.iter().map(|r| &r.expr));
        self.visit_exprs(&f.reads);
        for d in &f.decreases {
            self.visit_decreases(d);
        }
    }

    fn visit_function_parts(&mut self, f: &FunctionHir) {
        self.visit_signature(f);
        self.own_result = Some((f.id, f.params.iter().map(|p| p.id).collect()));
        self.visit_exprs(f.ensures.iter().map(|e| &e.expr));
        self.own_result = None;
        self.visit_exprs(&f.body);
    }

    fn visit_method(&mut self, m: &MethodHir) {
        self.enter(declaration(m.id));
        self.visit_method_parts(m);
    }

    fn visit_method_parts(&mut self, m: &MethodHir) {
        for p in m.params.iter().chain(&m.returns) {
            self.add_type(&p.ty);
        }
        self.visit_params(&m.params);
        self.visit_exprs(m.requires.iter().map(|r| &r.expr));
        self.visit_exprs(&m.reads);
        self.visit_exprs(&m.modifies);
        for d in &m.decreases {
            self.visit_decreases(d);
        }
        self.visit_exprs(m.ensures.iter().map(|e| &e.expr));
        for stmt in m.body.iter().flatten() {
            self.visit_stmt(stmt);
        }
    }

    fn visit_iterator(&mut self, class: &ClassHir) {
        self.enter(declaration(class.id));
        let move_next = (self.program.methods.iter())
            .find(|m| class.methods.contains(&m.id) && m.name == "MoveNext");
        if let Some(move_next) = move_next {
            self.caller = declaration(move_next.id);
        }
        for field in &class.fields {
            self.add_type(&field.ty);
        }
        self.visit_exprs(class.yield_ensures.iter().map(|e| &e.expr));
        self.visit_exprs(&class.iterator_reads);
        self.visit_exprs(&class.iterator_decreases);
        for stmt in class.iterator_body.iter().flatten() {
            self.visit_stmt(stmt);
        }
    }

    /// A member of a trait calls each member that overrides it. The edge is in the module of the
    /// member that overrides.
    fn add_overrides(&mut self) {
        let program = self.program;
        let mut parents: HashMap<DefId, &[Ty]> = HashMap::new();
        parents.extend(program.classes.iter().map(|d| (d.id, d.extends.as_slice())));
        parents.extend(program.traits.iter().map(|d| (d.id, d.extends.as_slice())));
        parents.extend((program.datatypes.iter()).map(|d| (d.id, d.extends.as_slice())));
        parents.extend((program.newtypes.iter()).map(|d| (d.id, d.extends.as_slice())));
        let mut declared: HashMap<(DefId, &str), DefId> = HashMap::new();
        for f in program.functions.iter().filter(|f| !f.is_static) {
            if let Some(owner) = f.enclosing_datatype {
                declared.insert((owner, &f.name), f.id);
            }
        }
        for m in program.methods.iter().filter(|m| !m.is_static) {
            if let Some(owner) = m.enclosing_datatype {
                declared.insert((owner, &m.name), m.id);
            }
        }
        let mut members: Vec<(&(DefId, &str), &DefId)> = declared.iter().collect();
        members.sort_unstable_by_key(|(_, id)| **id);
        for ((owner, name), member) in members {
            self.module = self.modules.ids.get(member).copied().unwrap_or_default();
            let mut seen = HashSet::new();
            let mut stack: Vec<DefId> = trait_ids(parents.get(owner));
            while let Some(parent) = stack.pop() {
                if !seen.insert(parent) {
                    continue;
                }
                if let Some(&overridden) = declared.get(&(parent, *name)) {
                    self.add_edge(declaration(overridden), declaration(*member));
                } else {
                    stack.extend(trait_ids(parents.get(&parent)));
                }
            }
        }
    }

    /// The body of a prefix lemma calls prefix lemmas in place of the extreme lemmas of its
    /// component.
    fn visit_prefix_lemmas(&mut self) {
        let program = self.program;
        if self.extreme_lemmas.is_empty() {
            return;
        }
        let components: Vec<Vec<HashSet<DefId>>> = (self.graphs.iter())
            .map(|graph| {
                (graph.components().into_iter())
                    .map(|c| {
                        (c.into_iter().map(|i| graph.nodes[i]))
                            .filter(|(id, _)| self.extreme_lemmas.contains(id))
                            .map(|(id, _)| id)
                            .collect()
                    })
                    .collect()
            })
            .collect();
        for m in program.methods.iter().filter(|m| is_extreme_lemma(m)) {
            let prefix = (m.id, Part::Prefix);
            self.enter(prefix);
            self.prefix_callees = (components.get(self.module).into_iter().flatten())
                .find(|component| component.contains(&m.id))
                .cloned()
                .unwrap_or_default();
            self.add_edge(prefix, declaration(m.id));
            self.visit_method_parts(m);
        }
        self.prefix_callees.clear();
    }

    /// Whether the call has the parameters of the function whose postcondition is visited.
    fn is_own_result(&self, func: DefId, receiver: Option<&TypedExpr>, args: &[TypedExpr]) -> bool {
        let Some((id, params)) = &self.own_result else {
            return false;
        };
        func == *id
            && receiver.is_none_or(|r| matches!(r.kind, TypedExprKind::This))
            && args.len() == params.len()
            && (args.iter().zip(params))
                .all(|(arg, param)| matches!(&arg.kind, TypedExprKind::Local(id, _) if id == param))
    }

    /// Dafny visits a default value at its parameter, and not at each call.
    fn visit_args(&mut self, call: Span, args: &[TypedExpr]) {
        self.visit_exprs(args.iter().filter(|arg| !arg.is_default_argument(call)));
    }

    fn visit_binders(&mut self, binders: &[VarDeclHir]) {
        for v in binders {
            self.add_type(&v.ty);
        }
    }

    /// Only a type in the text counts for a local.
    fn visit_locals(&mut self, vars: &[VarDeclHir]) {
        for v in vars {
            if self.typed_locals.contains(&v.id) {
                self.add_type(&v.ty);
            }
        }
    }
}

struct ExtremeLemmaCalls<'a> {
    graph: &'a CallGraph,
    lemma: &'a MethodHir,
    lemmas: &'a HashSet<DefId>,
    errors: &'a mut Vec<(Span, String)>,
}

impl HirVisitor for ExtremeLemmaCalls<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::FunctionCall { func, .. } = &expr.kind
            && self.graph.in_same_component(self.lemma.id, *func)
        {
            // Dafny has this text for a least lemma too.
            let message = "a recursive call from a greatest lemma can go only to other greatest lemmas and prefix lemmas";
            self.errors.push((expr.span, message.to_owned()));
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::MethodCall { method, .. } = &stmt.kind
            && !self.lemmas.contains(method)
            && self.graph.in_same_component(self.lemma.id, *method)
        {
            let kind = if self.lemma.kind == MethodKind::LeastLemma {
                "least"
            } else {
                "greatest"
            };
            let message = format!(
                "a recursive call from a {kind} lemma can go only to other {kind} lemmas and prefix lemmas"
            );
            self.errors.push((stmt.span, message));
        }
        walk_stmt(self, stmt);
    }
}

const fn is_extreme_lemma(m: &MethodHir) -> bool {
    matches!(m.kind, MethodKind::GreatestLemma | MethodKind::LeastLemma)
}

fn trait_ids(extends: Option<&&[Ty]>) -> Vec<DefId> {
    (extends.into_iter().flat_map(|tys| tys.iter()))
        .filter_map(|ty| match ty.unwrap_subset_base() {
            Ty::Trait { id, .. } => Some(*id),
            _ => None,
        })
        .collect()
}

impl HirVisitor for Builder<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::FunctionCall {
                func,
                receiver,
                prefix_k,
                args,
                ..
            } => {
                let part = if prefix_k.is_some() {
                    Part::Prefix
                } else {
                    Part::Declaration
                };
                let is_own_result = part == Part::Declaration
                    && self.is_own_result(*func, receiver.as_deref(), args);
                self.add_call((*func, part), is_own_result);
                if self.program.by_method_calls.contains(&expr.span)
                    && (self.functions.get(func)).is_some_and(|f| f.by_method.is_some())
                {
                    self.add_call((*func, Part::ByMethod), false);
                }
                self.visit_exprs(receiver.as_deref());
                self.visit_exprs(prefix_k.as_deref());
                self.visit_args(expr.span, args);
                return;
            }
            TypedExprKind::DatatypeCtor { datatype, args, .. } => {
                if self.modules.ids.get(datatype) == Some(&self.module) {
                    let user = self.type_user;
                    self.add_edge(user, declaration(*datatype));
                }
                self.visit_args(expr.span, args);
                return;
            }
            TypedExprKind::NewObject { ctor_id, args, .. } => {
                if let Some(ctor) = ctor_id {
                    self.add_call(declaration(*ctor), false);
                }
                self.visit_args(expr.span, args);
                return;
            }
            TypedExprKind::ConstRef(id, ..) => self.add_call(declaration(*id), false),
            TypedExprKind::Cast { to: ty, .. }
            | TypedExprKind::IsType { target: ty, .. }
            | TypedExprKind::NewArray { elem_ty: ty, .. } => self.add_type(ty),
            TypedExprKind::Quantifier { binders, .. }
            | TypedExprKind::SetComprehension { binders, .. }
            | TypedExprKind::Lambda {
                params: binders, ..
            } => self.visit_binders(binders),
            TypedExprKind::Let { vars, .. } => self.visit_locals(vars),
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::MethodCall {
                method,
                receiver,
                prefix_k,
                args,
                outs,
                by_block,
                ..
            } => {
                let part = if prefix_k.is_some() || self.prefix_callees.contains(method) {
                    Part::Prefix
                } else {
                    Part::Declaration
                };
                self.add_call((*method, part), false);
                self.visit_exprs(receiver);
                self.visit_exprs(prefix_k.as_deref());
                self.visit_args(stmt.span, args);
                for out in outs {
                    self.visit_assign_lhs(out);
                }
                for stmt in by_block.iter().flatten() {
                    self.visit_stmt(stmt);
                }
                return;
            }
            TypedStmtKind::VarDecl { vars, .. } => self.visit_locals(vars),
            TypedStmtKind::Forall { binders, .. } => self.visit_binders(binders),
            TypedStmtKind::For { var, .. } => self.add_type(&var.ty),
            _ => {}
        }
        walk_stmt(self, stmt);
    }

    fn visit_decreases(&mut self, decreases: &TypedDecreases) {
        if let TypedDecreases::Expr(e) = decreases {
            self.visit_expr(e);
        }
    }
}
