use bayleaf_core::{FunctionSyntax, GeneralTraits, QuantifierSyntax};

use crate::model::ast::{
    Attribute, ClassDecl, ConstDecl, DatatypeCtor, DatatypeDecl, DecreasesItem, ExportDecl,
    ExportItem, Expr, FieldDecl, FrameExpr, FunctionDecl, FunctionKind, ImportDecl, IteratorDecl,
    MethodDecl, MethodKind, ModuleDecl, NewtypeDecl, Param, SpecClause, TopDecl, TraitDecl,
    TypeDecl, TypeSynonymRhs, Witness,
};
use crate::model::token::TokenKind;
use crate::parser::{Parser, is_ident_like};

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclFixity {
    Normal,
    Twostate,
    Least,
    Greatest,
}

#[derive(Clone, Copy)]
enum ModifierAction {
    Continue,
    Copredicate,
    Colemma,
}

#[derive(Clone, Copy)]
struct DeclModifiers {
    is_static: bool,
    is_ghost: bool,
    is_opaque: bool,
    fixity: DeclFixity,
}

impl Parser<'_> {
    pub(crate) fn parse_top_decl(&mut self, in_class_like: bool) -> Option<TopDecl> {
        let attrs = self.parse_attributes();
        let has_options = attrs.iter().any(|a| a.name == "options");
        let saved_opts = has_options.then(|| self.opts.clone());
        if has_options {
            self.apply_options_attrs(&attrs);
        }
        let decl = self.parse_top_decl_inner(attrs, in_class_like);
        if let Some(prev) = saved_opts {
            self.opts = prev;
        }
        decl
    }

    fn parse_top_decl_inner(
        &mut self,
        attrs: Vec<Attribute>,
        in_class_like: bool,
    ) -> Option<TopDecl> {
        let mut is_abstract = false;
        let mut is_replaceable = false;
        let mut is_static = false;
        let mut is_ghost = false;
        let mut is_opaque = false;
        let mut fixity = DeclFixity::Normal;

        while let Some(override_decl) = self.consume_decl_modifier(
            &mut is_abstract,
            &mut is_replaceable,
            &mut is_static,
            &mut is_ghost,
            &mut is_opaque,
            &mut fixity,
        ) {
            match override_decl {
                ModifierAction::Continue => {}
                ModifierAction::Copredicate => {
                    return Some(TopDecl::Function(self.parse_function(
                        attrs,
                        DeclModifiers {
                            is_static,
                            is_ghost,
                            is_opaque,
                            fixity: DeclFixity::Greatest,
                        },
                    )));
                }
                ModifierAction::Colemma => {
                    return Some(TopDecl::Method(self.parse_method(
                        attrs,
                        DeclModifiers {
                            is_static,
                            is_ghost,
                            is_opaque,
                            fixity: DeclFixity::Greatest,
                        },
                    )));
                }
            }
        }

        let mods = DeclModifiers {
            is_static,
            is_ghost,
            is_opaque,
            fixity,
        };
        match self.peek_kind(0) {
            TokenKind::KwModule => Some(TopDecl::Module(self.parse_module(
                attrs,
                is_abstract,
                is_replaceable,
            ))),
            TokenKind::KwImport => Some(TopDecl::Import(self.parse_import(attrs))),
            TokenKind::KwExport => Some(TopDecl::Export(self.parse_export(attrs))),
            TokenKind::KwDatatype => Some(TopDecl::Datatype(self.parse_datatype(attrs, false))),
            TokenKind::KwCodatatype => Some(TopDecl::Datatype(self.parse_datatype(attrs, true))),
            TokenKind::KwClass => Some(TopDecl::Class(self.parse_class(attrs))),
            TokenKind::KwTrait => Some(TopDecl::Trait(self.parse_trait(attrs))),
            TokenKind::KwType => Some(TopDecl::TypeDecl(self.parse_type_decl(attrs, is_opaque))),
            TokenKind::KwNewtype => Some(TopDecl::Newtype(self.parse_newtype(attrs))),
            TokenKind::KwConst => Some(TopDecl::Const(
                self.parse_const(attrs, is_static, is_ghost, is_opaque),
            )),
            TokenKind::KwVar if in_class_like => {
                Some(TopDecl::Field(self.parse_field(attrs, is_ghost)))
            }
            TokenKind::KwFunction | TokenKind::KwPredicate => {
                Some(TopDecl::Function(self.parse_function(attrs, mods)))
            }
            TokenKind::KwMethod | TokenKind::KwLemma | TokenKind::KwConstructor => {
                Some(TopDecl::Method(self.parse_method(attrs, mods)))
            }
            TokenKind::KwIterator => Some(TopDecl::Iterator(self.parse_iterator(attrs))),
            _ => {
                if !attrs.is_empty()
                    || is_abstract
                    || is_static
                    || is_ghost
                    || is_opaque
                    || fixity != DeclFixity::Normal
                {
                    let sp = self.current().span;
                    self.error(sp, "declaration expected after modifiers/attributes");
                    self.synchronize_decl();
                }
                None
            }
        }
    }

    fn consume_decl_modifier(
        &mut self,
        is_abstract: &mut bool,
        is_replaceable: &mut bool,
        is_static: &mut bool,
        is_ghost: &mut bool,
        is_opaque: &mut bool,
        fixity: &mut DeclFixity,
    ) -> Option<ModifierAction> {
        match self.peek_kind(0) {
            TokenKind::KwAbstract => *is_abstract = true,
            TokenKind::KwStatic => *is_static = true,
            TokenKind::KwGhost => *is_ghost = true,
            TokenKind::KwOpaque => *is_opaque = true,
            TokenKind::KwTwostate => *fixity = DeclFixity::Twostate,
            TokenKind::KwLeast | TokenKind::KwInductive => *fixity = DeclFixity::Least,
            TokenKind::KwGreatest => *fixity = DeclFixity::Greatest,
            TokenKind::Ident(s) if s == "replaceable" => {
                *is_abstract = true;
                *is_replaceable = true;
            }
            TokenKind::KwCopredicate => {
                return Some(ModifierAction::Copredicate);
            }
            TokenKind::KwColemma => {
                return Some(ModifierAction::Colemma);
            }
            _ => return None,
        }
        self.advance();
        Some(ModifierAction::Continue)
    }

    fn apply_options_attrs(&mut self, attrs: &[Attribute]) {
        for attr in attrs {
            if attr.name != "options" {
                continue;
            }
            for arg in &attr.args {
                if let Expr::StringLit(s, _, _) = arg {
                    for tok in s.split_whitespace() {
                        if let Some((k, v)) = tok.split_once([':', '=']) {
                            match k.trim_start_matches(['-', '/']) {
                                "function-syntax" | "functionSyntax" => {
                                    if v == "3" {
                                        self.opts.function_syntax = FunctionSyntax::V3;
                                    } else if v == "4" {
                                        self.opts.function_syntax = FunctionSyntax::V4;
                                    }
                                }
                                "quantifier-syntax" | "quantifierSyntax" => {
                                    if v == "3" {
                                        self.opts.quantifier_syntax = QuantifierSyntax::Version3;
                                    } else if v == "4" {
                                        self.opts.quantifier_syntax = QuantifierSyntax::Version4;
                                    }
                                }
                                "general-traits" | "generalTraits" => {
                                    if v == "datatype" {
                                        self.opts.general_traits = GeneralTraits::Datatype;
                                    } else if v == "full" {
                                        self.opts.general_traits = GeneralTraits::Full;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }

    fn parse_module(
        &mut self,
        mut attrs: Vec<Attribute>,
        is_abstract: bool,
        is_replaceable: bool,
    ) -> ModuleDecl {
        let start = self.advance().span; // module
        attrs.extend(self.parse_attributes());
        let saved_opts = self.opts.clone();
        self.apply_options_attrs(&attrs);
        let name = self.parse_qualified_ident("module name expected");
        for seg in &name {
            self.check_declared_ident(seg, false);
        }
        let mut is_replaces = false;
        let refines = if self.eat(&TokenKind::KwRefines) {
            if self.eat(&TokenKind::KwReplaces) {
                is_replaces = true;
            }
            Some(self.parse_qualified_ident("refined module name expected"))
        } else if self.eat(&TokenKind::KwReplaces) {
            is_replaces = true;
            Some(self.parse_qualified_ident("refined module name expected"))
        } else {
            None
        };
        self.expect(&TokenKind::LBrace, "'{' expected in module declaration");
        let mut decls = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() {
            let prev = self.pos;
            if let Some(d) = self.parse_top_decl(false) {
                decls.push(d);
            } else if self.pos == prev {
                let sp = self.current().span;
                self.error(sp, "unexpected token inside module");
                self.advance();
                self.synchronize_decl();
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}' expected at end of module");
        self.opts = saved_opts;
        ModuleDecl {
            attrs,
            is_abstract,
            is_replaceable,
            is_replaces,
            name,
            refines,
            decls,
            span: start.merge(end),
        }
    }

    fn parse_import(&mut self, attrs: Vec<Attribute>) -> ImportDecl {
        let start = self.advance().span; // import
        let opened = self.eat(&TokenKind::KwOpened);
        let first = self.parse_qualified_ident("module path expected in import");
        let (local_name, target, is_abstract) = if first.len() == 1 {
            if self.eat(&TokenKind::Eq) {
                (
                    first.into_iter().next(),
                    self.parse_qualified_ident("module target expected in import"),
                    false,
                )
            } else if self.eat(&TokenKind::Colon) {
                (
                    first.into_iter().next(),
                    self.parse_qualified_ident("module target expected in import"),
                    true,
                )
            } else {
                (None, first, false)
            }
        } else {
            (None, first, false)
        };
        let mut export_sets = Vec::new();
        if self.eat(&TokenKind::KwAs) || self.eat(&TokenKind::Backtick) {
            if self.eat(&TokenKind::LBrace) {
                while !self.at(&TokenKind::RBrace) && !self.at_eof() {
                    export_sets.push(self.parse_ident_or_int("export set name expected"));
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RBrace, "'}' expected after export set list");
            } else {
                export_sets.push(self.parse_ident_or_int("export set name expected"));
                while self.eat(&TokenKind::Comma) {
                    export_sets.push(self.parse_ident_or_int("export set name expected"));
                }
            }
        }
        let _ = self.eat(&TokenKind::Semi);
        let end = self.prev_span();
        ImportDecl {
            attrs,
            opened,
            is_abstract,
            local_name,
            target,
            export_sets,
            span: start.merge(end),
        }
    }

    fn parse_export(&mut self, attrs: Vec<Attribute>) -> ExportDecl {
        let start = self.advance().span; // export
        let name = if (is_ident_like(self.peek_kind(0))
            || matches!(self.peek_kind(0), TokenKind::IntLit(_)))
            && !matches!(
                self.peek_kind(0),
                TokenKind::KwExtends | TokenKind::KwProvides | TokenKind::KwReveals
            ) {
            Some(self.parse_ident_or_int("export set name expected"))
        } else {
            None
        };
        let is_refining = self.eat(&TokenKind::Ellipsis);
        let mut extends = Vec::new();
        let mut provides = Vec::new();
        let mut reveals = Vec::new();
        loop {
            if self.eat(&TokenKind::KwExtends) {
                extends.push(self.parse_ident_or_int("export set name expected"));
                while self.eat(&TokenKind::Comma) {
                    extends.push(self.parse_ident_or_int("export set name expected"));
                }
            } else if self.eat(&TokenKind::KwProvides) {
                provides.extend(self.parse_export_items());
            } else if self.eat(&TokenKind::KwReveals) {
                reveals.extend(self.parse_export_items());
            } else {
                break;
            }
        }
        let _ = self.eat(&TokenKind::Semi);
        let end = self.prev_span();
        ExportDecl {
            attrs,
            name,
            is_refining,
            extends,
            provides,
            reveals,
            span: start.merge(end),
        }
    }

    fn parse_export_items(&mut self) -> Vec<ExportItem> {
        let mut items = Vec::new();
        loop {
            let start = self.current().span;
            if self.eat(&TokenKind::Star) {
                items.push(ExportItem {
                    path: Vec::new(),
                    all_members: true,
                    span: start,
                });
            } else {
                let mut path = vec![self.parse_ident_or_int("export item name expected")];
                while self.at(&TokenKind::Dot)
                    && (is_ident_like(self.peek_kind(1))
                        || matches!(self.peek_kind(1), TokenKind::IntLit(_)))
                {
                    self.advance();
                    path.push(self.parse_ident_or_int("export item name expected"));
                }
                let all_members = if self.eat(&TokenKind::Dot) {
                    self.expect(&TokenKind::Star, "'*' expected after '.' in export item");
                    true
                } else {
                    false
                };
                let end = self.prev_span();
                items.push(ExportItem {
                    path,
                    all_members,
                    span: start.merge(end),
                });
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        items
    }

    fn parse_datatype(&mut self, mut attrs: Vec<Attribute>, is_codatatype: bool) -> DatatypeDecl {
        let start = self.advance().span;
        attrs.extend(self.parse_attributes());
        let name = self.parse_ident("datatype name expected");
        self.check_declared_ident(&name, false);
        let type_params = self.parse_type_params();
        let mut is_refining = self.eat(&TokenKind::Ellipsis);
        let extends = self.parse_extends();
        is_refining |= self.eat(&TokenKind::Ellipsis);
        let mut ctors = Vec::new();
        if self.eat(&TokenKind::Eq) {
            let _ = self.eat(&TokenKind::Pipe);
            loop {
                let mut ctor_attrs = self.parse_attributes();
                let mut is_ghost = self.eat(&TokenKind::KwGhost);
                ctor_attrs.extend(self.parse_attributes());
                if !is_ghost {
                    is_ghost = self.eat(&TokenKind::KwGhost);
                    ctor_attrs.extend(self.parse_attributes());
                }
                let ctor_start = self.current().span;
                let ctor_name = if let TokenKind::IntLit(s) = self.peek_kind(0).clone() {
                    let sp = self.advance().span;
                    crate::model::ast::Ident { name: s, span: sp }
                } else {
                    let id = self.parse_ident("datatype constructor name expected");
                    self.check_declared_ident(&id, false);
                    id
                };
                let params = if self.at(&TokenKind::LParen) {
                    self.parse_params(true)
                } else {
                    Vec::new()
                };
                let ctor_end = self.prev_span();
                ctors.push(DatatypeCtor {
                    attrs: ctor_attrs,
                    is_ghost,
                    name: ctor_name,
                    params,
                    span: ctor_start.merge(ctor_end),
                });
                if !self.eat(&TokenKind::Pipe) {
                    break;
                }
            }
        }
        let members = if self.at(&TokenKind::LBrace) {
            self.parse_class_body()
        } else {
            let _ = self.eat(&TokenKind::Semi);
            Vec::new()
        };
        let end = self.prev_span();
        DatatypeDecl {
            attrs,
            is_codatatype,
            is_refining,
            name,
            type_params,
            extends,
            ctors,
            members,
            span: start.merge(end),
        }
    }

    fn parse_class(&mut self, mut attrs: Vec<Attribute>) -> ClassDecl {
        let start = self.advance().span;
        attrs.extend(self.parse_attributes());
        let name = self.parse_ident("class name expected");
        self.check_declared_ident(&name, false);
        let type_params = self.parse_type_params();
        let mut is_refining = self.eat(&TokenKind::Ellipsis);
        let extends = self.parse_extends();
        is_refining |= self.eat(&TokenKind::Ellipsis);
        let members = self.parse_class_body();
        let end = self.prev_span();
        ClassDecl {
            attrs,
            is_refining,
            name,
            type_params,
            extends,
            members,
            span: start.merge(end),
        }
    }

    fn parse_trait(&mut self, mut attrs: Vec<Attribute>) -> TraitDecl {
        let start = self.advance().span;
        attrs.extend(self.parse_attributes());
        let name = self.parse_ident("trait name expected");
        self.check_declared_ident(&name, false);
        let type_params = self.parse_type_params();
        let mut is_refining = self.eat(&TokenKind::Ellipsis);
        let extends = self.parse_extends();
        is_refining |= self.eat(&TokenKind::Ellipsis);
        let members = self.parse_class_body();
        let end = self.prev_span();
        TraitDecl {
            attrs,
            is_refining,
            name,
            type_params,
            extends,
            members,
            span: start.merge(end),
        }
    }

    fn parse_extends(&mut self) -> Vec<crate::model::ast::TypeExpr> {
        let mut out = Vec::new();
        if self.eat(&TokenKind::KwExtends) {
            out.push(self.parse_type());
            while self.eat(&TokenKind::Comma) {
                out.push(self.parse_type());
            }
        }
        out
    }

    fn parse_class_body(&mut self) -> Vec<TopDecl> {
        self.expect(&TokenKind::LBrace, "'{' expected for body");
        let mut members = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() {
            let prev = self.pos;
            if let Some(m) = self.parse_top_decl(true) {
                members.push(m);
            } else if self.pos == prev {
                let sp = self.current().span;
                self.error(sp, "unexpected token in member body");
                self.advance();
                self.synchronize_decl();
            }
        }
        self.expect(&TokenKind::RBrace, "'}' expected");
        members
    }

    fn parse_type_decl(&mut self, mut attrs: Vec<Attribute>, is_opaque: bool) -> TypeDecl {
        let start = self.advance().span; // type
        attrs.extend(self.parse_attributes());
        let name = self.parse_ident("type name expected");
        self.check_declared_ident(&name, false);
        let pre_chars = self.parse_type_characteristics();
        let type_params = self.parse_type_params();
        let mut is_refining = self.eat(&TokenKind::Ellipsis);
        let mut characteristics = pre_chars;
        characteristics.extend(self.parse_type_characteristics());
        let extends = self.parse_extends();
        is_refining |= self.eat(&TokenKind::Ellipsis);
        let rhs = if self.eat(&TokenKind::Eq) {
            let is_subset = is_ident_like(self.peek_kind(0))
                && matches!(self.peek_kind(1), TokenKind::Colon | TokenKind::Pipe);
            if is_subset {
                let binder = self.parse_ident("subset type variable expected");
                self.check_declared_ident(&binder, false);
                let base = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type())
                } else {
                    None
                };
                self.expect(&TokenKind::Pipe, "'|' expected in subset type");
                let constraint = Box::new(self.parse_expr());
                let witness = Box::new(self.parse_optional_witness());
                Some(TypeSynonymRhs::Subset {
                    binder,
                    base,
                    constraint,
                    witness,
                })
            } else {
                Some(TypeSynonymRhs::Synonym(self.parse_type()))
            }
        } else {
            None
        };
        let members = if self.at(&TokenKind::LBrace) {
            self.parse_class_body()
        } else {
            let _ = self.eat(&TokenKind::Semi);
            Vec::new()
        };
        let end = self.prev_span();
        TypeDecl {
            attrs,
            is_opaque,
            is_refining,
            name,
            type_params,
            characteristics,
            extends,
            rhs,
            members,
            span: start.merge(end),
        }
    }

    fn parse_newtype(&mut self, mut attrs: Vec<Attribute>) -> NewtypeDecl {
        let start = self.advance().span; // newtype
        attrs.extend(self.parse_attributes());
        let name = self.parse_ident("newtype name expected");
        self.check_declared_ident(&name, false);
        let type_params = self.parse_type_params();
        let mut is_refining = self.eat(&TokenKind::Ellipsis);
        let extends = self.parse_extends();
        is_refining |= self.eat(&TokenKind::Ellipsis);
        let mut base = None;
        let mut constraint_binder = None;
        let mut constraint = None;
        let mut witness = None;
        if self.eat(&TokenKind::Eq) {
            let is_constrained = is_ident_like(self.peek_kind(0))
                && matches!(self.peek_kind(1), TokenKind::Colon | TokenKind::Pipe);
            if is_constrained {
                let b = self.parse_ident("newtype binder expected");
                self.check_declared_ident(&b, false);
                constraint_binder = Some(b);
                if self.eat(&TokenKind::Colon) {
                    base = Some(self.parse_type());
                }
                if self.eat(&TokenKind::Pipe) {
                    constraint = Some(self.parse_expr());
                    witness = self.parse_optional_witness();
                }
            } else {
                base = Some(self.parse_type());
                witness = self.parse_optional_witness();
            }
        }
        let members = if self.at(&TokenKind::LBrace) {
            self.parse_class_body()
        } else {
            let _ = self.eat(&TokenKind::Semi);
            Vec::new()
        };
        let end = self.prev_span();
        NewtypeDecl {
            attrs,
            is_refining,
            name,
            type_params,
            base,
            extends,
            constraint_binder,
            constraint,
            witness,
            members,
            span: start.merge(end),
        }
    }

    fn parse_optional_witness(&mut self) -> Option<Witness> {
        let is_ghost =
            if self.at(&TokenKind::KwGhost) && matches!(self.peek_kind(1), TokenKind::KwWitness) {
                self.advance();
                true
            } else {
                false
            };
        if !self.eat(&TokenKind::KwWitness) {
            return None;
        }
        if self.eat(&TokenKind::Star) {
            Some(Witness::Star)
        } else {
            Some(Witness::Expr {
                is_ghost,
                expr: self.parse_expr(),
            })
        }
    }

    fn parse_const(
        &mut self,
        mut attrs: Vec<Attribute>,
        is_static: bool,
        is_ghost: bool,
        is_opaque: bool,
    ) -> ConstDecl {
        let start = self.advance().span; // const
        attrs.extend(self.parse_attributes());
        let name = self.parse_ident_or_int("const name expected");
        self.check_declared_ident(&name, false);
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type())
        } else {
            None
        };
        let init = if self.eat(&TokenKind::ColonEq) {
            Some(self.parse_expr())
        } else {
            None
        };
        let _ = self.eat(&TokenKind::Semi);
        let end = self.prev_span();
        ConstDecl {
            attrs,
            is_static,
            is_ghost,
            is_opaque,
            name,
            ty,
            init,
            span: start.merge(end),
        }
    }

    fn parse_field(&mut self, mut attrs: Vec<Attribute>, is_ghost: bool) -> FieldDecl {
        let start = self.advance().span; // var
        attrs.extend(self.parse_attributes());
        let mut names = Vec::new();
        loop {
            let name = self.parse_ident_or_int("field name expected");
            self.check_declared_ident(&name, false);
            let ty = if self.eat(&TokenKind::Colon) {
                Some(self.parse_type())
            } else {
                None
            };
            names.push((name, ty));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let _ = self.eat(&TokenKind::Semi);
        let end = self.prev_span();
        FieldDecl {
            attrs,
            is_ghost,
            names,
            span: start.merge(end),
        }
    }

    #[allow(clippy::too_many_lines)]
    fn parse_function(&mut self, mut attrs: Vec<Attribute>, mods: DeclModifiers) -> FunctionDecl {
        let is_predicate = matches!(
            self.peek_kind(0),
            TokenKind::KwPredicate | TokenKind::KwCopredicate
        );
        let start = self.advance().span;
        let has_method_kw = self.eat(&TokenKind::KwMethod);
        attrs.extend(self.parse_attributes());
        let kind = match (mods.fixity, is_predicate, has_method_kw) {
            (DeclFixity::Twostate, true, _) => FunctionKind::TwostatePredicate,
            (DeclFixity::Twostate, false, _) => FunctionKind::TwostateFunction,
            (DeclFixity::Least, _, _) => FunctionKind::LeastPredicate,
            (DeclFixity::Greatest, _, _) => FunctionKind::GreatestPredicate,
            (DeclFixity::Normal, true, true) => FunctionKind::PredicateMethod,
            (DeclFixity::Normal, true, false) => FunctionKind::Predicate,
            (DeclFixity::Normal, false, true) => FunctionKind::FunctionMethod,
            (DeclFixity::Normal, false, false) => FunctionKind::Function,
        };
        let name = self.parse_ident_or_int("function name expected");
        self.check_declared_ident(&name, false);
        let type_params = self.parse_type_params();
        let k_type = self.parse_optional_k_type();
        if k_type.is_some()
            && !matches!(
                kind,
                FunctionKind::LeastPredicate | FunctionKind::GreatestPredicate
            )
        {
            self.error(
                start,
                "a formal [ ] declaration is only allowed for least and greatest predicates",
            );
        }
        if self.opts.function_syntax == bayleaf_core::FunctionSyntax::V3 && mods.is_ghost {
            self.error(
                start,
                "a function cannot be declared 'ghost' (it is 'ghost' by default when using --function-syntax:3)",
            );
        }
        if self.opts.function_syntax == bayleaf_core::FunctionSyntax::V4 && has_method_kw {
            self.error(
                start,
                "the phrase 'function method' / 'predicate method' is not allowed when using --function-syntax:4",
            );
        }
        if mods.is_ghost && has_method_kw {
            self.error(
                start,
                "a function/predicate method cannot be declared 'ghost'",
            );
        }
        if matches!(
            kind,
            FunctionKind::TwostateFunction | FunctionKind::TwostatePredicate
        ) && (mods.is_ghost || has_method_kw)
        {
            self.error(
                start,
                "a two-state function or predicate cannot be declared 'ghost' or 'method'",
            );
        }
        let is_refining = self.eat(&TokenKind::Ellipsis);
        let (params, return_name, return_type) = if is_refining && !self.at(&TokenKind::LParen) {
            (Vec::new(), None, None)
        } else {
            let p = self.parse_params(false);
            let ret = if self.eat(&TokenKind::Colon) {
                if self.at(&TokenKind::LParen) && self.looks_like_named_return() {
                    self.advance(); // (
                    let _r_attrs = self.parse_attributes();
                    let r_name = self.parse_ident("return name expected");
                    self.check_declared_ident(&r_name, false);
                    self.expect(&TokenKind::Colon, "':' expected after return name");
                    let r_ty = self.parse_type();
                    self.expect(&TokenKind::RParen, "')' expected after named return");
                    (Some(r_name), Some(r_ty))
                } else {
                    (None, Some(self.parse_type()))
                }
            } else {
                (None, None)
            };
            if is_predicate
                && let Some(ref rt) = ret.1
                && !matches!(rt, crate::model::ast::TypeExpr::Primitive(s, _) if s == "bool")
                && !matches!(
                    rt,
                    crate::model::ast::TypeExpr::Named { path, args, .. }
                        if args.is_empty() && path.len() == 1 && path[0].name == "bool"
                )
            {
                self.error(start, "predicate return type should be bool");
            }
            (p, ret.0, ret.1)
        };
        let specs = self.parse_spec_clauses();
        for sp in &specs {
            if let SpecClause::Decreases { items, .. } = sp {
                for it in items {
                    if let crate::model::ast::DecreasesItem::Star(s_sp) = it {
                        self.error(*s_sp, "A '*' expression is not allowed here");
                    }
                }
            }
        }
        let _ = self.eat(&TokenKind::Ellipsis);
        let body = if self.eat(&TokenKind::LBrace) {
            if self.eat(&TokenKind::Ellipsis) && self.at(&TokenKind::RBrace) {
                self.advance();
                None
            } else {
                let prev_semi = self.allow_stmt_expr_semi;
                self.allow_stmt_expr_semi = true;
                let e = self.parse_expr();
                self.allow_stmt_expr_semi = prev_semi;
                self.expect(&TokenKind::RBrace, "'}' expected after function body");
                Some(e)
            }
        } else {
            None
        };
        let by_method = if self.eat(&TokenKind::KwBy) {
            self.expect(&TokenKind::KwMethod, "'method' expected after 'by'");
            Some(self.parse_block_stmt())
        } else {
            None
        };
        if by_method.is_some() && (mods.is_ghost || has_method_kw) {
            self.error(
                start,
                "a function/predicate with 'by method' cannot be declared 'ghost' or 'method'",
            );
        }
        let end = self.prev_span();
        FunctionDecl {
            attrs,
            is_static: mods.is_static,
            is_ghost: mods.is_ghost,
            is_opaque: mods.is_opaque,
            is_refining,
            kind,
            name,
            type_params,
            params,
            return_name,
            return_type,
            k_type,
            specs,
            body,
            by_method,
            span: start.merge(end),
        }
    }

    fn parse_method(&mut self, mut attrs: Vec<Attribute>, mods: DeclModifiers) -> MethodDecl {
        let kind = match self.peek_kind(0) {
            TokenKind::KwConstructor => MethodKind::Constructor,
            TokenKind::KwColemma => MethodKind::GreatestLemma,
            TokenKind::KwLemma if mods.fixity == DeclFixity::Twostate => MethodKind::TwostateLemma,
            TokenKind::KwLemma if mods.fixity == DeclFixity::Least => MethodKind::LeastLemma,
            TokenKind::KwLemma if mods.fixity == DeclFixity::Greatest => MethodKind::GreatestLemma,
            TokenKind::KwLemma => MethodKind::Lemma,
            _ => MethodKind::Method,
        };
        let start = self.advance().span;
        attrs.extend(self.parse_attributes());
        let name = if kind == MethodKind::Constructor
            && (self.at(&TokenKind::LParen)
                || self.at(&TokenKind::Lt)
                || self.at(&TokenKind::Ellipsis)
                || self.at(&TokenKind::LBrace))
        {
            None
        } else {
            let id = self.parse_ident_or_int("method name expected");
            self.check_declared_ident(&id, false);
            Some(id)
        };
        let type_params = self.parse_type_params();
        let k_type = self.parse_optional_k_type();
        if k_type.is_some() && !matches!(kind, MethodKind::LeastLemma | MethodKind::GreatestLemma) {
            self.error(
                start,
                "a formal [ ] declaration is only allowed for least and greatest lemmas",
            );
        }
        let is_refining = self.eat(&TokenKind::Ellipsis);
        let (params, returns) = if is_refining && !self.at(&TokenKind::LParen) {
            (Vec::new(), Vec::new())
        } else {
            let p = self.parse_params(false);
            let r = if self.eat(&TokenKind::KwReturns) {
                self.parse_params(false)
            } else {
                Vec::new()
            };
            (p, r)
        };
        let specs = self.parse_spec_clauses();
        let body = if self.at(&TokenKind::LBrace) {
            Some(self.parse_block_stmt())
        } else {
            None
        };
        let end = self.prev_span();
        MethodDecl {
            attrs,
            is_static: mods.is_static,
            is_ghost: mods.is_ghost,
            is_opaque: mods.is_opaque,
            is_refining,
            kind,
            name,
            type_params,
            params,
            returns,
            k_type,
            specs,
            body,
            span: start.merge(end),
        }
    }

    fn parse_iterator(&mut self, mut attrs: Vec<Attribute>) -> IteratorDecl {
        let start = self.advance().span; // iterator
        attrs.extend(self.parse_attributes());
        let name = self.parse_ident("iterator name expected");
        self.check_declared_ident(&name, false);
        let type_params = self.parse_type_params();
        let is_refining = self.eat(&TokenKind::Ellipsis);
        let (params, yields) = if is_refining && !self.at(&TokenKind::LParen) {
            (Vec::new(), Vec::new())
        } else {
            let p = self.parse_params(false);
            let y = if self.eat(&TokenKind::KwYields) {
                self.parse_params(false)
            } else {
                Vec::new()
            };
            (p, y)
        };
        let specs = self.parse_spec_clauses();
        let body = if self.at(&TokenKind::LBrace) {
            Some(self.parse_block_stmt())
        } else {
            None
        };
        let end = self.prev_span();
        IteratorDecl {
            attrs,
            is_refining,
            name,
            type_params,
            params,
            yields,
            specs,
            body,
            span: start.merge(end),
        }
    }

    fn looks_like_named_return(&mut self) -> bool {
        let saved = self.save();
        self.advance(); // (
        let _ = self.parse_attributes();
        let ok = is_ident_like(self.peek_kind(0)) && matches!(self.peek_kind(1), TokenKind::Colon);
        self.restore(saved);
        ok
    }

    fn parse_optional_k_type(&mut self) -> Option<crate::model::ast::TypeExpr> {
        if !self.eat(&TokenKind::LBracket) {
            return None;
        }
        let ty = self.parse_type();
        self.expect(&TokenKind::RBracket, "']' expected after k-type");
        Some(ty)
    }

    pub(crate) fn parse_params(&mut self, allow_nameless: bool) -> Vec<Param> {
        self.expect(&TokenKind::LParen, "'(' expected for parameter list");
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at_eof() {
            let p_start = self.current().span;
            let attrs = self.parse_attributes();
            let mut is_ghost = false;
            let mut is_new = false;
            let mut is_older = false;
            loop {
                if self.eat(&TokenKind::KwGhost) {
                    is_ghost = true;
                } else if self.eat(&TokenKind::KwNew) {
                    is_new = true;
                } else if let TokenKind::Ident(s) = self.peek_kind(0)
                    && s == "older"
                    && !matches!(self.peek_kind(1), TokenKind::Colon)
                {
                    is_older = true;
                    self.advance();
                } else if self.at(&TokenKind::KwNameonly)
                    && !matches!(self.peek_kind(1), TokenKind::Colon | TokenKind::RParen)
                {
                    self.advance();
                } else {
                    break;
                }
            }
            let (name, ty) = if matches!(self.peek_kind(0), TokenKind::IntLit(_))
                && matches!(self.peek_kind(1), TokenKind::Colon)
            {
                let TokenKind::IntLit(num_name) = self.advance().kind else {
                    unreachable!()
                };
                let n = crate::model::ast::Ident {
                    name: num_name,
                    span: p_start,
                };
                self.advance(); // :
                let t = Some(self.parse_type());
                (Some(n), t)
            } else if allow_nameless && !matches!(self.peek_kind(1), TokenKind::Colon) {
                (None, Some(self.parse_type()))
            } else {
                let n = self.parse_ident("parameter name expected");
                if !allow_nameless {
                    self.check_declared_ident(&n, false);
                }
                let t = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type())
                } else {
                    None
                };
                (Some(n), t)
            };
            let default = if self.eat(&TokenKind::ColonEq) {
                let prev_semi = self.allow_stmt_expr_semi;
                self.allow_stmt_expr_semi = true;
                let d = self.parse_expr();
                self.allow_stmt_expr_semi = prev_semi;
                Some(d)
            } else {
                None
            };
            let p_end = self.prev_span();
            params.push(Param {
                attrs,
                is_ghost,
                is_new,
                is_older,
                name,
                ty,
                default,
                span: p_start.merge(p_end),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')' expected after parameter list");
        params
    }

    pub(crate) fn parse_spec_clauses(&mut self) -> Vec<SpecClause> {
        self.parse_spec_clauses_inner()
    }

    pub(crate) fn parse_lambda_spec_clauses(&mut self) -> Vec<SpecClause> {
        let prev_unparen = self.allow_unparen_lambda;
        self.allow_unparen_lambda = false;
        let specs = self.parse_spec_clauses_inner();
        self.allow_unparen_lambda = prev_unparen;
        specs
    }

    #[allow(clippy::too_many_lines)]
    fn parse_spec_clauses_inner(&mut self) -> Vec<SpecClause> {
        let mut specs = Vec::new();
        loop {
            let start = self.current().span;
            let is_yield = self.at(&TokenKind::KwYield)
                && matches!(
                    self.peek_kind(1),
                    TokenKind::KwRequires | TokenKind::KwEnsures | TokenKind::KwReads
                );
            if is_yield {
                self.advance();
            }
            let is_free = matches!(self.peek_kind(0), TokenKind::Ident(s) if s == "free")
                && matches!(
                    self.peek_kind(1),
                    TokenKind::KwRequires | TokenKind::KwEnsures
                );
            if is_free {
                self.advance();
            }
            match self.peek_kind(0) {
                TokenKind::KwRequires => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let label = self.try_parse_colon_label();
                    let expr = self.parse_expr();
                    let _ = self.eat(&TokenKind::Semi);
                    let end = self.prev_span();
                    specs.push(SpecClause::Requires {
                        attrs,
                        is_free,
                        is_yield,
                        label,
                        expr,
                        span: start.merge(end),
                    });
                }
                TokenKind::KwEnsures => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let expr = self.parse_expr();
                    let _ = self.eat(&TokenKind::Semi);
                    let end = self.prev_span();
                    specs.push(SpecClause::Ensures {
                        attrs,
                        is_free,
                        is_yield,
                        expr,
                        span: start.merge(end),
                    });
                }
                TokenKind::KwReads => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let frames = self.parse_frame_list();
                    let _ = self.eat(&TokenKind::Semi);
                    let end = self.prev_span();
                    specs.push(SpecClause::Reads {
                        attrs,
                        is_yield,
                        frames,
                        span: start.merge(end),
                    });
                }
                TokenKind::KwModifies => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let frames = self.parse_frame_list();
                    let _ = self.eat(&TokenKind::Semi);
                    let end = self.prev_span();
                    specs.push(SpecClause::Modifies {
                        attrs,
                        frames,
                        span: start.merge(end),
                    });
                }
                TokenKind::KwDecreases => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let items = self.parse_decreases_list();
                    let _ = self.eat(&TokenKind::Semi);
                    let end = self.prev_span();
                    specs.push(SpecClause::Decreases {
                        attrs,
                        items,
                        span: start.merge(end),
                    });
                }
                TokenKind::KwInvariant => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let expr = self.parse_expr();
                    let _ = self.eat(&TokenKind::Semi);
                    let end = self.prev_span();
                    specs.push(SpecClause::Invariant {
                        attrs,
                        expr,
                        span: start.merge(end),
                    });
                }
                _ => {
                    if is_yield {
                        self.error(start, "specification expected after 'yield'");
                    }
                    break;
                }
            }
        }
        specs
    }

    pub(crate) fn parse_frame_list(&mut self) -> Vec<FrameExpr> {
        let mut frames = Vec::new();
        loop {
            if self.at(&TokenKind::Star) {
                let sp = self.advance().span;
                frames.push(FrameExpr::Star(sp));
            } else if self.eat(&TokenKind::Backtick) {
                let id = self.parse_ident("field name expected after '`'");
                frames.push(FrameExpr::Backtick(id));
            } else {
                frames.push(FrameExpr::Expr(self.parse_expr()));
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        frames
    }

    fn parse_decreases_list(&mut self) -> Vec<DecreasesItem> {
        let mut items = Vec::new();
        loop {
            if self.at(&TokenKind::Star) {
                let sp = self.advance().span;
                items.push(DecreasesItem::Star(sp));
            } else {
                items.push(DecreasesItem::Expr(self.parse_expr()));
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        items
    }
}
