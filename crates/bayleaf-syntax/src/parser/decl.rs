use bayleaf_core::{FunctionSyntax, GeneralTraits, QuantifierSyntax};

use crate::ast::{
    Attribute, ClassDecl, ConstDecl, DatatypeCtor, DatatypeDecl, DecreasesItem, ExportDecl,
    ExportItem, Expr, FieldDecl, FrameExpr, FunctionDecl, FunctionKind, ImportDecl, IteratorDecl,
    MethodDecl, MethodKind, ModuleDecl, NewtypeDecl, Param, SpecClause, TopDecl, TraitDecl,
    TypeDecl, TypeSynonymRhs, Witness,
};
use crate::parser::{Parser, is_ident_like};
use crate::token::TokenKind;

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclFixity {
    Normal,
    Twostate,
    Least,
    Greatest,
}

#[derive(Clone, Copy)]
struct DeclModifiers {
    is_static: bool,
    is_ghost: bool,
    is_opaque: bool,
    fixity: DeclFixity,
}

impl Parser<'_> {
    #[allow(clippy::too_many_lines)]
    pub(crate) fn parse_top_decl(&mut self, in_class_like: bool) -> Option<TopDecl> {
        let attrs = self.parse_attributes();

        let saved_opts = self.opts.clone();
        self.apply_options_attrs(&attrs);

        let mut is_abstract = false;
        let mut is_static = false;
        let mut is_ghost = false;
        let mut is_opaque = false;
        let mut fixity = DeclFixity::Normal;

        loop {
            match self.peek_kind(0) {
                TokenKind::KwAbstract => {
                    is_abstract = true;
                    self.advance();
                }
                TokenKind::KwStatic => {
                    is_static = true;
                    self.advance();
                }
                TokenKind::KwGhost => {
                    is_ghost = true;
                    self.advance();
                }
                TokenKind::KwOpaque => {
                    is_opaque = true;
                    self.advance();
                }
                TokenKind::KwTwostate => {
                    fixity = DeclFixity::Twostate;
                    self.advance();
                }
                TokenKind::KwLeast => {
                    fixity = DeclFixity::Least;
                    self.advance();
                }
                TokenKind::KwGreatest => {
                    fixity = DeclFixity::Greatest;
                    self.advance();
                }
                _ => break,
            }
        }

        match self.peek_kind(0) {
            TokenKind::KwModule => {
                let d = TopDecl::Module(self.parse_module(attrs, is_abstract));
                self.opts = saved_opts;
                Some(d)
            }
            TokenKind::KwImport => Some(TopDecl::Import(self.parse_import(attrs))),
            TokenKind::KwExport => Some(TopDecl::Export(self.parse_export())),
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
                Some(TopDecl::Function(self.parse_function(
                    attrs,
                    DeclModifiers {
                        is_static,
                        is_ghost,
                        is_opaque,
                        fixity,
                    },
                )))
            }
            TokenKind::KwMethod | TokenKind::KwLemma | TokenKind::KwConstructor => {
                Some(TopDecl::Method(self.parse_method(
                    attrs,
                    DeclModifiers {
                        is_static,
                        is_ghost,
                        is_opaque,
                        fixity,
                    },
                )))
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
                self.opts = saved_opts;
                None
            }
        }
    }

    fn apply_options_attrs(&mut self, attrs: &[Attribute]) {
        for attr in attrs {
            if attr.name != "options" {
                continue;
            }
            for arg in &attr.args {
                if let Expr::StringLit(s, _) = arg {
                    for tok in s.split_whitespace() {
                        if let Some((k, v)) = tok.split_once(':') {
                            match k.trim_start_matches('-') {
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

    fn parse_module(&mut self, mut attrs: Vec<Attribute>, is_abstract: bool) -> ModuleDecl {
        let start = self.advance().span; // module
        attrs.extend(self.parse_attributes());
        self.apply_options_attrs(&attrs);
        let name = self.parse_qualified_ident("module name expected");
        let refines = if self.eat(&TokenKind::KwRefines) {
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
        ModuleDecl {
            attrs,
            is_abstract,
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
        let (local_name, target) =
            if first.len() == 1 && (self.eat(&TokenKind::Eq) || self.eat(&TokenKind::Colon)) {
                (
                    first.into_iter().next(),
                    self.parse_qualified_ident("module target expected in import"),
                )
            } else {
                (None, first)
            };
        let mut export_sets = Vec::new();
        if self.eat(&TokenKind::KwAs) || self.eat(&TokenKind::Backtick) {
            export_sets.push(self.parse_ident("export set name expected"));
            while self.eat(&TokenKind::Comma) {
                export_sets.push(self.parse_ident("export set name expected"));
            }
        }
        let _ = self.eat(&TokenKind::Semi);
        let end = self.current().span;
        ImportDecl {
            attrs,
            opened,
            local_name,
            target,
            export_sets,
            span: start.merge(end),
        }
    }

    fn parse_export(&mut self) -> ExportDecl {
        let start = self.advance().span; // export
        let name = if is_ident_like(self.peek_kind(0))
            && !matches!(
                self.peek_kind(0),
                TokenKind::KwExtends | TokenKind::KwProvides | TokenKind::KwReveals
            ) {
            Some(self.parse_ident("export set name expected"))
        } else {
            None
        };
        let mut extends = Vec::new();
        if self.eat(&TokenKind::KwExtends) {
            extends.push(self.parse_ident("export set name expected"));
            while self.eat(&TokenKind::Comma) {
                extends.push(self.parse_ident("export set name expected"));
            }
        }
        let mut provides = Vec::new();
        let mut reveals = Vec::new();
        loop {
            if self.eat(&TokenKind::KwProvides) {
                provides.extend(self.parse_export_items());
            } else if self.eat(&TokenKind::KwReveals) {
                reveals.extend(self.parse_export_items());
            } else {
                break;
            }
        }
        let _ = self.eat(&TokenKind::Semi);
        let end = self.current().span;
        ExportDecl {
            name,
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
                let path = self.parse_qualified_ident("export item name expected");
                let all_members = if self.eat(&TokenKind::Dot) {
                    self.expect(&TokenKind::Star, "'*' expected after '.' in export item");
                    true
                } else {
                    false
                };
                let end = self.current().span;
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
        let type_params = self.parse_type_params();
        let extends = self.parse_extends();
        self.expect(&TokenKind::Eq, "'=' expected in datatype declaration");
        let _ = self.eat(&TokenKind::Pipe);
        let mut ctors = Vec::new();
        loop {
            let ctor_attrs = self.parse_attributes();
            let ctor_start = self.current().span;
            let ctor_name = if let TokenKind::IntLit(s) = self.peek_kind(0).clone() {
                let sp = self.advance().span;
                crate::ast::Ident { name: s, span: sp }
            } else {
                self.parse_ident("datatype constructor name expected")
            };
            let params = if self.at(&TokenKind::LParen) {
                self.parse_params(true)
            } else {
                Vec::new()
            };
            let ctor_end = self.current().span;
            ctors.push(DatatypeCtor {
                attrs: ctor_attrs,
                name: ctor_name,
                params,
                span: ctor_start.merge(ctor_end),
            });
            if !self.eat(&TokenKind::Pipe) {
                break;
            }
        }
        let members = if self.at(&TokenKind::LBrace) {
            self.parse_class_body()
        } else {
            let _ = self.eat(&TokenKind::Semi);
            Vec::new()
        };
        let end = self.current().span;
        DatatypeDecl {
            attrs,
            is_codatatype,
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
        let type_params = self.parse_type_params();
        let extends = self.parse_extends();
        let members = self.parse_class_body();
        let end = self.current().span;
        ClassDecl {
            attrs,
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
        let type_params = self.parse_type_params();
        let extends = self.parse_extends();
        let members = self.parse_class_body();
        let end = self.current().span;
        TraitDecl {
            attrs,
            name,
            type_params,
            extends,
            members,
            span: start.merge(end),
        }
    }

    fn parse_extends(&mut self) -> Vec<crate::ast::TypeExpr> {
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
        let type_params = self.parse_type_params();
        let characteristics = self.parse_type_characteristics();
        let rhs = if self.eat(&TokenKind::Eq) {
            let is_subset = is_ident_like(self.peek_kind(0))
                && matches!(self.peek_kind(1), TokenKind::Colon | TokenKind::Pipe);
            if is_subset {
                let binder = self.parse_ident("subset type variable expected");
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
        let end = self.current().span;
        TypeDecl {
            attrs,
            is_opaque,
            name,
            type_params,
            characteristics,
            rhs,
            members,
            span: start.merge(end),
        }
    }

    fn parse_newtype(&mut self, mut attrs: Vec<Attribute>) -> NewtypeDecl {
        let start = self.advance().span; // newtype
        attrs.extend(self.parse_attributes());
        let name = self.parse_ident("newtype name expected");
        let _type_params = self.parse_type_params();
        let mut base = None;
        let mut constraint_binder = None;
        let mut constraint = None;
        let mut witness = None;
        if self.eat(&TokenKind::Eq) {
            let is_constrained = is_ident_like(self.peek_kind(0))
                && matches!(self.peek_kind(1), TokenKind::Colon | TokenKind::Pipe);
            if is_constrained {
                constraint_binder = Some(self.parse_ident("newtype binder expected"));
                if self.eat(&TokenKind::Colon) {
                    base = Some(self.parse_type());
                }
                if self.eat(&TokenKind::Pipe) {
                    constraint = Some(self.parse_expr());
                    witness = self.parse_optional_witness();
                }
            } else {
                base = Some(self.parse_type());
            }
        }
        let members = if self.at(&TokenKind::LBrace) {
            self.parse_class_body()
        } else {
            let _ = self.eat(&TokenKind::Semi);
            Vec::new()
        };
        let end = self.current().span;
        NewtypeDecl {
            attrs,
            name,
            base,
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
        let name = self.parse_ident("const name expected");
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
        let end = self.current().span;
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

    fn parse_field(&mut self, attrs: Vec<Attribute>, is_ghost: bool) -> FieldDecl {
        let start = self.advance().span; // var
        let mut names = Vec::new();
        loop {
            let name = self.parse_ident("field name expected");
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
        let end = self.current().span;
        FieldDecl {
            attrs,
            is_ghost,
            names,
            span: start.merge(end),
        }
    }

    fn parse_function(&mut self, mut attrs: Vec<Attribute>, mods: DeclModifiers) -> FunctionDecl {
        let is_predicate = matches!(self.peek_kind(0), TokenKind::KwPredicate);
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
        let name = self.parse_ident("function name expected");
        let type_params = self.parse_type_params();
        let k_type = self.parse_optional_k_type();
        let params = self.parse_params(false);
        let (return_name, return_type) = if self.eat(&TokenKind::Colon) {
            if self.at(&TokenKind::LParen) && self.looks_like_named_return() {
                self.advance(); // (
                let _r_attrs = self.parse_attributes();
                let r_name = self.parse_ident("return name expected");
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
        let specs = self.parse_spec_clauses();
        let body = if self.eat(&TokenKind::LBrace) {
            let prev_semi = self.allow_stmt_expr_semi;
            self.allow_stmt_expr_semi = true;
            let e = self.parse_expr();
            self.allow_stmt_expr_semi = prev_semi;
            self.expect(&TokenKind::RBrace, "'}' expected after function body");
            Some(e)
        } else {
            None
        };
        let by_method = if self.eat(&TokenKind::KwBy) {
            self.expect(&TokenKind::KwMethod, "'method' expected after 'by'");
            Some(self.parse_block_stmt())
        } else {
            None
        };
        let end = self.current().span;
        FunctionDecl {
            attrs,
            is_static: mods.is_static,
            is_ghost: mods.is_ghost,
            is_opaque: mods.is_opaque,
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
            TokenKind::KwLemma if mods.fixity == DeclFixity::Twostate => MethodKind::TwostateLemma,
            TokenKind::KwLemma if mods.fixity == DeclFixity::Least => MethodKind::LeastLemma,
            TokenKind::KwLemma if mods.fixity == DeclFixity::Greatest => MethodKind::GreatestLemma,
            TokenKind::KwLemma => MethodKind::Lemma,
            _ => MethodKind::Method,
        };
        let start = self.advance().span;
        attrs.extend(self.parse_attributes());
        let name = if kind == MethodKind::Constructor
            && (self.at(&TokenKind::LParen) || self.at(&TokenKind::Lt))
        {
            None
        } else {
            Some(self.parse_ident("method name expected"))
        };
        let type_params = self.parse_type_params();
        let k_type = self.parse_optional_k_type();
        let params = self.parse_params(false);
        let returns = if self.eat(&TokenKind::KwReturns) {
            self.parse_params(false)
        } else {
            Vec::new()
        };
        let specs = self.parse_spec_clauses();
        let body = if self.at(&TokenKind::LBrace) {
            Some(self.parse_block_stmt())
        } else {
            None
        };
        let end = self.current().span;
        MethodDecl {
            attrs,
            is_static: mods.is_static,
            is_ghost: mods.is_ghost,
            is_opaque: mods.is_opaque,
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

    fn parse_iterator(&mut self, attrs: Vec<Attribute>) -> IteratorDecl {
        let start = self.advance().span; // iterator
        let name = self.parse_ident("iterator name expected");
        let type_params = self.parse_type_params();
        let params = self.parse_params(false);
        let yields = if self.eat(&TokenKind::KwYields) {
            self.parse_params(false)
        } else {
            Vec::new()
        };
        let specs = self.parse_spec_clauses();
        let body = if self.at(&TokenKind::LBrace) {
            Some(self.parse_block_stmt())
        } else {
            None
        };
        let end = self.current().span;
        IteratorDecl {
            attrs,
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

    fn parse_optional_k_type(&mut self) -> Option<crate::ast::TypeExpr> {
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
                } else {
                    break;
                }
            }
            let (name, ty) = if allow_nameless && !matches!(self.peek_kind(1), TokenKind::Colon) {
                (None, Some(self.parse_type()))
            } else {
                let n = self.parse_ident("parameter name expected");
                let t = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type())
                } else {
                    None
                };
                (Some(n), t)
            };
            let default = if self.eat(&TokenKind::ColonEq) {
                Some(self.parse_expr())
            } else {
                None
            };
            let p_end = self.current().span;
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
        let mut specs = Vec::new();
        loop {
            let start = self.current().span;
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
                    let label = if is_ident_like(self.peek_kind(0))
                        && matches!(self.peek_kind(1), TokenKind::Colon)
                    {
                        let l = self.parse_ident("label expected");
                        self.advance();
                        Some(l)
                    } else {
                        None
                    };
                    let expr = self.parse_expr();
                    let end = self.current().span;
                    specs.push(SpecClause::Requires {
                        attrs,
                        is_free,
                        label,
                        expr,
                        span: start.merge(end),
                    });
                }
                TokenKind::KwEnsures => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let expr = self.parse_expr();
                    let end = self.current().span;
                    specs.push(SpecClause::Ensures {
                        attrs,
                        is_free,
                        expr,
                        span: start.merge(end),
                    });
                }
                TokenKind::KwReads => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let frames = self.parse_frame_list();
                    let end = self.current().span;
                    specs.push(SpecClause::Reads {
                        attrs,
                        frames,
                        span: start.merge(end),
                    });
                }
                TokenKind::KwModifies => {
                    self.advance();
                    let attrs = self.parse_attributes();
                    let frames = self.parse_frame_list();
                    let end = self.current().span;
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
                    let end = self.current().span;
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
                    let end = self.current().span;
                    specs.push(SpecClause::Invariant {
                        attrs,
                        expr,
                        span: start.merge(end),
                    });
                }
                _ => break,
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
                frames.push(FrameExpr::Expr(Expr::Ident(id)));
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
