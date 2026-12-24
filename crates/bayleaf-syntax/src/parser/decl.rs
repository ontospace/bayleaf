use bayleaf_core::{FunctionSyntax, GeneralTraits, QuantifierSyntax, Span};

use crate::model::ast::{
    Attribute, ClassDecl, ConstDecl, DatatypeCtor, DatatypeDecl, ExportDecl, ExportItem, Expr,
    FieldDecl, FunctionDecl, FunctionKind, Ident, ImportDecl, IteratorDecl, MethodDecl, MethodKind,
    ModuleDecl, NewtypeDecl, Param, TopDecl, TraitDecl, TypeDecl, TypeExpr, TypeSynonymRhs,
    Witness,
};
use crate::model::token::TokenKind;
use crate::parser::recover::{
    is_replaceable, starts_ident, starts_member, starts_method, starts_top_decl,
};
use crate::parser::spec::SpecContext;
use crate::parser::ty::{type_span, type_to_string};
use crate::parser::{Parser, is_ident_like, is_ident_or_int};

/// The modifiers in front of a declaration, each with the token that set it.
#[allow(clippy::struct_field_names)]
#[derive(Clone, Copy, Default)]
struct DeclModifiers {
    abstract_span: Option<Span>,
    replaceable_span: Option<Span>,
    ghost_span: Option<Span>,
    static_span: Option<Span>,
    opaque_span: Option<Span>,
}

/// Dafny's `AllowedDeclModifiers`.
#[allow(clippy::struct_excessive_bools)]
#[derive(Clone, Copy, Default)]
struct Allowed {
    module: bool,
    ghost: bool,
    /// The declaration is ghost without the modifier, which is therefore an error.
    already_ghost: bool,
    is_static: bool,
    opaque: bool,
}

impl Allowed {
    const NONE: Self = Self {
        module: false,
        ghost: false,
        already_ghost: false,
        is_static: false,
        opaque: false,
    };
    const LEMMA: Self = Self {
        already_ghost: true,
        is_static: true,
        ..Self::NONE
    };
    const GHOST_FUNCTION: Self = Self {
        opaque: true,
        ..Self::LEMMA
    };
}

/// Where a class member appears.
#[derive(Clone, Copy, PartialEq, Eq)]
enum MemberContext {
    Module,
    /// The body of a class or trait.
    Class,
    /// The body of another type.
    Type,
}

/// The modifiers that a formal parameter list permits.
#[allow(clippy::struct_excessive_bools)]
#[derive(Clone, Copy)]
struct FormalsContext {
    incoming: bool,
    ghost: bool,
    new: bool,
    older: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FunctionFixity {
    Plain,
    Twostate,
    Least,
    Greatest,
}

impl FunctionFixity {
    const fn adjective(self) -> &'static str {
        match self {
            Self::Plain => "",
            Self::Twostate => "twostate",
            Self::Least => "least",
            Self::Greatest => "greatest",
        }
    }

    const fn is_extreme(self) -> bool {
        matches!(self, Self::Least | Self::Greatest)
    }
}

/// The tokens that identify a function declaration while it is parsed.
struct FunctionHead {
    fixity: FunctionFixity,
    /// Is the keyword `predicate`, without `least` or `greatest`?
    is_predicate: bool,
    keyword: Span,
    method_tok: Option<Span>,
}

fn matches_name(name: &str, attr: &Attribute) -> bool {
    attr.name == name || (attr.is_at_attr && attr.name.eq_ignore_ascii_case(name))
}

impl Parser<'_> {
    /// Parse declarations up to the first token that cannot start one.
    pub(crate) fn parse_module_decls(&mut self, decls: &mut Vec<TopDecl>, is_top_level: bool) {
        while starts_top_decl(self.peek_kind(0)) {
            let attrs = self.parse_at_attributes();
            decls.extend(self.parse_top_decl(attrs, is_top_level));
        }
    }

    fn parse_decl_modifiers(&mut self) -> DeclModifiers {
        let mut mods = DeclModifiers::default();
        loop {
            let (slot, name) = match self.peek_kind(0) {
                TokenKind::KwAbstract => (&mut mods.abstract_span, "abstract"),
                TokenKind::KwGhost => (&mut mods.ghost_span, "ghost"),
                TokenKind::KwStatic => (&mut mods.static_span, "static"),
                TokenKind::KwOpaque => (&mut mods.opaque_span, "opaque"),
                kind if is_replaceable(kind) => (&mut mods.replaceable_span, "replaceable"),
                _ => return mods,
            };
            let sp = self.advance().span;
            if slot.replace(sp).is_some() {
                self.sem_err(sp, format!("Duplicate declaration modifier: {name}"));
            }
        }
    }

    /// Report and clear every modifier that `allowed` does not contain.
    fn check_decl_modifiers(&mut self, mods: &mut DeclModifiers, caption: &str, allowed: Allowed) {
        let article = if caption.starts_with(['i', 'o']) {
            "an"
        } else {
            "a"
        };
        let caption = format!("{article} {caption}");
        let mut reject = |slot: &mut Option<Span>, is_allowed: bool, name: &str| {
            if !is_allowed && let Some(sp) = slot.take() {
                self.sem_err(sp, format!("{caption} cannot be declared '{name}'"));
            }
        };
        reject(&mut mods.abstract_span, allowed.module, "abstract");
        reject(&mut mods.replaceable_span, allowed.module, "replaceable");
        if !allowed.already_ghost {
            reject(&mut mods.ghost_span, allowed.ghost, "ghost");
        } else if let Some(sp) = mods.ghost_span.take() {
            let msg = if caption.ends_with("-by-method") {
                format!(
                    "{caption} has a ghost function body and a non-ghost method body; {caption} declaration does not use the 'ghost' keyword."
                )
            } else if caption == "a function" || caption == "a predicate" {
                format!(
                    "{caption} cannot be declared 'ghost' (it is 'ghost' by default when using --function-syntax:3)"
                )
            } else {
                format!("{caption} cannot be declared 'ghost' (it is 'ghost' by default)")
            };
            self.sem_err(sp, msg);
        }
        let mut reject = |slot: &mut Option<Span>, is_allowed: bool, name: &str| {
            if !is_allowed && let Some(sp) = slot.take() {
                self.sem_err(sp, format!("{caption} cannot be declared '{name}'"));
            }
        };
        reject(&mut mods.static_span, allowed.is_static, "static");
        reject(&mut mods.opaque_span, allowed.opaque, "opaque");
    }

    fn parse_top_decl(&mut self, attrs: Vec<Attribute>, is_top_level: bool) -> Option<TopDecl> {
        let mut mods = self.parse_decl_modifiers();
        let mut check = |this: &mut Self, caption| {
            this.check_decl_modifiers(&mut mods, caption, Allowed::NONE);
        };
        Some(match self.peek_kind(0) {
            TokenKind::KwModule => TopDecl::Module(self.parse_module(attrs, mods)),
            TokenKind::KwImport => TopDecl::Import(self.parse_import(attrs)),
            TokenKind::KwExport => {
                let export = self.parse_export(attrs);
                if is_top_level {
                    self.sem_err(
                        export.span,
                        "There is no point to an export declaration at the top level",
                    );
                }
                TopDecl::Export(export)
            }
            TokenKind::KwDatatype | TokenKind::KwCodatatype => {
                check(self, "datatype or codatatype");
                TopDecl::Datatype(self.parse_datatype(attrs))
            }
            TokenKind::KwClass => {
                check(self, "class");
                TopDecl::Class(self.parse_class(attrs))
            }
            TokenKind::KwTrait => {
                check(self, "trait");
                TopDecl::Trait(self.parse_trait(attrs))
            }
            TokenKind::KwType => TopDecl::TypeDecl(self.parse_type_decl(attrs, mods)),
            TokenKind::KwNewtype => {
                check(self, "newtype");
                TopDecl::Newtype(self.parse_newtype(attrs))
            }
            TokenKind::KwIterator => {
                check(self, "iterator");
                TopDecl::Iterator(self.parse_iterator(attrs))
            }
            _ => return self.parse_member(attrs, mods, MemberContext::Module),
        })
    }

    fn parse_member(
        &mut self,
        attrs: Vec<Attribute>,
        mut mods: DeclModifiers,
        ctx: MemberContext,
    ) -> Option<TopDecl> {
        let mut warn_static = |this: &mut Self, what: &str| {
            if ctx == MemberContext::Module
                && let Some(sp) = mods.static_span.take()
            {
                this.warn(
                    sp,
                    format!(
                        "module-level {what} are always non-instance, so the 'static' keyword is not allowed here"
                    ),
                );
            }
        };
        match self.peek_kind(0) {
            TokenKind::KwVar => {
                if ctx == MemberContext::Module {
                    let sp = self.la_span();
                    self.sem_err(
                        sp,
                        "fields are not allowed to be declared at the module level; instead, wrap the field in a 'class' declaration",
                    );
                    mods.static_span = None;
                }
                Some(TopDecl::Field(self.parse_field(attrs, mods)))
            }
            TokenKind::KwConst => {
                warn_static(self, "const declarations");
                self.parse_const(attrs, mods).map(TopDecl::Const)
            }
            _ if self.at_function_decl() => {
                warn_static(self, "functions");
                Some(TopDecl::Function(self.parse_function(attrs, mods)))
            }
            kind if starts_method(kind) => {
                warn_static(self, "methods");
                Some(TopDecl::Method(self.parse_method(
                    attrs,
                    mods,
                    ctx == MemberContext::Class,
                )))
            }
            _ => {
                self.invalid(if ctx == MemberContext::Module {
                    "TopDecl"
                } else {
                    "ClassMemberDecl"
                });
                None
            }
        }
    }

    fn at_function_decl(&self) -> bool {
        match self.peek_kind(0) {
            TokenKind::KwFunction | TokenKind::KwPredicate | TokenKind::KwCopredicate => true,
            TokenKind::KwLeast | TokenKind::KwGreatest | TokenKind::KwInductive => {
                !matches!(self.peek_kind(1), TokenKind::KwLemma)
            }
            TokenKind::KwTwostate => matches!(
                self.peek_kind(1),
                TokenKind::KwFunction | TokenKind::KwPredicate
            ),
            _ => false,
        }
    }

    fn apply_options_attrs(&mut self, attrs: &[Attribute]) {
        let args = attrs
            .iter()
            .filter(|a| matches_name("options", a))
            .flat_map(|a| &a.args);
        for arg in args {
            let Expr::StringLit(s, _, _) = arg else {
                continue;
            };
            for tok in s.split_whitespace() {
                let Some((k, v)) = tok.split_once([':', '=']) else {
                    continue;
                };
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

    fn parse_module(&mut self, mut attrs: Vec<Attribute>, mut mods: DeclModifiers) -> ModuleDecl {
        let start = self.advance().span; // module
        let allowed = Allowed {
            module: true,
            ..Allowed::NONE
        };
        self.check_decl_modifiers(&mut mods, "module", allowed);
        attrs.extend(self.parse_attributes());
        let saved_opts = self.opts.clone();
        self.apply_options_attrs(&attrs);
        let name = self.parse_module_name();
        let is_replaces = self.at(&TokenKind::KwReplaces);
        let refines = if is_replaces || self.at(&TokenKind::KwRefines) {
            self.advance();
            Some(self.parse_module_name())
        } else {
            if starts_ident(self.peek_kind(0)) {
                let found = self.parse_ident();
                self.sem_err(
                    found.span,
                    format!(
                        "expected either a '{{' or a 'refines' keyword here, found {}",
                        found.name
                    ),
                );
            }
            None
        };
        if let (Some(_), Some(sp)) = (mods.abstract_span, mods.replaceable_span) {
            self.sem_err(sp, "Can't be both replaceable and abstract");
        }
        self.sync("ModuleDefinition", |k| *k == TokenKind::LBrace);
        self.expect(&TokenKind::LBrace);
        let mut decls = Vec::new();
        self.parse_module_decls(&mut decls, false);
        let end = self.expect(&TokenKind::RBrace);
        self.opts = saved_opts;
        ModuleDecl {
            attrs,
            is_abstract: mods.abstract_span.is_some() || mods.replaceable_span.is_some(),
            is_replaceable: mods.replaceable_span.is_some(),
            is_replaces,
            name,
            refines,
            decls,
            span: start.merge(end),
        }
    }

    /// `ModuleQualifiedName`
    fn parse_module_name(&mut self) -> Vec<Ident> {
        let mut parts = vec![self.parse_declared_ident()];
        while self.eat(&TokenKind::Dot) {
            parts.push(self.parse_declared_ident());
        }
        parts
    }

    fn parse_import(&mut self, attrs: Vec<Attribute>) -> ImportDecl {
        let start = self.advance().span; // import
        let opened = self.eat(&TokenKind::KwOpened);
        let is_abstract = matches!(self.peek_kind(1), TokenKind::Colon);
        let local_name = (is_abstract || matches!(self.peek_kind(1), TokenKind::Eq)).then(|| {
            let name = self.parse_declared_ident();
            self.advance(); // `:` or `=`
            name
        });
        let target = self.parse_module_name();
        let mut export_sets = Vec::new();
        if self.eat(&TokenKind::Backtick) {
            if self.eat(&TokenKind::LBrace) {
                export_sets.push(self.parse_declared_ident_or_int());
                while self.eat(&TokenKind::Comma) {
                    export_sets.push(self.parse_declared_ident_or_int());
                }
                self.expect(&TokenKind::RBrace);
            } else if starts_ident(self.peek_kind(0)) || is_ident_or_int(self.peek_kind(0)) {
                export_sets.push(self.parse_declared_ident_or_int());
            } else {
                self.invalid("ModuleExportSuffix");
            }
        }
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
        let name = is_ident_or_int(self.peek_kind(0)).then(|| self.parse_declared_ident_or_int());
        if let Some(name) = &name
            && matches!(name.name.as_str(), "least" | "greatest")
            && self.at(&TokenKind::KwPredicate)
            && !self.current().after_newline
        {
            self.warn(
                name.span,
                format!(
                    "the {} token is the identifier for the export set, not an adjective for an extreme predicate",
                    name.name
                ),
            );
        }
        let is_refining = self.eat(&TokenKind::Ellipsis);
        let mut extends = Vec::new();
        let mut provides = Vec::new();
        let mut reveals = Vec::new();
        loop {
            if self.eat(&TokenKind::KwExtends) {
                extends.push(self.parse_declared_ident_or_int());
                while self.eat_export_comma() {
                    extends.push(self.parse_declared_ident_or_int());
                }
            } else if self.eat(&TokenKind::KwProvides) {
                self.parse_export_items(&mut provides);
            } else if self.eat(&TokenKind::KwReveals) {
                self.parse_export_items(&mut reveals);
            } else {
                break;
            }
            if self.at(&TokenKind::Comma) {
                let sp = self.advance().span;
                self.sem_err(
                    sp,
                    "no comma is allowed between provides and reveals and extends clauses in an export declaration",
                );
            }
        }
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

    /// Eat a `,` that separates two items, not one in front of the next export clause.
    fn eat_export_comma(&mut self) -> bool {
        !matches!(
            self.peek_kind(1),
            TokenKind::KwProvides | TokenKind::KwReveals | TokenKind::KwExtends
        ) && self.eat(&TokenKind::Comma)
    }

    fn parse_export_items(&mut self, items: &mut Vec<ExportItem>) {
        if self.at(&TokenKind::Star) {
            let span = self.advance().span;
            items.push(ExportItem {
                path: Vec::new(),
                all_members: true,
                span,
            });
            return;
        }
        if !starts_ident(self.peek_kind(0)) && !is_ident_or_int(self.peek_kind(0)) {
            self.invalid("ModuleExport");
            return;
        }
        loop {
            let start = self.la_span();
            let mut path = vec![self.parse_ident_or_int()];
            if self.eat(&TokenKind::Dot) {
                path.push(self.parse_ident_or_int());
            }
            items.push(ExportItem {
                path,
                all_members: false,
                span: start.merge(self.prev_span()),
            });
            if !self.eat_export_comma() {
                return;
            }
        }
    }

    fn parse_datatype(&mut self, mut attrs: Vec<Attribute>) -> DatatypeDecl {
        let is_codatatype = self.at(&TokenKind::KwCodatatype);
        let start = self.advance().span;
        attrs.extend(self.parse_attributes());
        let name = self.parse_declared_ident();
        let type_params = self.parse_type_params(true);
        let extends = self.parse_extends(Some(if is_codatatype {
            "codatatype"
        } else {
            "datatype"
        }));
        let mut ctors = Vec::new();
        let mut is_refining = false;
        if self.eat(&TokenKind::Eq) {
            if self.at(&TokenKind::Ellipsis) {
                let sp = self.advance().span;
                self.sem_err(
                    sp,
                    "in refining a datatype, the '...' replaces the '=' token and everything up to a left brace starting the declaration of the body; only members of the body may be changed in a datatype refinement",
                );
            }
            self.eat(&TokenKind::Pipe);
            ctors.push(self.parse_datatype_ctor());
            while self.eat(&TokenKind::Pipe) {
                ctors.push(self.parse_datatype_ctor());
            }
        } else if self.eat(&TokenKind::Ellipsis) {
            is_refining = true;
        } else {
            self.invalid("DatatypeDecl");
        }
        let members = self.parse_optional_members();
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

    fn parse_datatype_ctor(&mut self) -> DatatypeCtor {
        let is_ghost = self.eat(&TokenKind::KwGhost);
        let attrs = self.parse_attributes();
        let name = self.parse_declared_ident_or_int();
        let params = if self.at(&TokenKind::LParen) {
            self.parse_ctor_formals()
        } else {
            Vec::new()
        };
        let span = name.span.merge(self.prev_span());
        DatatypeCtor {
            attrs,
            is_ghost,
            name,
            params,
            span,
        }
    }

    fn parse_class(&mut self, mut attrs: Vec<Attribute>) -> ClassDecl {
        let start = self.advance().span;
        attrs.extend(self.parse_attributes());
        let name = self.parse_declared_ident();
        let type_params = self.parse_type_params(true);
        let (is_refining, extends) = self.parse_extends_or_ellipsis();
        self.sync("ClassDecl", |k| *k == TokenKind::LBrace);
        let members = self.parse_members(MemberContext::Class);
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
        let name = self.parse_declared_ident();
        let type_params = self.parse_type_params(true);
        let (is_refining, extends) = self.parse_extends_or_ellipsis();
        let members = self.parse_members(MemberContext::Class);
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

    /// `[ extends T, ... | "..." ]`; the ellipsis marks a refinement.
    fn parse_extends_or_ellipsis(&mut self) -> (bool, Vec<TypeExpr>) {
        if self.eat(&TokenKind::Ellipsis) {
            (true, Vec::new())
        } else {
            (false, self.parse_extends(None))
        }
    }

    fn parse_optional_members(&mut self) -> Vec<TopDecl> {
        if self.at(&TokenKind::LBrace) {
            self.parse_members(MemberContext::Type)
        } else {
            Vec::new()
        }
    }

    /// `[ extends T, ... ]`; `gated` names a kind of type that needs `--general-traits`.
    fn parse_extends(&mut self, gated: Option<&str>) -> Vec<TypeExpr> {
        let mut out = Vec::new();
        if !self.at(&TokenKind::KwExtends) {
            return out;
        }
        let sp = self.advance().span;
        if let Some(kind) = gated {
            if kind == "newtype" && self.opts.general_traits != GeneralTraits::Full {
                self.sem_err(
                    sp,
                    "newtype extending traits is not fully supported (specifically, compilation of such types is not supported); to use them for verification only, use --general-traits=full",
                );
            } else if self.opts.general_traits == GeneralTraits::Legacy {
                self.sem_err(
                    sp,
                    format!(
                        "{kind} extending traits is not yet enabled by default; use --general-traits=datatype to enable it"
                    ),
                );
            }
        }
        out.push(self.parse_type());
        while self.eat(&TokenKind::Comma) {
            out.push(self.parse_type());
        }
        out
    }

    fn parse_members(&mut self, ctx: MemberContext) -> Vec<TopDecl> {
        self.expect(&TokenKind::LBrace);
        let mut members = Vec::new();
        while starts_member(self.peek_kind(0)) {
            let attrs = self.parse_at_attributes();
            let mods = self.parse_decl_modifiers();
            members.extend(self.parse_member(attrs, mods, ctx));
        }
        self.expect(&TokenKind::RBrace);
        members
    }

    fn at_ident_colon_or_bar(&self) -> bool {
        is_ident_like(self.peek_kind(0))
            && matches!(self.peek_kind(1), TokenKind::Colon | TokenKind::Pipe)
    }

    fn parse_type_decl(&mut self, mut attrs: Vec<Attribute>, mut mods: DeclModifiers) -> TypeDecl {
        let start = self.advance().span; // type
        attrs.extend(self.parse_attributes());
        let name = self.parse_declared_ident();
        let characteristics = self.parse_type_characteristics();
        let type_params = self.parse_type_params(true);
        let mut is_refining = false;
        let mut extends = Vec::new();
        let mut rhs = None;
        let mut members = Vec::new();
        let mut kind = "abstract type";
        if self.eat(&TokenKind::Eq) {
            if self.at_ident_colon_or_bar() {
                let binder = self.parse_declared_ident();
                let base = self.eat(&TokenKind::Colon).then(|| self.parse_type());
                self.expect(&TokenKind::Pipe);
                let constraint = Box::new(self.parse_expr_with(false, true));
                let witness = Box::new(self.parse_optional_witness());
                rhs = Some(TypeSynonymRhs::Subset {
                    binder,
                    base,
                    constraint,
                    witness,
                });
                kind = "subset type";
            } else if self.at_type() {
                rhs = Some(TypeSynonymRhs::Synonym(self.parse_type()));
                kind = "type synonym";
            } else {
                self.invalid("SynonymTypeDecl");
            }
        } else {
            if self.eat(&TokenKind::Ellipsis) {
                is_refining = true;
            } else {
                extends = self.parse_extends(Some("abstract type"));
            }
            members = self.parse_optional_members();
        }
        self.check_decl_modifiers(&mut mods, kind, Allowed::NONE);
        let end = self.prev_span();
        TypeDecl {
            attrs,
            is_opaque: false,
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
        let name = self.parse_declared_ident();
        let type_params = self.parse_type_params(true);
        let extends = self.parse_extends(Some("newtype"));
        let mut is_refining = false;
        let mut base = None;
        let mut constraint_binder = None;
        let mut constraint = None;
        let mut witness = None;
        let mut members = Vec::new();
        if self.eat(&TokenKind::Eq) {
            if self.at(&TokenKind::Ellipsis) {
                let sp = self.advance().span;
                self.sem_err(
                    sp,
                    "in refining a newtype, the '...' replaces the '=' token and everything up to the left brace starting the declaration of the newtype body (if any); a newtype refinement may not change the base type of the newtype",
                );
            }
            let is_constrained = self.at_ident_colon_or_bar();
            if is_constrained {
                constraint_binder = Some(self.parse_declared_ident());
                base = self.eat(&TokenKind::Colon).then(|| self.parse_type());
                self.expect(&TokenKind::Pipe);
                constraint = Some(self.parse_expr_with(false, true));
            } else if self.at_type() {
                base = Some(self.parse_type());
            }
            if is_constrained || base.is_some() {
                witness = self.parse_optional_witness();
                members = self.parse_optional_members();
            } else {
                self.invalid("NewtypeDecl");
            }
        } else if self.eat(&TokenKind::Ellipsis) {
            is_refining = true;
            members = self.parse_optional_members();
        } else {
            self.invalid("NewtypeDecl");
        }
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
            self.at(&TokenKind::KwGhost) && matches!(self.peek_kind(1), TokenKind::KwWitness);
        if is_ghost {
            self.advance();
        }
        if !self.eat(&TokenKind::KwWitness) {
            return None;
        }
        if !is_ghost && self.eat(&TokenKind::Star) {
            return Some(Witness::Star);
        }
        if !is_ghost && !self.at_expr() {
            self.invalid("WitnessClause");
        }
        Some(Witness::Expr {
            is_ghost,
            expr: self.parse_expr_with(false, true),
        })
    }

    fn parse_const(
        &mut self,
        mut attrs: Vec<Attribute>,
        mut mods: DeclModifiers,
    ) -> Option<ConstDecl> {
        let allowed = Allowed {
            ghost: true,
            is_static: true,
            opaque: true,
            ..Allowed::NONE
        };
        self.check_decl_modifiers(&mut mods, "field", allowed);
        let start = self.advance().span; // const
        attrs.extend(self.parse_attributes());
        if !is_ident_or_int(self.peek_kind(0)) {
            let sp = self.la_span();
            self.sem_err(
                sp,
                "expected an identifier after 'const' and any attributes",
            );
            return None;
        }
        let name = self.parse_declared_ident_or_int();
        let ty = self.eat(&TokenKind::Colon).then(|| self.parse_type());
        self.eat(&TokenKind::Ellipsis);
        let init = if self.at(&TokenKind::ColonEq) || self.at(&TokenKind::Eq) {
            let op = self.advance();
            if op.kind == TokenKind::Eq {
                self.sem_err(
                    op.span,
                    "a const field should be initialized using ':=', not '='",
                );
            }
            Some(self.parse_expr_with(false, true))
        } else {
            None
        };
        if init.is_none() && ty.is_none() {
            self.sem_err(
                name.span,
                "a const declaration must have a type or a RHS value",
            );
        }
        let end = self.prev_span();
        self.eat_old_semi();
        Some(ConstDecl {
            attrs,
            is_static: mods.static_span.is_some(),
            is_ghost: mods.ghost_span.is_some(),
            is_opaque: mods.opaque_span.is_some(),
            name,
            ty,
            init,
            span: start.merge(end),
        })
    }

    fn parse_field(&mut self, mut attrs: Vec<Attribute>, mut mods: DeclModifiers) -> FieldDecl {
        let allowed = Allowed {
            ghost: true,
            ..Allowed::NONE
        };
        self.check_decl_modifiers(&mut mods, "field", allowed);
        let start = self.advance().span; // var
        attrs.extend(self.parse_attributes());
        let mut names = vec![self.parse_field_name_and_type()];
        while self.eat(&TokenKind::Comma) {
            names.push(self.parse_field_name_and_type());
        }
        let end = self.prev_span();
        self.eat_old_semi();
        FieldDecl {
            attrs,
            is_ghost: mods.ghost_span.is_some(),
            names,
            span: start.merge(end),
        }
    }

    fn parse_field_name_and_type(&mut self) -> (Ident, Option<TypeExpr>) {
        let name = self.parse_declared_ident_or_int();
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type())
        } else if !self.at_eof()
            && !starts_top_decl(self.peek_kind(0))
            && !matches!(
                self.peek_kind(0),
                TokenKind::Comma
                    | TokenKind::ColonEq
                    | TokenKind::Semi
                    | TokenKind::Eq
                    | TokenKind::RBrace
            )
        {
            self.invalid("FIdentType");
            None
        } else {
            let sp = self.prev_span();
            self.sem_err(sp, "a mutable field must be declared with a type");
            None
        };
        if self.at(&TokenKind::ColonEq) || self.at(&TokenKind::Eq) {
            let op = self.advance().span;
            self.parse_expr_with(true, true);
            self.sem_err(
                op.merge(self.prev_span()),
                "a mutable field may not have an initializer",
            );
        }
        (name, ty)
    }

    fn parse_function_head(&mut self) -> FunctionHead {
        let first = self.advance();
        let (fixity, keyword) = match first.kind {
            TokenKind::KwTwostate => (FunctionFixity::Twostate, self.advance()),
            TokenKind::KwCopredicate => {
                self.deprecated(
                    first.span,
                    "the old keyword 'copredicate' has been renamed to the keyword phrase 'greatest predicate'",
                );
                (FunctionFixity::Greatest, first)
            }
            TokenKind::KwLeast | TokenKind::KwInductive | TokenKind::KwGreatest => {
                if first.kind == TokenKind::KwInductive {
                    self.deprecated(
                        first.span,
                        "the old keyword phrase 'inductive predicate' has been renamed to 'least predicate'",
                    );
                }
                let fixity = if first.kind == TokenKind::KwGreatest {
                    FunctionFixity::Greatest
                } else {
                    FunctionFixity::Least
                };
                let keyword = self.current().clone();
                self.expect(&TokenKind::KwPredicate);
                (fixity, keyword)
            }
            _ => (FunctionFixity::Plain, first),
        };
        let is_extreme = fixity.is_extreme();
        let method_tok =
            (!is_extreme && self.at(&TokenKind::KwMethod)).then(|| self.advance().span);
        FunctionHead {
            fixity,
            is_predicate: !is_extreme && keyword.kind == TokenKind::KwPredicate,
            keyword: keyword.span,
            method_tok,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn parse_function(
        &mut self,
        mut attrs: Vec<Attribute>,
        mut mods: DeclModifiers,
    ) -> FunctionDecl {
        let mut head = self.parse_function_head();
        let is_extreme = head.fixity.is_extreme();
        attrs.extend(self.parse_attributes());
        let kind = match (head.fixity, head.is_predicate, head.method_tok.is_some()) {
            (FunctionFixity::Twostate, true, _) => FunctionKind::TwostatePredicate,
            (FunctionFixity::Twostate, false, _) => FunctionKind::TwostateFunction,
            (FunctionFixity::Least, _, _) => FunctionKind::LeastPredicate,
            (FunctionFixity::Greatest, _, _) => FunctionKind::GreatestPredicate,
            (FunctionFixity::Plain, true, true) => FunctionKind::PredicateMethod,
            (FunctionFixity::Plain, true, false) => FunctionKind::Predicate,
            (FunctionFixity::Plain, false, true) => FunctionKind::FunctionMethod,
            (FunctionFixity::Plain, false, false) => FunctionKind::Function,
        };
        let name = self.parse_declared_ident_or_int();
        let mut type_params = Vec::new();
        let mut k_type = None;
        let mut params = Vec::new();
        let mut ghost_formals = Vec::new();
        let mut result = (None, None);
        let is_refining = self.eat(&TokenKind::Ellipsis);
        let is_function = !is_extreme && !head.is_predicate;
        if !is_refining {
            let has_signature = matches!(self.peek_kind(0), TokenKind::Lt | TokenKind::LParen)
                || (!is_function && self.at(&TokenKind::LBracket));
            if has_signature {
                type_params = self.parse_type_params(false);
                if !is_function && self.at(&TokenKind::LBracket) {
                    let (ty, span) = self.parse_k_type();
                    k_type = ty;
                    if !is_extreme {
                        self.sem_err(
                            span,
                            "a formal [ ] declaration is only allowed for least and greatest predicates",
                        );
                    }
                }
                let ctx = FormalsContext {
                    incoming: true,
                    ghost: !is_extreme,
                    new: head.fixity == FunctionFixity::Twostate,
                    older: !is_extreme,
                };
                (params, ghost_formals) = self.parse_formals(ctx);
                if is_function {
                    self.expect(&TokenKind::Colon);
                    result = self.parse_function_result();
                } else if self.eat(&TokenKind::Colon) {
                    result = self.parse_predicate_result(head.fixity);
                }
            } else {
                self.invalid("FunctionDecl");
            }
        }
        let specs = self.parse_spec_clauses(if is_extreme {
            SpecContext::ExtremePredicate
        } else {
            SpecContext::Function
        });
        let mut body = None;
        let mut by_method = None;
        let mut by_span = None;
        if self.eat(&TokenKind::LBrace) {
            body = Some(self.parse_expr_with(true, true));
            self.expect(&TokenKind::RBrace);
            if self.at(&TokenKind::KwBy) {
                let by_tok = self.advance().span;
                self.expect(&TokenKind::KwMethod);
                by_method = Some(self.parse_block_stmt());
                by_span = Some(by_tok.merge(self.prev_span()));
            }
        }
        self.check_function(&mut head, &mut mods, &name, by_span, &ghost_formals);
        let end = self.prev_span();
        FunctionDecl {
            attrs,
            is_static: mods.static_span.is_some(),
            is_ghost: mods.ghost_span.is_some(),
            is_opaque: mods.opaque_span.is_some(),
            is_refining,
            kind,
            name,
            type_params,
            params,
            return_name: result.0,
            return_type: result.1,
            k_type,
            specs,
            body,
            by_method,
            span: head.keyword.merge(end),
        }
    }

    /// The checks of Dafny's `FunctionDecl` production, which run after the body was parsed.
    fn check_function(
        &mut self,
        head: &mut FunctionHead,
        mods: &mut DeclModifiers,
        name: &Ident,
        by_method: Option<Span>,
        ghost_formals: &[Span],
    ) {
        let is_plain = head.fixity == FunctionFixity::Plain;
        let mut what = if head.is_predicate {
            "predicate"
        } else {
            "function"
        };
        let mut allowed = Allowed::GHOST_FUNCTION;
        if let Some(by_span) = by_method {
            if head.fixity == FunctionFixity::Twostate {
                self.sem_err(
                    by_span,
                    format!("a 'by method' implementation is not allowed on a twostate {what}"),
                );
                head.method_tok = None;
            } else if head.fixity.is_extreme() {
                what = "predicate";
                self.sem_err(
                    by_span,
                    "a 'by method' implementation is not allowed on an extreme predicate",
                );
            }
            if let Some(sp) = head.method_tok.take() {
                self.sem_err(
                    sp,
                    format!(
                        "to use a 'by method' implementation with a {what}, declare '{}' using '{what}', not '{what} method'",
                        name.name
                    ),
                );
            }
            self.check_decl_modifiers(mods, &format!("{what}-by-method"), allowed);
        } else if !is_plain {
            let adjective = head.fixity.adjective();
            if let Some(sp) = head.method_tok.take() {
                self.sem_err(
                    sp,
                    format!(
                        "a {adjective} {what} is supported only as ghost, not as a compiled {what}"
                    ),
                );
            }
            self.check_decl_modifiers(mods, &format!("{adjective} {what}"), allowed);
        } else {
            self.check_function_method_syntax(head, mods, what);
            let is_ghost_by_default = match self.opts.function_syntax {
                FunctionSyntax::V3 => true,
                FunctionSyntax::ExperimentalPredicateAlwaysGhost => head.is_predicate,
                _ => false,
            };
            if !is_ghost_by_default {
                allowed.already_ghost = false;
                allowed.ghost = true;
            }
            self.check_decl_modifiers(mods, what, allowed);
        }

        let has_ghost = mods.ghost_span.is_some();
        let is_ghost = if !is_plain {
            true
        } else if by_method.is_some() {
            false
        } else {
            match self.opts.function_syntax {
                FunctionSyntax::V3 => head.method_tok.is_none(),
                FunctionSyntax::ExperimentalDefaultGhost => has_ghost || head.method_tok.is_none(),
                FunctionSyntax::ExperimentalPredicateAlwaysGhost => has_ghost || head.is_predicate,
                _ => has_ghost,
            }
        };
        if is_ghost {
            for &sp in ghost_formals {
                self.sem_err(sp, "formal cannot be declared 'ghost' in this context");
            }
        }
    }

    /// Check `function method` and `predicate method` against `--function-syntax`.
    fn check_function_method_syntax(
        &mut self,
        head: &mut FunctionHead,
        mods: &mut DeclModifiers,
        what: &str,
    ) {
        let syntax = self.opts.function_syntax;
        let Some(method_tok) = head.method_tok else {
            if mods.ghost_span.is_none() && syntax == FunctionSyntax::Migration3To4 {
                self.sem_err(
                    head.keyword,
                    format!(
                        "a {what} must be declared as either 'ghost {what}' or '{what} method' when using --function-syntax:migration3to4"
                    ),
                );
            }
            return;
        };
        let phrase = head.keyword.merge(method_tok);
        if head.is_predicate && syntax == FunctionSyntax::ExperimentalPredicateAlwaysGhost {
            self.sem_err(
                method_tok,
                format!("a {what} is always ghost and is declared with '{what}'"),
            );
            mods.ghost_span = None; // don't report errors about 'ghost', too
        } else if matches!(
            syntax,
            FunctionSyntax::V4 | FunctionSyntax::ExperimentalPredicateAlwaysGhost
        ) {
            self.sem_err(
                phrase,
                format!(
                    "the phrase '{what} method' is not allowed when using --function-syntax:4; to declare a compiled {what}, use just '{what}'"
                ),
            );
        } else if mods.ghost_span.is_some() && syntax != FunctionSyntax::V3 {
            self.sem_err(
                phrase,
                format!("there is no such thing as a 'ghost {what} method'"),
            );
        } else {
            return;
        }
        head.method_tok = None;
    }

    /// `"(" Ident ":" Type ")" | Type`, after the colon of a function.
    fn parse_function_result(&mut self) -> (Option<Ident>, Option<TypeExpr>) {
        if self.at_paren_idents_colon() {
            let (name, ty) = self.parse_named_result();
            (Some(name), Some(ty))
        } else if self.at_type() {
            (None, Some(self.parse_type()))
        } else {
            self.invalid("FunctionDecl");
            (None, None)
        }
    }

    /// `PredicateResult`, after its colon: only the named form is legal.
    fn parse_predicate_result(
        &mut self,
        fixity: FunctionFixity,
    ) -> (Option<Ident>, Option<TypeExpr>) {
        let what = match fixity {
            FunctionFixity::Least => "least predicate",
            FunctionFixity::Greatest => "greatest predicate",
            FunctionFixity::Plain | FunctionFixity::Twostate => "predicate",
        };
        if self.at_paren_idents_colon() {
            let (name, ty) = self.parse_named_result();
            if !matches!(&ty, TypeExpr::Primitive(s, _) if s == "bool") {
                self.sem_err(
                    type_span(&ty),
                    format!(
                        "{what} return type should be bool, got {}",
                        type_to_string(&ty)
                    ),
                );
            }
            return (Some(name), Some(ty));
        }
        if !self.at_type() {
            self.invalid("PredicateResult");
            return (None, None);
        }
        let ty = self.parse_type();
        self.sem_err(
            type_span(&ty),
            format!(
                "{what}s do not have an explicitly declared return type; it is always bool. Unless you want to name the result: ': (result: bool)'"
            ),
        );
        (None, Some(ty))
    }

    fn at_paren_idents_colon(&self) -> bool {
        let mut i = 1;
        while is_ident_like(self.peek_kind(i)) || matches!(self.peek_kind(i), TokenKind::KwGhost) {
            i += 1;
        }
        self.at(&TokenKind::LParen) && i > 1 && matches!(self.peek_kind(i), TokenKind::Colon)
    }

    fn parse_named_result(&mut self) -> (Ident, TypeExpr) {
        self.advance(); // (
        self.parse_attributes();
        self.parse_formal_modifiers(FormalsContext {
            incoming: false,
            ghost: false,
            new: false,
            older: false,
        });
        let name = self.parse_declared_ident();
        self.expect(&TokenKind::Colon);
        let ty = self.parse_type();
        self.expect(&TokenKind::RParen);
        (name, ty)
    }

    fn parse_method_kind(&mut self, allow_constructor: bool) -> (MethodKind, Span) {
        let first = self.advance();
        let kind = match first.kind {
            TokenKind::KwConstructor if allow_constructor => MethodKind::Constructor,
            TokenKind::KwConstructor => {
                self.sem_err(first.span, "constructors are allowed only in classes");
                // The caller treats it as a nameless method, but with this caption.
                MethodKind::Constructor
            }
            TokenKind::KwLemma => MethodKind::Lemma,
            TokenKind::KwColemma => {
                self.deprecated(
                    first.span,
                    "the old keyword 'colemma' has been renamed to the keyword phrase 'greatest lemma'",
                );
                MethodKind::GreatestLemma
            }
            TokenKind::KwLeast | TokenKind::KwInductive => {
                if first.kind == TokenKind::KwInductive {
                    self.deprecated(
                        first.span,
                        "the old keyword phrase 'inductive lemma' has been renamed to 'least lemma'",
                    );
                }
                MethodKind::LeastLemma
            }
            TokenKind::KwGreatest => MethodKind::GreatestLemma,
            TokenKind::KwTwostate => MethodKind::TwostateLemma,
            _ => MethodKind::Method,
        };
        let is_two_word = matches!(
            first.kind,
            TokenKind::KwLeast
                | TokenKind::KwInductive
                | TokenKind::KwGreatest
                | TokenKind::KwTwostate
        );
        let keyword = if is_two_word {
            self.expect(&TokenKind::KwLemma)
        } else {
            first.span
        };
        (kind, keyword)
    }

    #[allow(clippy::too_many_lines)]
    fn parse_method(
        &mut self,
        mut attrs: Vec<Attribute>,
        mut mods: DeclModifiers,
        allow_constructor: bool,
    ) -> MethodDecl {
        let (kind, start) = self.parse_method_kind(allow_constructor);
        let (caption, allowed) = match kind {
            MethodKind::Method => (
                "method",
                Allowed {
                    ghost: true,
                    is_static: true,
                    ..Allowed::NONE
                },
            ),
            MethodKind::Constructor => (
                "constructor",
                Allowed {
                    ghost: true,
                    ..Allowed::NONE
                },
            ),
            MethodKind::Lemma => ("lemma", Allowed::LEMMA),
            MethodKind::LeastLemma => ("least lemma", Allowed::LEMMA),
            MethodKind::GreatestLemma => ("greatest lemma", Allowed::LEMMA),
            MethodKind::TwostateLemma => ("two-state lemma", Allowed::LEMMA),
        };
        self.check_decl_modifiers(&mut mods, caption, allowed);
        let is_constructor = kind == MethodKind::Constructor && allow_constructor;
        attrs.extend(self.parse_attributes());
        let has_name =
            starts_ident(self.peek_kind(0)) || matches!(self.peek_kind(0), TokenKind::IntLit(_));
        let name = if has_name {
            Some(self.parse_declared_ident_or_int())
        } else {
            if !is_constructor {
                let sp = self.la_span();
                self.sem_err(sp, "a method must be given a name (expecting identifier)");
            }
            None
        };
        let mut type_params = Vec::new();
        let mut k_type = None;
        let mut params = Vec::new();
        let mut returns = Vec::new();
        let is_refining = self.eat(&TokenKind::Ellipsis);
        if is_refining {
        } else if matches!(
            self.peek_kind(0),
            TokenKind::Lt | TokenKind::LBracket | TokenKind::LParen
        ) {
            type_params = self.parse_type_params(false);
            if self.at(&TokenKind::LBracket) {
                let (ty, span) = self.parse_k_type();
                k_type = ty;
                if !matches!(kind, MethodKind::LeastLemma | MethodKind::GreatestLemma) {
                    self.sem_err(
                        span,
                        "type of _k can only be specified for least and greatest lemmas",
                    );
                }
            }
            let is_compilable =
                (kind == MethodKind::Method || is_constructor) && mods.ghost_span.is_none();
            let ctx = FormalsContext {
                incoming: true,
                ghost: is_compilable,
                new: kind == MethodKind::TwostateLemma,
                older: false,
            };
            params = self.parse_formals(ctx).0;
            if self.at(&TokenKind::KwReturns) {
                let returns_tok = self.advance().span;
                let ctx = FormalsContext {
                    incoming: false,
                    new: false,
                    ..ctx
                };
                returns = self.parse_formals(ctx).0;
                if is_constructor {
                    self.sem_err(
                        returns_tok.merge(self.prev_span()),
                        "constructors cannot have out-parameters",
                    );
                }
            }
        } else {
            self.invalid("MethodDecl");
        }
        let is_lemma = !matches!(kind, MethodKind::Method | MethodKind::Constructor);
        let specs = self.parse_spec_clauses(SpecContext::Method {
            is_ghost: is_lemma || mods.ghost_span.is_some(),
            is_constructor,
        });
        let body = self.at(&TokenKind::LBrace).then(|| {
            if is_constructor {
                self.parse_divided_block_stmt()
            } else {
                self.parse_block_stmt()
            }
        });
        let end = self.prev_span();
        MethodDecl {
            attrs,
            is_static: mods.static_span.is_some(),
            is_ghost: mods.ghost_span.is_some(),
            is_opaque: false,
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
        let name = self.parse_declared_ident();
        let mut type_params = Vec::new();
        let mut params = Vec::new();
        let mut yields = Vec::new();
        let is_refining = self.eat(&TokenKind::Ellipsis);
        if is_refining {
        } else if matches!(self.peek_kind(0), TokenKind::Lt | TokenKind::LParen) {
            type_params = self.parse_type_params(true);
            let ctx = FormalsContext {
                incoming: true,
                ghost: true,
                new: false,
                older: false,
            };
            params = self.parse_formals(ctx).0;
            if self.at(&TokenKind::KwYields) || self.at(&TokenKind::KwReturns) {
                let tok = self.advance();
                if tok.kind == TokenKind::KwReturns {
                    self.sem_err(
                        tok.span,
                        "iterators don't have a 'returns' clause; did you mean 'yields'?",
                    );
                }
                yields = self
                    .parse_formals(FormalsContext {
                        incoming: false,
                        ..ctx
                    })
                    .0;
            }
        } else {
            self.invalid("IteratorDecl");
        }
        let specs = self.parse_spec_clauses(SpecContext::Iterator);
        let body = self.parse_optional_block();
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

    /// `"[" ( "nat" | "ORDINAL" ) "]"`
    fn parse_k_type(&mut self) -> (Option<TypeExpr>, Span) {
        let start = self.advance().span; // [
        let ty = if matches!(self.peek_kind(0), TokenKind::KwNat | TokenKind::KwOrdinal) {
            Some(self.parse_type())
        } else {
            self.invalid("KType");
            None
        };
        let end = self.expect(&TokenKind::RBracket);
        (ty, start.merge(end))
    }

    /// Parse the modifiers of a formal and return the `ghost` token.
    fn parse_formal_modifiers(&mut self, ctx: FormalsContext) -> FormalModifiers {
        let mut mods = FormalModifiers::default();
        loop {
            let (name, is_allowed) = match self.peek_kind(0) {
                TokenKind::KwGhost => ("ghost", ctx.ghost),
                TokenKind::KwNew => ("new", ctx.new),
                TokenKind::KwNameonly => ("nameonly", ctx.incoming),
                TokenKind::Ident(s)
                    if s == "older" && !matches!(self.peek_kind(1), TokenKind::Colon) =>
                {
                    ("older", ctx.older)
                }
                _ => return mods,
            };
            let sp = self.advance().span;
            if !is_allowed {
                self.sem_err(
                    sp,
                    format!("formal cannot be declared '{name}' in this context"),
                );
                continue;
            }
            match name {
                "ghost" => mods.ghost_span = mods.ghost_span.or(Some(sp)),
                "new" => mods.is_new = true,
                "older" => mods.is_older = true,
                _ => {}
            }
        }
    }

    /// `Formals`; also returns the `ghost` token of each ghost formal.
    fn parse_formals(&mut self, ctx: FormalsContext) -> (Vec<Param>, Vec<Span>) {
        self.expect(&TokenKind::LParen);
        let mut params = Vec::new();
        let mut ghosts = Vec::new();
        let kind = self.peek_kind(0);
        if starts_ident(kind)
            || matches!(
                kind,
                TokenKind::LBraceColon
                    | TokenKind::KwGhost
                    | TokenKind::KwNew
                    | TokenKind::KwNameonly
            )
        {
            params.push(self.parse_formal(ctx, &mut ghosts));
            while self.eat(&TokenKind::Comma) {
                params.push(self.parse_formal(ctx, &mut ghosts));
            }
        }
        self.expect(&TokenKind::RParen);
        (params, ghosts)
    }

    fn parse_formal(&mut self, ctx: FormalsContext, ghosts: &mut Vec<Span>) -> Param {
        let start = self.la_span();
        let attrs = self.parse_attributes();
        let mods = self.parse_formal_modifiers(ctx);
        ghosts.extend(mods.ghost_span);
        let name = self.parse_declared_ident();
        self.expect(&TokenKind::Colon);
        let ty = self.parse_type();
        let default = if self.at(&TokenKind::ColonEq) {
            let op = self.advance().span;
            let value = self.parse_expr_with(true, true);
            if !ctx.incoming {
                self.sem_err(
                    op.merge(self.prev_span()),
                    "out-parameters cannot have default-value expressions",
                );
            }
            Some(value)
        } else {
            None
        };
        Param {
            attrs,
            is_ghost: mods.ghost_span.is_some(),
            is_new: mods.is_new,
            is_older: mods.is_older,
            name: Some(name),
            ty: Some(ty),
            default,
            span: start.merge(self.prev_span()),
        }
    }

    /// `FormalsOptionalIds`: the formals of a datatype constructor, whose names are optional.
    fn parse_ctor_formals(&mut self) -> Vec<Param> {
        self.advance(); // (
        let mut params = Vec::new();
        let kind = self.peek_kind(0);
        if self.at_type()
            || matches!(
                kind,
                TokenKind::LBraceColon
                    | TokenKind::KwGhost
                    | TokenKind::KwNameonly
                    | TokenKind::IntLit(_)
            )
        {
            params.push(self.parse_ctor_formal());
            while self.eat(&TokenKind::Comma) {
                params.push(self.parse_ctor_formal());
            }
        }
        self.expect(&TokenKind::RParen);
        params
    }

    fn parse_ctor_formal(&mut self) -> Param {
        let start = self.la_span();
        let attrs = self.parse_attributes();
        let mut is_ghost = false;
        let mut nameonly_tok = None;
        loop {
            if self.eat(&TokenKind::KwGhost) {
                is_ghost = true;
            } else if self.at(&TokenKind::KwNameonly) {
                nameonly_tok = Some(self.advance().span);
            } else {
                break;
            }
        }
        let mut name = None;
        let mut ty = None;
        let mut default = None;
        let has_type = if matches!(self.peek_kind(0), TokenKind::IntLit(_)) {
            name = Some(self.parse_ident_or_int());
            self.expect(&TokenKind::Colon);
            true
        } else if self.at_type() {
            let first = self.parse_type();
            let is_named = self.eat(&TokenKind::Colon);
            if is_named {
                name = formal_name_of(&first);
                if name.is_none() {
                    self.sem_err(
                        type_span(&first),
                        "invalid formal-parameter name in datatype constructor",
                    );
                }
            } else {
                ty = Some(first);
            }
            is_named
        } else {
            self.invalid("TypeIdentOptional");
            false
        };
        if has_type {
            ty = Some(self.parse_type());
            default = self
                .eat(&TokenKind::ColonEq)
                .then(|| self.parse_expr_with(true, true));
        }
        if let (None, Some(sp)) = (&name, nameonly_tok) {
            self.sem_err(
                sp,
                "use of the 'nameonly' modifier must be accompanied with a parameter name",
            );
        }
        Param {
            attrs,
            is_ghost,
            is_new: false,
            is_older: false,
            name,
            ty,
            default,
            span: start.merge(self.prev_span()),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct FormalModifiers {
    ghost_span: Option<Span>,
    is_new: bool,
    is_older: bool,
}

/// Reinterpret what was parsed as a type as the name of a formal. Dafny accepts every
/// type without arguments that is not a keyword of a built-in type here.
fn formal_name_of(ty: &TypeExpr) -> Option<Ident> {
    match ty {
        TypeExpr::Named { path, args, .. } if args.is_empty() => path.last().cloned(),
        TypeExpr::Primitive(name, span) if matches!(name.as_str(), "nat" | "string" | "object") => {
            Some(Ident {
                name: name.clone(),
                span: *span,
            })
        }
        _ => None,
    }
}
