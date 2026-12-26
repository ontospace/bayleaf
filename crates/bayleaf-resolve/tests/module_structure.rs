//! Which modules get errors, and errors for names of modules and types, compared with Dafny 4.11.0.

use bayleaf_core::{DafnyOptions, GeneralTraits, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

/// The errors with the text of `program` at their position.
fn errors_of(program: &str) -> Vec<(String, String)> {
    errors_with(program, GeneralTraits::Legacy)
}

fn errors_with(program: &str, general_traits: GeneralTraits) -> Vec<(String, String)> {
    let opts = DafnyOptions {
        general_traits,
        ..DafnyOptions::default()
    };
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(program.to_owned()), &opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{program}");
    let Err(diagnostics) = resolve_units(&loaded.units, &opts) else {
        return Vec::new();
    };
    (diagnostics.into_iter())
        .map(|error| {
            let rest = program
                .get(sources.reported(error.span).start as usize..)
                .unwrap_or_default();
            let word = rest.split([' ', ')', ',', ';']).next().unwrap_or_default();
            (word.to_owned(), error.message)
        })
        .collect()
}

fn messages_of(program: &str) -> Vec<String> {
    let errors = errors_of(program).into_iter();
    errors.map(|(_, message)| message).collect()
}

const WRONG: &str = "method W() { var x: int := true; }";

fn not_resolving(module: &str, nested: &str) -> String {
    format!(
        "not resolving module '{module}' because there were errors in resolving its nested module '{nested}'"
    )
}

#[test]
fn a_module_is_not_checked_if_a_module_in_it_has_errors() {
    let wrong = &messages_of(WRONG)[0];
    let default = not_resolving("_module", "A");
    for (outer, message) in [
        (WRONG, Some(&default)),
        ("const c: int", Some(&default)),
        ("type T = int", Some(&default)),
        ("class C { var x: int }", Some(&default)),
        ("datatype D = D(x: int)", Some(&default)),
        ("", None),
        ("type T class C { } trait U { } datatype D = D | E", None),
        ("module B { import A }", None),
    ] {
        let expected: Vec<&String> = std::iter::once(wrong).chain(message).collect();
        let errors = messages_of(&format!("module A {{ {WRONG} }} {outer}"));
        assert_eq!(errors.iter().collect::<Vec<_>>(), expected, "{outer}");
    }
    let nested = format!("module A.B {{ module C {{ {WRONG} }} const k := 3 }} const j := 3");
    let expected = [wrong.clone(), default, not_resolving("B", "C")];
    assert_eq!(messages_of(&nested), expected);
}

#[test]
fn a_module_is_not_checked_if_an_imported_module_has_errors() {
    let wrong = messages_of(WRONG);
    for importing in [
        "module B { import A WRONG }",
        "module B { import opened X = A WRONG }",
        "module B { import A } module C { import B WRONG }",
        "module O { import A module I { WRONG } const k := 3 }",
    ] {
        let importing = importing.replace("WRONG", WRONG);
        let errors = messages_of(&format!("module A {{ {WRONG} }} {importing}"));
        let is_nested = importing.contains("module I");
        // The module `I` in `O` is checked, but not `O`.
        let count = if is_nested { 2 } else { 1 };
        assert_eq!(errors, vec![wrong[0].clone(); count], "{importing}");
    }
    let other = messages_of(&format!("module A {{ {WRONG} }} module B {{ {WRONG} }}"));
    assert_eq!(other.len(), 2);
}

#[test]
fn errors_in_the_structure_of_modules_hide_all_others() {
    let same = "Import declaration uses same name as a module in the same scope: I";
    let abstract_import = "The abstract import named X (using :) may only be used in an abstract or replaceable module declaration";
    for (modules, word, message) in [
        ("module B { import Q }", "Q", "module Q does not exist"),
        (
            "module B { import X = Q.R }",
            "R",
            "module Q does not exist (position 0 in path Q.R)",
        ),
        ("module B { import X : A }", "X", abstract_import),
        ("module B { module I { } import I = A }", "I", same),
        (
            "module B { import A import A }",
            "import",
            "Duplicate name of import: A",
        ),
        ("module B { } module B { }", "B", "Duplicate module name: B"),
    ] {
        let program = format!("module A {{ }} {modules} {WRONG}");
        let expected = [(word.to_owned(), message.to_owned())];
        assert_eq!(errors_of(&program), expected, "{modules}");
    }
    // An unknown module in a known one hides nothing.
    let errors = messages_of(&format!("module A {{ }} module B {{ import A.Z }} {WRONG}"));
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert!(errors.contains(&"module Z does not exist (position 1 in path A.Z)".to_owned()));
}

#[test]
fn only_reference_types_have_a_nullable_type() {
    let decls = "
        module M { class K { } datatype E = E }
        trait Tr { } trait Ob extends object { } class C extends Tr { }
        datatype Dt = Dt newtype Nt = int type Ab type Sy = int ";
    for name in ["C?", "Ob?", "M.K?", "Dt", "Nt", "seq<C?>"] {
        let program = format!("{decls} method P(a: {name}) {{ }}");
        assert_eq!(errors_of(&program), [], "{name}");
    }
    let undeclared = "Type or type parameter is not declared in this scope: ";
    let hint = " (did you forget to qualify a name or declare a module import 'opened'?) (note that names in outer modules are not visible in contained modules)";
    let to_reference = " (if you intended to refer to a possibly null 'Tr', then you must declare that trait with 'extends object' to make it a reference type)";
    for name in ["Dt?", "Nt?", "Ab?", "Sy?", "Zz"] {
        let errors = errors_of(&format!("{decls} method P(a: {name}) {{ }}"));
        let message = format!("{undeclared}{name}{hint}");
        assert_eq!(errors, [(name.to_owned(), message)], "{name}");
    }
    let trait_message = format!("{undeclared}Tr?{hint}{to_reference}");
    let program = format!("{decls} method P(a: Tr?) {{ }}");
    assert_eq!(errors_with(&program, GeneralTraits::Legacy), []);
    let errors = errors_with(&program, GeneralTraits::Datatype);
    assert_eq!(errors, [("Tr?".to_owned(), trait_message)]);
    for (name, word, message) in [
        ("M.E?", "E?", "module 'M' does not declare a type 'E?'"),
        ("M.Z", "Z", "module 'M' does not declare a type 'Z'"),
        (
            "Dt.Z",
            "Z",
            "member 'Z' does not exist in type 'Dt' or cannot be part of type name",
        ),
    ] {
        let errors = errors_of(&format!("{decls} method P(a: {name}) {{ }}"));
        assert_eq!(errors, [(word.to_owned(), message.to_owned())], "{name}");
    }
}

#[test]
fn types_extend_only_traits() {
    for (decl, kind) in [
        ("class C extends K { }", "class"),
        ("trait C extends K { }", "trait"),
    ] {
        let message = format!("a {kind} can only extend traits (found 'K')");
        let errors = errors_of(&format!("class K {{ }} {decl}"));
        assert_eq!(errors, [("K".to_owned(), message)], "{decl}");
    }
}

#[test]
fn an_unknown_type_in_a_declaration_hides_errors_in_bodies() {
    let undeclared = "Type or type parameter is not declared in this scope: Q (did you forget to qualify a name or declare a module import 'opened'?) (note that names in outer modules are not visible in contained modules)";
    for declaration in ["method P(t: Q) { }", "class C { var f: Q }"] {
        let errors = messages_of(&format!("{declaration} {WRONG}"));
        assert_eq!(errors, [undeclared], "{declaration}");
        let errors = messages_of(&format!(
            "module A {{ {declaration} }} module B {{ {WRONG} }}"
        ));
        assert_eq!(errors.len(), 2, "{declaration}: {errors:?}");
    }
}

#[test]
fn a_module_sees_only_its_own_names_and_imports() {
    let used = |module: &str| {
        let using = "module N { import V method P() { var x := V.c; } }";
        errors_of(&format!("module W {{ const c := 3 }} {module} {using}"))
    };
    let unresolved = |name: &str| [(name.to_owned(), format!("unresolved identifier: {name}"))];
    assert_eq!(used("module V { const c := 3 }"), []);
    // The names of opened imports are not visible from other modules.
    assert_eq!(used("module V { import opened W }"), unresolved("c"));
    let program = "module A { const c := 3 } module B { method P() { var x := A.c; } }";
    assert_eq!(messages_of(program), ["unresolved identifier: A"]);
    let program = "const c := 3 module B { method P() { var x := c; } }";
    assert_eq!(errors_of(program).first(), unresolved("c").first());
}

#[test]
fn a_refining_module_sees_the_nested_modules_of_its_base() {
    let refining = |body: &str| {
        let base = "module A { module I { const g := 3 } }";
        errors_of(&format!("{base} module Z refines A {{ {body} }}"))
    };
    assert_eq!(refining("method M() { assert I.g == 3; }"), []);
    let error = ("I".to_owned(), "module I does not exist".to_owned());
    assert_eq!(refining("import B = I"), [error]);
}

#[test]
fn a_constructor_without_qualification_must_be_unique() {
    let datatypes = "datatype A = W datatype B = W";
    let error = |place: &str| {
        let message = format!(
            "the name 'W' denotes a datatype constructor{place}, but does not do so uniquely; add an explicit qualification (for example, 'A.W')"
        );
        [("W".to_owned(), message)]
    };
    let body = |value: &str| format!("method M() {{ var x := {value}; }}");
    assert_eq!(errors_of(&format!("{datatypes} {}", body("W"))), error(""));
    assert_eq!(errors_of(&format!("{datatypes} {}", body("B.W"))), []);
    // A member of the module comes before the constructors, and it is the last after a qualification.
    let program = format!("{datatypes} const W := 3 {}", body("W + 1"));
    assert_eq!(errors_of(&program), []);
    let program = format!(
        "module Q {{ {datatypes} }} module R {{ import Q {} }}",
        body("Q.W")
    );
    assert_eq!(errors_of(&program), error(" in module Q"));
    // The name of an opened import does not hide a constructor.
    let program = "module W { datatype D = W } module R { import opened W method M(d: D) { assert d == W; } }";
    assert_eq!(errors_of(program), []);
}

#[test]
fn names_without_a_value_are_errors() {
    let context = "module N { module P { } } method Q() { } function F(): int { 3 }";
    for (body, word, message) in [
        (
            "var x := N.P;",
            "P",
            "name of module (P) is used as a variable",
        ),
        (
            "var x := Q;",
            "Q",
            "expression is not allowed to invoke a method (Q)",
        ),
        ("reveal R;", "R", "unresolved identifier: R"),
        ("reveal N.R;", "R", "unresolved identifier: R"),
        (
            "var x := 3; reveal x;",
            "x",
            "cannot reveal 'x' because no revealable constant, function, assert label, or requires label in the current scope is named 'x'",
        ),
        (
            "reveal 3;",
            "reveal",
            "can't use parenthesis when hiding or revealing",
        ),
        ("label L: { } reveal L;", "L", "unresolved identifier: L"),
        (
            "var a := new int[3]; reveal a.Length;",
            "Length",
            "only functions and constants can be revealed",
        ),
    ] {
        let errors = errors_of(&format!("{context} method M() {{ {body} }}"));
        assert_eq!(errors, [(word.to_owned(), message.to_owned())], "{body}");
    }
    let errors = messages_of(&format!("{context} method M() {{ reveal F; }}"));
    assert_eq!(errors, Vec::<String>::new());
    let errors = messages_of("class C { var f: int method M() { reveal f; } }");
    assert_eq!(errors, ["only functions and constants can be revealed"]);
}

#[test]
fn a_refining_module_has_the_traits_of_its_base() {
    let refining = |base: &str, body: &str| {
        messages_of(&format!(
            "abstract module A {{ {base} }} module B refines A {{ {body} }}"
        ))
    };
    let none = Vec::<String>::new();
    let method = "trait T { method M() }";
    for body in [
        "class C extends T { method M() { } }",
        "trait T ... { method M() { } } class C extends T { }",
        "trait U extends T { method M() { } } class C extends U { }",
    ] {
        assert_eq!(refining(method, body), none, "{body}");
    }
    let body =
        "trait T ... { function F(): int { 3 } } class C extends T { function F(): int { 4 } }";
    assert_eq!(
        refining("trait T { function F(): int }", body),
        [
            "fully defined function 'F' is inherited from trait 'T' and is not allowed to be re-declared"
        ]
    );
    // The type `X` of the refining module takes the place of the one in the base.
    let base = "type X trait T { method M(x: X) }";
    let class = |ty: &str| format!("type X = int class C extends T {{ method M(x: {ty}) {{ }} }}");
    assert_eq!(refining(base, &class("X")), none);
    assert_eq!(refining(base, &class("int")), none);
    assert_eq!(refining(base, &class("bool")).len(), 1);
}

#[test]
fn an_override_can_use_a_type_that_its_module_exports_by_name() {
    let overriding = |ty: &str| {
        messages_of(&format!(
            "module A {{ export reveals T provides T.M, X type X = seq<int> trait {{:termination false}} T {{ method M(x: X) }} }} module B {{ import A class C extends A.T {{ method M(x: {ty}) {{ }} }} }}"
        ))
    };
    assert_eq!(overriding("A.X"), Vec::<String>::new());
    assert_eq!(overriding("bool").len(), 1);
}

#[test]
fn a_path_through_a_failed_import_has_its_own_error() {
    let errors = errors_of("module A { } module F { import S = A.X import T = S.Y }");
    let expected = [
        ("X", "module X does not exist (position 1 in path A.X)"),
        (
            "Y",
            "module Y does not exist (position 1 in path S.Y) because of previous error",
        ),
    ];
    assert_eq!(
        errors,
        expected.map(|(at, message)| (at.to_owned(), message.to_owned()))
    );
}

#[test]
fn an_error_for_the_name_of_a_nested_module_hides_no_errors() {
    let errors = messages_of(
        "module A { export E reveals * module M { } } module B refines A { export E provides * module M { } }",
    );
    let error = |name| {
        format!(
            "to redeclare and refine declaration '{name}' from module 'A', you must use the refining (`...`) notation"
        )
    };
    assert_eq!(errors, [error("E"), error("M")]);
    let errors = messages_of(
        "abstract module A { type T } abstract module D { import opened I : A } module B refines A { type T = int } module C refines D { import I = B }",
    );
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("I in C must be imported with \"opened\""));
}

#[test]
fn a_label_can_be_a_number() {
    let errors = messages_of(
        "method A(x: int) requires R: x > 3 { assert 0: x > 2; assert 00: x > 1; reveal 0, 00, R; }",
    );
    assert_eq!(errors, Vec::<String>::new());
    let errors = messages_of("method C() { assert 0: true; reveal 9; }");
    assert_eq!(errors, ["can't use parenthesis when hiding or revealing"]);
}
