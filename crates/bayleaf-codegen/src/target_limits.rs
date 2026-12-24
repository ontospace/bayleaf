//! The programs that Dafny's Java and Rust backends reject, with the messages of Dafny.

use bayleaf_core::{Diagnostic, Span};
use bayleaf_resolve::types::{DefId, Ty};

use crate::dast::CompiledProgram;

/// The widest bit-vector type of the Rust backend.
pub const MAX_RUST_BV_WIDTH: u32 = 128;

const FEATURE: &str = "Feature not supported for this compilation target:";

pub fn check_java(cp: &CompiledProgram<'_>) -> Result<(), String> {
    iterators(cp).next().map_or(Ok(()), |at| {
        Err(error_at(cp, at, &format!("{FEATURE} Iterators")))
    })
}

pub fn check_rust(cp: &CompiledProgram<'_>) -> Result<(), String> {
    let iterator = iterators(cp).next().map(|at| (at, feature("Iterators")));
    let trait_field = (cp.program.traits.iter())
        .flat_map(|tr| &tr.fields)
        .find(|f| !f.is_ghost)
        .map(|f| {
            let at = name_span(cp, f.span, &f.name);
            (at, unsupported("Create Getter Setter"))
        });
    let first =
        (iterator.into_iter().chain(trait_field)).min_by_key(|(at, _)| (at.file.0, at.start));
    match first {
        Some((at, message)) => Err(error_at(cp, at, &message)),
        None => Ok(()),
    }
}

/// Dafny reports this only if its Rust backend has no other error for the program.
pub fn check_rust_determinism(enforce_determinism: bool) -> Result<(), String> {
    if enforce_determinism {
        return Ok(());
    }
    Err("(0,-1): Error: Unsupported Invalid Operation: The Rust compiler requires `--enforce-determinism`".to_owned())
}

/// The error for a program that uses the type `bv{width}` in compiled code.
pub fn wide_bit_vector(cp: &CompiledProgram<'_>, width: u32) -> String {
    let message = unsupported(&format!(
        "Type name for bv{width} (Microsoft.Dafny.BitvectorType)"
    ));
    let files = cp.sources.map_or(&[][..], |s| s.map.files());
    let at = (files.iter())
        .find_map(|f| find_name(&f.text, 0, &format!("bv{width}")).map(|at| (f.id, at)));
    match at {
        Some((file, (start, end))) => error_at(cp, Span { file, start, end }, &message),
        None => format!("(0,-1): Error: {message}"),
    }
}

/// The error of Dafny's Rust backend for an operation that it does not support.
pub fn unsupported_operation(
    cp: &CompiledProgram<'_>,
    at: Option<Span>,
    operation: &str,
) -> String {
    let message = unsupported(operation);
    at.map_or_else(
        || format!("(0,-1): Error: {message}"),
        |at| error_at(cp, at, &message),
    )
}

/// The error of Dafny's Rust backend for the cast of a value of a type parameter to its bound.
pub fn type_param_cast(cp: &CompiledProgram<'_>, type_param: &str, to: &Ty) -> String {
    let to = match to {
        Ty::Trait { id, args, .. } => dyn_trait_name(cp, *id, args),
        _ => "::dafny_runtime::Any".to_owned(),
    };
    let coercion = unsupported(&format!(
        "Coercion from _{type_param} to ::dafny_runtime::Object<dyn {to}>"
    ));
    format!("(0,-1): Error: {coercion} not yet implemented")
}

fn dyn_trait_name(cp: &CompiledProgram<'_>, id: DefId, args: &[Ty]) -> String {
    let Some(tr) = cp.traits.get(&id) else {
        return String::new();
    };
    let module = if tr.module_path.is_empty() {
        "_module".to_owned()
    } else {
        tr.module_path.join("::")
    };
    let args: Vec<String> = args
        .iter()
        .map(|arg| match cp.unwrap_ty(arg) {
            Ty::Int => "::dafny_runtime::DafnyInt".to_owned(),
            Ty::TypeParam { name, .. } => format!("_{name}"),
            Ty::Trait { id, args, .. } => format!(
                "::dafny_runtime::Object<dyn {}>",
                dyn_trait_name(cp, *id, args)
            ),
            other => other.to_string(),
        })
        .collect();
    let args = if args.is_empty() {
        String::new()
    } else {
        format!("<{}>", args.join(", "))
    };
    format!("crate::{module}::{}{args}", tr.name)
}

/// The error of Dafny's Rust backend for a language feature that it does not support.
pub fn unsupported_feature(cp: &CompiledProgram<'_>, at: Span, name: &str) -> String {
    error_at(cp, at, &feature(name))
}

/// The error of Dafny's Rust backend for `new C` of a class without a constructor.
pub fn object_without_constructor(cp: &CompiledProgram<'_>, at: Span, ty: &Ty) -> String {
    // Dafny reports the token `new`.
    let at = Span::new(at.file, at.start, at.start.saturating_add(3).min(at.end));
    error_at(
        cp,
        at,
        &format!(
            "Unsupported Invalid Operation: Creation of object of type {ty} requires a constructor"
        ),
    )
}

fn unsupported(operation: &str) -> String {
    format!("Unsupported Invalid Operation: <i>{operation}</i>")
}

fn feature(name: &str) -> String {
    format!(
        "{FEATURE} {name}. To continue despite this issue, you can compile with the option --emit-uncompilable-code"
    )
}

fn iterators<'a>(cp: &'a CompiledProgram<'a>) -> impl Iterator<Item = Span> + 'a {
    (cp.program.classes.iter())
        .filter(|c| c.is_iterator)
        .map(|c| name_span(cp, c.span, &c.name))
}

fn error_at(cp: &CompiledProgram<'_>, span: Span, message: &str) -> String {
    cp.sources.map_or_else(
        || format!("(0,-1): Error: {message}"),
        |s| Diagnostic::error(span, message).render(s.map, s.use_basename, s.show_snippets),
    )
}

/// The location of the name of a declaration.
fn name_span(cp: &CompiledProgram<'_>, decl: Span, name: &str) -> Span {
    let file = cp.sources.and_then(|s| s.map.get(decl.file));
    match file.and_then(|f| find_name(&f.text, decl.start, name)) {
        Some((start, end)) => Span {
            file: decl.file,
            start,
            end,
        },
        None => decl,
    }
}

/// The byte offset of the first token of a file, after white space and comments.
pub fn first_token_offset(text: &str) -> u32 {
    code_chars(text)
        .find(|(_, c)| !c.is_whitespace())
        .map_or(0, |(at, _)| at)
}

/// Finds an identifier that starts at or after the offset `from`, outside comments.
fn find_name(text: &str, from: u32, name: &str) -> Option<(u32, u32)> {
    let is_ident = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '?');
    let mut word = String::new();
    let mut start = 0;
    for (at, c) in code_chars(text).chain([(u32::MAX, ' ')]) {
        if is_ident(c) {
            if word.is_empty() {
                start = at;
            }
            word.push(c);
        } else {
            if word == name && start >= from {
                let len = u32::try_from(name.len()).ok()?;
                return Some((start, start + len));
            }
            word.clear();
        }
    }
    None
}

/// The characters outside comments, with their byte offsets. A comment reads as one space.
fn code_chars(text: &str) -> impl Iterator<Item = (u32, char)> + '_ {
    let mut chars = text.char_indices().peekable();
    std::iter::from_fn(move || {
        let (at, c) = chars.next()?;
        let at = u32::try_from(at).ok()?;
        match (c, chars.peek().map(|(_, n)| *n)) {
            ('/', Some('/')) => {
                while chars.next_if(|(_, n)| *n != '\n').is_some() {}
                Some((at, ' '))
            }
            ('/', Some('*')) => {
                let mut depth = 1_usize;
                chars.next();
                while depth > 0 {
                    let (_, c) = chars.next()?;
                    match (c, chars.peek().map(|(_, n)| *n)) {
                        ('/', Some('*')) => {
                            depth += 1;
                            chars.next();
                        }
                        ('*', Some('/')) => {
                            depth -= 1;
                            chars.next();
                        }
                        _ => {}
                    }
                }
                Some((at, ' '))
            }
            _ => Some((at, c)),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{find_name, first_token_offset};

    #[test]
    fn comments_have_no_tokens() {
        let text = "/* a /* b */ */ // it\n  it x";
        assert_eq!(first_token_offset(text), 24);
        assert_eq!(find_name(text, 0, "it"), Some((24, 26)));
        assert_eq!(find_name(text, 25, "x"), Some((27, 28)));
        assert_eq!(find_name(text, 25, "it"), None);
    }
}
