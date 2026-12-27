//! The messages of Dafny's backends for the constructs that they do not support.

use bayleaf_core::error_ids::error_detail;
use bayleaf_core::{Diagnostic, Span};
use bayleaf_resolve::types::{DefId, Ty};
use bayleaf_syntax::BinOp;

use bayleaf_resolve::hir::{TypedExpr, TypedExprKind};

use crate::Target;
use crate::dast::CompiledProgram;

/// The widest bit-vector type of the Rust backend.
pub const MAX_RUST_BV_WIDTH: u32 = 128;

const FEATURE: &str = "Feature not supported for this compilation target:";
/// The identifier of an error that stops a backend of Dafny.
const STOPS: &str = "f_unsupported_feature";
const CONTINUES: &str = "c_unsupported_feature";
const EMIT_HINT: &str =
    ". To continue despite this issue, you can compile with the option --emit-uncompilable-code";

/// The error of a backend of Dafny for an operation that it does not support.
#[must_use]
pub fn unsupported(cp: &CompiledProgram<'_>, at: Option<Span>, operation: &str) -> String {
    let message = format!("Unsupported Invalid Operation: {operation}");
    render_error(cp, at, message, STOPS)
}

fn render_error(
    cp: &CompiledProgram<'_>,
    at: Option<Span>,
    message: String,
    id: &'static str,
) -> String {
    let is_verbose = cp.sources.is_some_and(|sources| sources.verbose);
    match at {
        Some(at) => cp.render(&Diagnostic::error(at, message).with_id(id)),
        None if is_verbose => {
            let text = format!("(0,-1): Error: {message} (ID: {id})\n{}", error_detail(id));
            text.trim_end().to_owned()
        }
        None => format!("(0,-1): Error: {message}"),
    }
}

/// The error for a feature after which the backend of Dafny continues.
#[must_use]
pub fn reported_feature_error(cp: &CompiledProgram<'_>, at: Option<Span>, name: &str) -> String {
    render_error(cp, at, format!("{FEATURE} {name}"), CONTINUES)
}

/// If Dafny ignores this error with `--emit-uncompilable-code`.
#[must_use]
pub fn is_recoverable(error: &str) -> bool {
    error.contains("Unsupported Invalid Operation: ") || error.contains(EMIT_HINT)
}

/// The error of a backend of Dafny for a language feature that it does not support.
#[must_use]
pub fn feature_error(
    cp: &CompiledProgram<'_>,
    target: Target,
    at: Option<Span>,
    name: &str,
) -> String {
    let hint = if target == Target::Rs { EMIT_HINT } else { "" };
    render_error(cp, at, format!("{FEATURE} {name}{hint}"), STOPS)
}

/// The error of Dafny's Rust backend for the cast of a value of a type parameter to its bound.
pub fn type_param_cast(cp: &CompiledProgram<'_>, type_param: &str, to: &Ty) -> String {
    let to = match to {
        Ty::Trait { id, args, .. } => dyn_trait_name(cp, *id, args),
        _ => "::dafny_runtime::Any".to_owned(),
    };
    let to = format!("::dafny_runtime::Object<dyn {to}>");
    unsupported(
        cp,
        None,
        &format!("<i>Coercion from _{type_param} to {to}</i> not yet implemented"),
    )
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

/// The error of Dafny's Rust backend for `new C` of a class without a constructor.
#[must_use]
pub fn object_without_constructor(cp: &CompiledProgram<'_>, at: Span, ty: &Ty) -> String {
    // Dafny reports the token `new`.
    let at = Span::new(at.file, at.start, at.start.saturating_add(3).min(at.end));
    let operation = format!("Creation of object of type {ty} requires a constructor");
    unsupported(cp, Some(at), &operation)
}

/// The byte offset of the first token of a file, after white space and comments.
pub fn first_token_offset(text: &str) -> u32 {
    code_chars(text)
        .find(|(_, c)| !c.is_whitespace())
        .map_or(0, |(at, _)| at)
}

/// The identifiers outside comments from the token at `from`, with their byte ranges.
fn words(text: &str, from: u32) -> impl Iterator<Item = (u32, u32, String)> + '_ {
    let is_ident = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '?');
    let mut chars = code_from(text, from).peekable();
    std::iter::from_fn(move || {
        while chars.next_if(|(_, c)| !is_ident(*c)).is_some() {}
        let start = chars.peek()?.0;
        let mut word = String::new();
        while let Some((_, c)) = chars.next_if(|(_, c)| is_ident(*c)) {
            word.push(c);
        }
        let len = u32::try_from(word.len()).ok()?;
        Some((start, start + len, word))
    })
}

/// Finds the type `name` in the declaration that starts at `from`.
///
/// The flag is false if the declaration of a variable has another name at the place of the type,
/// which must be a synonym then.
pub fn type_word(text: &str, from: u32, name: &str) -> Option<(u32, u32, bool)> {
    let mut code = code_from(text, from).peekable();
    while code
        .next_if(|(_, c)| c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | ' '))
        .is_some()
    {}
    let colon = code.next().filter(|(_, c)| *c == ':').map(|(at, _)| at);
    let is_type = code
        .peek()
        .is_some_and(|(_, c)| !matches!(c, '=' | '|' | ':' | '-'));
    let mut words = words(text, from);
    if let Some(colon) = colon.filter(|_| is_type)
        && let Some((start, end, word)) = words.by_ref().find(|(start, _, _)| *start > colon)
    {
        let is_simple = code_from(text, end).next().is_none_or(|(_, c)| c != '<');
        if word == name || is_simple {
            return Some((start, end, word == name));
        }
    }
    let (start, end, _) = words.find(|(_, _, word)| word == name)?;
    Some((start, end, true))
}

/// Whether the declaration of a variable at `span` has a type: `x: int`.
#[must_use]
pub fn has_declared_type(cp: &CompiledProgram<'_>, span: Span) -> bool {
    let Some(file) = cp.sources.and_then(|s| s.map.get(span.file)) else {
        return false;
    };
    let is_name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | ' ');
    let mut code = code_from(&file.text, span.start).skip_while(|(_, c)| is_name(*c));
    code.next().is_some_and(|(_, c)| c == ':')
        && code
            .next()
            .is_some_and(|(_, c)| !matches!(c, '=' | '|' | '-'))
}

/// Finds the first `symbol` at or after the offset `from`, outside comments.
pub fn find_symbol(text: &str, from: u32, symbol: &str) -> Option<u32> {
    let mut code = code_from(text, from);
    code.find(|(at, _)| {
        let rest = usize::try_from(*at).ok().and_then(|at| text.get(at..));
        rest.is_some_and(|rest| rest.starts_with(symbol))
    })
    .map(|(at, _)| at)
}

/// The bracket `[` of an array element on the left side of an assignment.
#[must_use]
pub fn index_bracket(cp: &CompiledProgram<'_>, receiver: &TypedExpr, element: Span) -> Span {
    let file = cp.sources.and_then(|s| s.map.get(element.file));
    file.and_then(|f| find_symbol(&f.text, receiver.span.end, "["))
        .map_or(element, |at| Span::new(element.file, at, at + 1))
}

/// The token at which Dafny reports an error of an expression.
#[must_use]
pub fn origin_of(cp: &CompiledProgram<'_>, expr: &TypedExpr) -> Span {
    let span = expr.span;
    let Some(file) = cp.sources.and_then(|s| s.map.get(span.file)) else {
        return span;
    };
    let after = match &expr.kind {
        // A rotation is a call in the source: `b.RotateLeft(2)`.
        TypedExprKind::Binary {
            op: BinOp::BvRotateLeft | BinOp::BvRotateRight,
            ..
        } => None,
        TypedExprKind::Binary { left, .. } => Some(left.span.end),
        _ => None,
    };
    origin_in(&file.text, span.start, span.end, after)
        .map_or(span, |(start, end)| Span::new(span.file, start, end))
}

/// The origin of the expression at `start..end`. The operator of a binary expression is at or after
/// `operator`.
fn origin_in(text: &str, start: u32, end: u32, operator: Option<u32>) -> Option<(u32, u32)> {
    let code: Vec<(u32, char)> = code_from(text, start)
        .take_while(|(at, _)| *at <= end.saturating_add(256))
        .filter(|(_, c)| !c.is_whitespace())
        .collect();
    let before = code_before(text, start);
    let next = code.iter().find(|(at, _)| *at >= end);
    if let (Some((at, '(')), Some((_, ')'))) = (before, next) {
        return Some((at, at + 1));
    }
    let inside = code.iter().filter(|(at, _)| (start..end).contains(at));
    if let Some(operator) = operator {
        let at = inside
            .clone()
            .find(|(at, c)| *at >= operator && *c != ')')?
            .0;
        let is_symbol = |c: char| "+-*/%<>=!&|^".contains(c);
        let len = code
            .iter()
            .filter(|(i, c)| *i >= at && *i < at + 3 && is_symbol(*c))
            .count();
        return Some((at, at + u32::try_from(len.max(1)).ok()?));
    }
    let is_number = inside
        .clone()
        .next()
        .is_some_and(|(_, c)| c.is_ascii_digit());
    let is_ident = move |c: char| {
        c.is_alphanumeric() || matches!(c, '_' | '\'' | '?') || (is_number && c == '.')
    };
    let last = inside.clone().next_back()?;
    if matches!(last.1, ')' | ']') {
        // The bracket that belongs to the last one.
        let mut depth = 0_u32;
        let open = inside.rev().find(|(_, c)| {
            match c {
                ')' | ']' | '}' => depth += 1,
                '(' | '[' | '{' => depth -= 1,
                _ => {}
            }
            depth == 0
        })?;
        return Some((open.0, open.0 + 1));
    }
    let word = |from: u32| {
        let mut chars = code_from(text, from);
        chars
            .by_ref()
            .take_while(|(_, c)| is_ident(*c))
            .last()
            .map(|(at, c)| (from, at + u32::try_from(c.len_utf8()).unwrap_or(1)))
    };
    let member = inside.rev().take_while(|(_, c)| is_ident(*c)).last();
    let dot = member.and_then(|(at, _)| code.iter().rev().find(|(i, _)| i < at));
    match (member, dot) {
        (Some((at, first)), Some((dot, '.'))) if *dot >= start && !first.is_ascii_digit() => {
            word(*at)
        }
        _ => word(start).or(Some((start, start + 1))),
    }
}

/// The characters outside comments from the token at `from`. This does not read the text before it:
/// the callers look at each declaration, and that would take quadratic time.
fn code_from(text: &str, from: u32) -> impl Iterator<Item = (u32, char)> + '_ {
    let rest = usize::try_from(from).ok().and_then(|at| text.get(at..));
    code_chars(rest.unwrap_or_default()).map(move |(at, c)| (from + at, c))
}

/// The last character before `end` that is not white space or in a comment.
fn code_before(text: &str, end: u32) -> Option<(u32, char)> {
    let mut rest = text.get(..usize::try_from(end).ok()?)?;
    loop {
        let trimmed = rest.trim_end();
        let is_other_line = rest.get(trimmed.len()..)?.contains('\n');
        let line = trimmed.rfind('\n').map_or(0, |at| at + 1);
        if is_other_line && let Some(at) = line_comment(trimmed.get(line..)?) {
            rest = trimmed.get(..line + at)?;
        } else if trimmed.ends_with("*/") {
            rest = trimmed.get(..block_comment_start(trimmed)?)?;
        } else {
            let (at, c) = trimmed.char_indices().next_back()?;
            return Some((u32::try_from(at).ok()?, c));
        }
    }
}

/// The offset of the comment `//` in a line.
fn line_comment(line: &str) -> Option<usize> {
    let mut in_string = false;
    let mut chars = line.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '"' => in_string = !in_string,
            '/' if !in_string && chars.peek().is_some_and(|(_, n)| *n == '/') => return Some(at),
            _ => {}
        }
    }
    None
}

/// The start of the block comment that ends at the end of `text`.
fn block_comment_start(text: &str) -> Option<usize> {
    let mut depth = 0_usize;
    let mut rest = text;
    loop {
        let open = rest.rfind("/*");
        let close = rest.rfind("*/");
        let at = open.max(close)?;
        rest = rest.get(..at)?;
        if open == Some(at) {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(at);
            }
        } else {
            depth += 1;
        }
    }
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
    use super::{find_symbol, first_token_offset, origin_in, type_word};

    #[test]
    fn comments_have_no_tokens() {
        let text = "/* a /* b */ */ // it\n  it x";
        assert_eq!(first_token_offset(text), 24);
        assert_eq!(type_word(text, 0, "it"), Some((24, 26, true)));
        assert_eq!(type_word(text, 25, "it"), None);
        assert_eq!(find_symbol(":= /* :| */ :|", 0, ":|"), Some(12));
    }

    #[test]
    fn an_expression_has_the_origin_of_dafny() {
        let origin = |text: &str, start, operator| {
            let end = u32::try_from(text.len()).expect("a short text") - 5;
            origin_in(text, start, end, operator)
        };
        assert_eq!(origin("x + f(1.0) is N", 4, None), Some((5, 6)));
        assert_eq!(origin("o.field is N", 0, None), Some((2, 7)));
        assert_eq!(origin("m[0][f(1)] is N", 0, None), Some((4, 5)));
        let comments = "(/* a /* b */ */ // it's (\n x) is N";
        assert_eq!(origin_in(comments, 28, 29, None), Some((0, 1)));
        assert_eq!(origin("1.5 is N", 0, None), Some((0, 3)));
        assert_eq!(origin("set{1} is N", 0, None), Some((0, 3)));
        assert_eq!(origin("{1, 2} is N", 0, None), Some((0, 1)));
        assert_eq!(origin("s /* + */ + t is N", 0, Some(1)), Some((10, 11)));
        assert_eq!(origin_in("(a + b) is N", 1, 6, Some(2)), Some((0, 1)));
    }

    #[test]
    fn a_synonym_stands_for_the_type() {
        let text = "x: O, y: bv200, z := 1 as bv200, s: seq<bv200>";
        assert_eq!(type_word(text, 0, "bv200"), Some((3, 4, false)));
        assert_eq!(type_word(text, 6, "bv200"), Some((9, 14, true)));
        assert_eq!(type_word(text, 16, "bv200"), Some((26, 31, true)));
        assert_eq!(type_word(text, 33, "bv200"), Some((40, 45, true)));
    }
}
