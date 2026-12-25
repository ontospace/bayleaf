//! The `{:options ...}` attribute of a module, which changes how the module is parsed.

use bayleaf_core::{
    FunctionSyntax, QuantifierSyntax, Span, parse_function_syntax, parse_quantifier_syntax,
};

use crate::model::ast::{Attribute, Expr};
use crate::parser::Parser;
use crate::parser::expr::expr_span;

/// Characters of `{:`, which come before the name where Dafny reports an attribute.
const ATTRIBUTE_OPEN_LEN: u32 = 2;

impl Parser<'_> {
    /// Apply the options of one attribute, as Dafny does. The current notation permits only
    /// `--function-syntax` and `--quantifier-syntax`; if the arguments have another form, each one
    /// is an option in the notation of the old command line.
    pub(crate) fn apply_options_attribute(&mut self, attr: &Attribute) {
        let mut options = Vec::new();
        let mut not_literal = Vec::new();
        for arg in &attr.args {
            if let Expr::StringLit(text, _, _) = arg {
                options.push(text.as_str());
            } else {
                not_literal.push(expr_span(arg));
            }
        }
        // Dafny evaluates the arguments a second time when it applies them.
        for _ in 0..if options.is_empty() { 1 } else { 2 } {
            for span in &not_literal {
                self.sem_err(
                    *span,
                    "argument to :options attribute must be a literal string",
                );
            }
        }
        if options.is_empty() {
            return;
        }
        if let Some((functions, quantifiers)) = parse_current_notation(&options.join(" ")) {
            self.opts.function_syntax = functions;
            self.opts.quantifier_syntax = quantifiers;
            return;
        }
        let span = if attr.is_at_attr {
            attr.span
        } else {
            let start = attr.span.start + ATTRIBUTE_OPEN_LEN;
            Span::new(attr.span.file, start, attr.span.end)
        };
        for option in options {
            self.apply_old_option(option, span);
        }
    }

    fn apply_old_option(&mut self, option: &str, span: Span) {
        let mut rest = Some(option);
        while let Some(arg) = rest.take() {
            let is_dashed = arg.starts_with('-');
            if !is_dashed && !arg.starts_with('/') {
                self.unknown_option(arg, span);
                return;
            }
            let (flag, value) = match arg.split_once(':') {
                Some((flag, value)) => (flag, Some(value)),
                None => (arg, None),
            };
            let name = flag.strip_prefix(['-', '/']).unwrap_or(flag);
            if !matches!(name, "functionSyntax" | "quantifierSyntax") {
                self.unknown_option(if is_dashed { flag } else { arg }, span);
                rest = value;
                continue;
            }
            let Some(value) = value else {
                self.sem_err(span, format!("\"{flag}\" expects 1 argument"));
                return;
            };
            let is_valid = if name == "functionSyntax" {
                parse_function_syntax(value)
                    .map(|syntax| self.opts.function_syntax = syntax)
                    .is_ok()
            } else {
                parse_quantifier_syntax(value)
                    .map(|syntax| self.opts.quantifier_syntax = syntax)
                    .is_ok()
            };
            if !is_valid {
                self.sem_err(
                    span,
                    format!("Invalid argument \"{value}\" to option {name}"),
                );
            }
        }
    }

    fn unknown_option(&mut self, option: &str, span: Span) {
        self.sem_err(
            span,
            format!("Option {option} unrecognized or unsupported in ':options' attributes."),
        );
    }
}

/// Both options if `text` has only these. An option that is absent gets its default value, also
/// when the command line sets another one.
fn parse_current_notation(text: &str) -> Option<(FunctionSyntax, QuantifierSyntax)> {
    let mut functions = FunctionSyntax::V4;
    let mut quantifiers = QuantifierSyntax::Version4;
    let mut words = text.split_whitespace();
    while let Some(word) = words.next() {
        let (name, value) = match word.split_once([':', '=']) {
            Some(pair) => pair,
            None => (word, words.next()?),
        };
        match name {
            "--function-syntax" => functions = parse_function_syntax(value).ok()?,
            "--quantifier-syntax" => quantifiers = parse_quantifier_syntax(value).ok()?,
            _ => return None,
        }
    }
    Some((functions, quantifiers))
}
