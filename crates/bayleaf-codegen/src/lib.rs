pub mod common;
pub mod compile_errors;
mod cs_domain;
pub mod cs_gen;
mod cs_runtime;
pub mod dast;
pub mod forall_order;
mod go_domain;
pub mod go_gen;
mod go_runtime;
mod java_domain;
pub mod java_gen;
mod java_runtime;
pub mod js_gen;
pub mod module_order;
mod native_ints;
pub mod outline;
mod py_domain;
pub mod py_gen;
mod py_runtime;
pub mod rust_gen;
mod rust_poly;
mod rust_refusals;
mod rust_tables;
mod tail_functions;
mod target_limits;
mod test_main;
mod visit;

use std::path::PathBuf;

use bayleaf_core::GeneralTraits;
use bayleaf_resolve::hir::ResolvedProgram;

use dast::{CompiledProgram, SourceNames, sanitize_ident};

/// Supported compilation target languages matching Dafny 4.11.0 `--target`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    Rs,
    Js,
    Py,
    Go,
    Cs,
    Java,
}

impl Target {
    /// Parse a target identifier (e.g., `rs`, `rust`, `js`, `py`, `go`, `cs`, `java`).
    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "rs" | "rust" => Some(Self::Rs),
            "js" | "javascript" => Some(Self::Js),
            "py" | "python" => Some(Self::Py),
            "go" | "golang" => Some(Self::Go),
            "cs" | "csharp" | "c#" => Some(Self::Cs),
            "java" => Some(Self::Java),
            _ => None,
        }
    }

    /// File extension for translated source output.
    #[must_use]
    pub const fn extension(self) -> &'static str {
        match self {
            Self::Rs => "rs",
            Self::Js => "js",
            Self::Py => "py",
            Self::Go => "go",
            Self::Cs => "cs",
            Self::Java => "java",
        }
    }
}

/// Code generation configuration.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone)]
pub struct CodegenOptions {
    pub target: Target,
    pub stem: String,
    pub test_mode: bool,
    pub test_filters: Vec<String>,
    pub optimize_erasable_datatype_wrappers: bool,
    pub unicode_char: bool,
    /// Dafny's Rust backend rejects each program without this option.
    pub enforce_determinism: bool,
    pub general_traits: GeneralTraits,
    /// The declarations in Dafny's order. Without it, the generator does not report the errors that
    /// Dafny finds in declarations.
    pub outline: outline::Outline,
}

/// Generated source artifact(s) ready to write to disk.
#[derive(Debug, Clone)]
pub struct GeneratedCode {
    pub entry_file: PathBuf,
    pub files: Vec<(PathBuf, String)>,
}

/// Compile a resolved Dafny program to the requested target language.
///
/// # Errors
/// Returns a descriptive error string if code generation encounters an unsupported construct.
pub fn compile_program(
    program: &ResolvedProgram,
    opts: &CodegenOptions,
) -> Result<GeneratedCode, String> {
    compile_with_sources(program, opts, None)
}

/// Like [`compile_program`], with the source files that give the location of a failed `expect`.
///
/// # Errors
/// Returns a descriptive error string if code generation encounters an unsupported construct.
pub fn compile_with_sources(
    program: &ResolvedProgram,
    opts: &CodegenOptions,
    sources: Option<SourceNames<'_>>,
) -> Result<GeneratedCode, String> {
    let program = tail_functions::add_accumulators(program);
    let mut compiled = CompiledProgram::build_with_options(
        &program,
        &opts.test_filters,
        opts.optimize_erasable_datatype_wrappers,
        opts.general_traits,
        &opts.outline,
    );
    compiled.sources = sources;
    compiled.unicode_char = opts.unicode_char;
    let file_stem = if opts.target == Target::Java {
        let mut class_name = sanitize_ident(&opts.stem, common::JAVA_RESERVED);
        if let Some(first) = class_name.get_mut(..1) {
            first.make_ascii_uppercase();
        }
        // All emitted types and the runtime are nested in this class, so its name must be unused.
        while java_gen::is_name_used(&compiled, &class_name) {
            class_name.push('_');
        }
        class_name
    } else {
        opts.stem.clone()
    };

    let mut refusals = Vec::new();
    let generated = match opts.target {
        Target::Rs => rust_gen::emit_rust(&compiled, opts, &mut refusals),
        Target::Js => js_gen::emit_js(&compiled, opts),
        Target::Py => py_gen::emit_python(&compiled, opts),
        Target::Go => go_gen::emit_go(&compiled, opts),
        Target::Cs => cs_gen::emit_cs(&compiled, opts),
        Target::Java => java_gen::emit_java(&compiled, opts, &file_stem),
    };
    let source = compile_errors::finish(&compiled, opts, generated, refusals)?;

    let entry_file = PathBuf::from(format!("{file_stem}.{}", opts.target.extension()));
    Ok(GeneratedCode {
        entry_file: entry_file.clone(),
        files: vec![(entry_file, source)],
    })
}
