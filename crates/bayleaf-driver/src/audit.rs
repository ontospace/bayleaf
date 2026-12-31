//! The `audit` command, which lists what the proof of a program assumes.

use std::fmt::Write as _;
use std::path::Path;
use std::{fs, io};

use bayleaf_core::{
    AuditReportFormat, DafnyOptions, Diagnostic, ExitValue, FileId, SourceMap, Span,
    format_resolve_success_summary,
};
use bayleaf_resolve::ResolvedProgram;
use bayleaf_syntax::{
    Attribute, Expr, FunctionDecl, FunctionKind, Ident, IteratorDecl, MethodDecl, MethodKind,
    ModuleDecl, SpecClause, TopDecl,
};

use crate::audit_nodes::{Finding, body_findings, is_nonterminating};
use crate::pipeline::{
    LoadedProgram, format_location, load_and_parse, resolve_loaded, write_diagnostic,
    write_file_creating_parents,
};

const TEMPLATE: &str = include_str!("../assets/audit_template.html");

/// An assumption. The texts have code in square brackets.
#[derive(Debug, PartialEq, Eq)]
pub struct Description {
    issue: &'static str,
    mitigation: &'static str,
    mitigation_ietf: &'static str,
    /// Explicit assumptions hide the other ones of the same declaration.
    is_explicit: bool,
}

const fn describe(
    issue: &'static str,
    mitigation: &'static str,
    mitigation_ietf: &'static str,
) -> Description {
    Description {
        issue,
        mitigation,
        mitigation_ietf,
        is_explicit: false,
    }
}

const fn explicit(
    issue: &'static str,
    mitigation: &'static str,
    mitigation_ietf: &'static str,
) -> Description {
    Description {
        issue,
        mitigation,
        mitigation_ietf,
        is_explicit: true,
    }
}

const AXIOM: Description = explicit(
    "Declaration has explicit [{:axiom}] attribute.",
    "Provide a proof or test.",
    "SHOULD provide a proof or test.",
);
const VERIFY_FALSE: Description = describe(
    "Declaration has [{:verify false}] attribute.",
    "Remove [{:verify false}] attribute and prove if possible.",
    "MUST remove [{:verify false}] attribute and prove.",
);
const EXTERN_FUNCTION: Description = describe(
    "Function with [{:extern}] attribute.",
    "Turn into a [method] with [modifies {}] and test thoroughly for lack of side effects.",
    "SHOULD use [method] with [modifies {}] instead.",
);
const EXTERN_REQUIRES: Description = describe(
    "Declaration with [{:extern}] has a requires clause.",
    "Test any external callers (maybe with [/testContracts]).",
    "MUST test any external callers.",
);
const EXTERN_ENSURES: Description = describe(
    "Declaration with [{:extern}] has a ensures clause.",
    "Test external callee (maybe with [/testContracts]).",
    "MUST test external callee.",
);
pub const ASSUME: Description = describe(
    "Definition has [assume] statement in body.",
    "Replace with [assert] and prove or add [{:axiom}].",
    "MUST replace with [assert] and prove or add [{:axiom}].",
);
pub const ASSUME_AXIOM: Description = describe(
    "Definition has [assume {:axiom}] statement in body.",
    "Replace with [assert] and prove.",
    "SHOULD replace with [assert] and prove.",
);
const NONTERMINATING: Description = describe(
    "Method may not terminate (uses [decreases *]).",
    "Provide a valid [decreases] clause.",
    "SHOULD provide a valid [decreases] clause.",
);
const TERMINATION_FALSE: Description = describe(
    "Trait method calls may not terminate (uses [{:termination false}]).",
    "Remove if possible.",
    "MUST remove [{:termination false}] or justify.",
);
const CROSS_MODULE_TERMINATION: Description = describe(
    "Trait method calls may not terminate (uses [@AssumeCrossModuleTermination]).",
    "Remove if possible.",
    "MUST remove [@AssumeCrossModuleTermination] or justify.",
);
pub const FORALL_WITHOUT_BODY: Description = describe(
    "Definition contains [forall] statement with no body.",
    "Provide a body.",
    "MUST provide a body.",
);
pub const LOOP_WITHOUT_BODY: Description = describe(
    "Definition contains loop with no body.",
    "Provide a body.",
    "MUST provide a body.",
);
const CONCURRENT_READS: Description = explicit(
    "Reads clause has [{:assume_concurrent}] attribute.",
    "Manually review and test in a concurrent setting.",
    "MUST manually review and test in a concurrent setting.",
);
const CONCURRENT_MODIFIES: Description = explicit(
    "Modifies clause has [{:assume_concurrent}] attribute.",
    "Manually review and test in a concurrent setting.",
    "MUST manually review and test in a concurrent setting.",
);
const GHOST_WITHOUT_BODY: Description = describe(
    "Ghost declaration has no body and has an ensures clause.",
    "Provide a body or add [{:axiom}].",
    "MUST provide a body or add [{:axiom}].",
);
const COMPILED_WITHOUT_BODY: Description = describe(
    "Compiled declaration has no body and has an ensures clause.",
    "Provide a body or add [{:axiom}].",
    "SHOULD provide a body or add [{:axiom}].",
);
pub const ASSERT_ONLY: Description = explicit(
    "Assertion has explicit temporary [{:only}] attribute.",
    "Remove the [{:only}] attribute.",
    "MUST remove the [{:only}] attribute.",
);
const MEMBER_ONLY: Description = explicit(
    "Member has explicit temporary [@VerifyOnly] attribute.",
    "Remove the [@VerifyOnly] attribute.",
    "MUST remove the [@VerifyOnly] attribute.",
);

/// Marks the code in a text of a [`Description`].
fn mark_code(text: &str, begin: &str, end: &str) -> String {
    text.replace('[', begin).replace(']', end)
}

/// A declaration with its assumptions.
#[allow(clippy::struct_excessive_bools)]
struct Entry {
    module: usize,
    /// The enclosing type; none for a type, and for a member outside of a type.
    owner: Option<String>,
    is_type: bool,
    has_members: bool,
    name: String,
    at: Span,
    is_ghost: bool,
    is_axiom: bool,
    is_extern: bool,
    findings: Vec<Finding>,
    /// The findings with those that an explicit assumption hides.
    all_findings: Vec<Finding>,
}

impl Entry {
    fn new(module: usize, name: &Ident, attrs: &[Attribute]) -> Self {
        let is_axiom = has(attrs, "axiom", "Axiom");
        let mut findings = Vec::new();
        if is_axiom {
            findings.push((name.span, &AXIOM));
        }
        if is_false(attrs, "verify", "Verify") {
            findings.push((name.span, &VERIFY_FALSE));
        }
        Self {
            module,
            owner: None,
            is_type: false,
            has_members: false,
            name: name.name.clone(),
            at: name.span,
            is_ghost: false,
            is_axiom,
            is_extern: is_extern(attrs),
            findings,
            all_findings: Vec::new(),
        }
    }

    fn add(&mut self, is_present: bool, description: &'static Description) {
        if is_present {
            self.findings.push((self.at, description));
        }
    }

    fn warnings(&self) -> impl Iterator<Item = (Span, String)> {
        self.findings.iter().map(|(at, description)| {
            let issue = mark_code(description.issue, "`", "`");
            let mitigation = mark_code(description.mitigation, "`", "`");
            let name = &self.name;
            let message = format!("{name}: {issue} Possible mitigation: {mitigation}");
            (*at, message)
        })
    }
}

fn has(attrs: &[Attribute], name: &str, at_name: &str) -> bool {
    (attrs.iter()).any(|attr| attr.name == if attr.is_at_attr { at_name } else { name })
}

fn is_extern(attrs: &[Attribute]) -> bool {
    has(attrs, "extern", "Extern")
}

fn is_false(attrs: &[Attribute], name: &str, at_name: &str) -> bool {
    (attrs.iter())
        .find(|attr| attr.name == if attr.is_at_attr { at_name } else { name })
        .is_some_and(|attr| matches!(&attr.args[..], [Expr::BoolLit(false, _)]))
}

struct Module {
    /// Empty for the default module.
    path: Vec<String>,
    is_concrete: bool,
}

struct Auditor<'a> {
    resolved: &'a ResolvedProgram,
    sources: &'a SourceMap,
    modules: Vec<Module>,
    entries: Vec<Entry>,
}

/// Run the `bayleaf audit` command.
pub fn run_audit(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let program = match load_and_parse(opts, stdin_override, stdout, "<input>") {
        Ok(p) => p,
        Err(exit) => return exit,
    };
    let resolved = match resolve_loaded(&program, opts, stdout) {
        Ok(resolved) => resolved,
        Err(exit) => return exit,
    };
    let format = opts.audit_report_format.or_else(|| {
        let file = opts.audit_report_file.as_deref()?;
        match file.extension()?.to_str()? {
            "html" => Some(AuditReportFormat::Html),
            "md" => Some(AuditReportFormat::MarkdownTable),
            "txt" => Some(AuditReportFormat::Text),
            _ => None,
        }
    });
    if let (Some(file), None) = (&opts.audit_report_file, format) {
        let error = format!(
            "(0,-1): Error: Unsupported extension on report filename: {}, using plain text. Supported extensions are: .html, .md, .txt",
            file.display()
        );
        // Dafny makes its auditor two times.
        let _ = writeln!(stdout, "{error}\n{error}");
        return fail(stdout);
    }
    let (modules, entries) = find_assumptions(&program, &resolved);
    let mut errors = Vec::new();
    if let Some(format) = format {
        let report = match format {
            AuditReportFormat::Html => render_html(&modules, &entries),
            AuditReportFormat::MarkdownTable => render_markdown(&modules, &entries),
            AuditReportFormat::MarkdownIetf => render_ietf(&modules, &entries),
            AuditReportFormat::Text => render_text(&entries, &program.sources, opts),
        };
        match &opts.audit_report_file {
            None => {
                let _ = writeln!(stdout, "{report}");
            }
            Some(file) if opts.audit_compare_report => {
                errors.extend(compare_report(file, &report));
            }
            Some(file) => {
                if let Err(error) = write_file_creating_parents(file, &report) {
                    errors.push(format!("cannot write {}: {error}", file.display()));
                }
            }
        }
    } else {
        for (at, message) in entries.iter().flat_map(Entry::warnings) {
            let warning =
                Diagnostic::warning(at, message).with_refining_module(&resolved.refining_modules);
            write_diagnostic(&warning, &program.sources, opts, stdout);
        }
    }
    for error in &errors {
        let _ = writeln!(stdout, "(0,-1): Error: {error}");
    }
    let count: usize = entries.iter().map(|entry| entry.findings.len()).sum();
    let _ = writeln!(stdout, "Dafny auditor completed with {count} findings");
    if !errors.is_empty() {
        return fail(stdout);
    }
    let _ = stdout.write_all(format_resolve_success_summary().as_bytes());
    ExitValue::Success
}

fn fail(stdout: &mut impl io::Write) -> ExitValue {
    let _ = stdout.write_all(format_resolve_success_summary().as_bytes());
    let _ = writeln!(
        stdout,
        "Returning exit code DAFNY_ERROR because errors were found"
    );
    ExitValue::DafnyError
}

/// Returns an error if the text of `file` is not `report`.
fn compare_report(file: &Path, report: &str) -> Option<String> {
    let name = file.display();
    match fs::read(file) {
        Ok(text) if text == report.as_bytes() => None,
        Ok(_) => {
            let expected = format!("{name}.expect");
            let error = fs::write(&expected, report).err();
            Some(error.map_or_else(
                || format!("Given report file ({name}) does not match text generated (and saved in {expected})."),
                |error| format!("cannot write {expected}: {error}"),
            ))
        }
        Err(error) => {
            let path = std::path::absolute(file).unwrap_or_else(|_| file.to_owned());
            let reason = match error.kind() {
                io::ErrorKind::NotFound
                    if file
                        .parent()
                        .is_none_or(|dir| dir.as_os_str().is_empty() || dir.is_dir()) =>
                {
                    format!("Could not find file '{}'.", path.display())
                }
                io::ErrorKind::NotFound => {
                    format!("Could not find a part of the path '{}'.", path.display())
                }
                _ => error.to_string(),
            };
            Some(format!("I/O exception trying to read {name} ({reason})."))
        }
    }
}

fn find_assumptions(
    program: &LoadedProgram,
    resolved: &ResolvedProgram,
) -> (Vec<Module>, Vec<Entry>) {
    let programs: Vec<_> = (program.loaded.units.iter())
        .map(|unit| resolved.with_inherited(&unit.program))
        .collect();
    let top: Vec<&TopDecl> = programs.iter().flat_map(|program| &program.decls).collect();
    let mut found = Vec::new();
    find_modules(&top, &[], &mut found);
    let mut auditor = Auditor {
        resolved,
        sources: &program.sources,
        modules: Vec::new(),
        entries: Vec::new(),
    };
    for name in &resolved.module_order {
        let is_named = |module: &&(Vec<String>, &ModuleDecl)| {
            module.1.name.last().is_some_and(|last| last.span == *name)
        };
        if let Some((path, module)) = found.iter().find(is_named) {
            auditor.modules.push(Module {
                path: path.clone(),
                is_concrete: !module.is_abstract && !module.is_replaceable,
            });
            auditor.module(&module.decls.iter().collect::<Vec<_>>());
        }
    }
    auditor.modules.push(Module {
        path: Vec::new(),
        is_concrete: true,
    });
    auditor.module(&top);
    (auditor.modules, auditor.entries)
}

/// Finds all modules in `decls` with their full names.
fn find_modules<'a>(
    decls: &[&'a TopDecl],
    path: &[String],
    found: &mut Vec<(Vec<String>, &'a ModuleDecl)>,
) {
    for decl in decls {
        if let TopDecl::Module(module) = decl {
            let names = module.name.iter().map(|name| name.name.clone());
            let path: Vec<String> = path.iter().cloned().chain(names).collect();
            find_modules(&module.decls.iter().collect::<Vec<_>>(), &path, found);
            found.push((path, module));
        }
    }
}

impl Auditor<'_> {
    /// The parts of one module. Its members outside of a type come before its types.
    fn module(&mut self, decls: &[&TopDecl]) {
        for decl in decls {
            self.member(None, decl);
        }
        for decl in decls {
            self.type_decl(decl);
        }
    }

    fn is_included(&self, at: Span) -> bool {
        let file: FileId = at.file.source();
        self.resolved.included_files.contains(&file)
    }

    fn push(&mut self, mut entry: Entry) {
        entry.all_findings.clone_from(&entry.findings);
        if entry.findings.iter().any(|(_, found)| found.is_explicit) {
            entry.findings.retain(|(_, found)| found.is_explicit);
        }
        if !entry.findings.is_empty() {
            self.entries.push(entry);
        }
    }

    fn type_decl(&mut self, decl: &TopDecl) {
        let (name, attrs, members): (_, _, &[TopDecl]) = match decl {
            TopDecl::Datatype(d) => (&d.name, &d.attrs, &d.members),
            TopDecl::Class(d) => (&d.name, &d.attrs, &d.members),
            TopDecl::Trait(d) => (&d.name, &d.attrs, &d.members),
            TopDecl::TypeDecl(d) => (&d.name, &d.attrs, &d.members),
            TopDecl::Newtype(d) => (&d.name, &d.attrs, &d.members),
            TopDecl::Iterator(d) => (&d.name, &d.attrs, &[]),
            _ => return,
        };
        let mut entry = Entry::new(self.modules.len() - 1, name, attrs);
        entry.is_type = true;
        entry.has_members = !matches!(decl, TopDecl::TypeDecl(d) if d.rhs.is_some());
        entry.is_ghost = matches!(decl, TopDecl::Datatype(_));
        let is_cross_module = has(
            attrs,
            "AssumeCrossModuleTermination",
            "AssumeCrossModuleTermination",
        );
        entry.add(
            entry.has_members && is_cross_module,
            &CROSS_MODULE_TERMINATION,
        );
        let is_trait = matches!(decl, TopDecl::Trait(_));
        entry.add(
            is_trait && is_false(attrs, "termination", "Termination"),
            &TERMINATION_FALSE,
        );
        if let TopDecl::Iterator(d) = decl
            && !self.is_included(d.name.span)
        {
            entry.findings.extend(body_findings(decl, self.sources));
        }
        self.push(entry);
        if let TopDecl::Iterator(d) = decl {
            self.iterator_members(d);
        }
        for member in members {
            self.member(Some(&name.name), member);
        }
    }

    /// Dafny generates these members with `{:axiom}`.
    fn iterator_members(&mut self, iterator: &IteratorDecl) {
        if self.is_included(iterator.name.span) {
            return;
        }
        for name in ["_ctor", "Valid", "MoveNext"] {
            self.push(Entry {
                module: self.modules.len() - 1,
                owner: Some(iterator.name.name.clone()),
                is_type: false,
                has_members: false,
                name: name.to_owned(),
                at: iterator.name.span,
                is_ghost: name == "Valid",
                is_axiom: true,
                is_extern: false,
                findings: vec![(iterator.name.span, &AXIOM)],
                all_findings: Vec::new(),
            });
        }
    }

    fn member(&mut self, owner: Option<&str>, member: &TopDecl) {
        let entries = match member {
            TopDecl::Function(d) if !self.is_included(d.name.span) => {
                vec![self.function(d, member)]
            }
            TopDecl::Method(d) => {
                let name_span = d.name.as_ref().map_or(d.span, |n| n.span);
                if self.is_included(name_span) {
                    return;
                }
                vec![self.method(d, member)]
            }
            TopDecl::Const(d) if !self.is_included(d.name.span) => {
                vec![(self.plain_member(&d.name, &d.attrs), d.is_ghost)]
            }
            TopDecl::Field(d) => (d.names.iter())
                .filter(|(name, _)| !self.is_included(name.span))
                .map(|(name, _)| (self.plain_member(name, &d.attrs), d.is_ghost))
                .collect(),
            _ => return,
        };
        for (entry, is_ghost) in entries {
            if !self.is_included(entry.at) {
                self.push(Entry {
                    owner: owner.map(str::to_owned),
                    is_ghost,
                    ..entry
                });
            }
        }
    }

    fn plain_member(&self, name: &Ident, attrs: &[Attribute]) -> Entry {
        let mut entry = Entry::new(self.modules.len() - 1, name, attrs);
        entry.add(has(attrs, "only", "VerifyOnly"), &MEMBER_ONLY);
        entry
    }

    /// The assumptions about the contract, first about a body that is not there.
    fn contract(&self, entry: &mut Entry, has_body: bool, specs: &[SpecClause], is_ghost: bool) {
        let is_concrete = self.modules.last().is_some_and(|module| module.is_concrete);
        let has_ensures = self.resolved.subset_outputs.contains(&entry.at)
            || (specs.iter()).any(|spec| matches!(spec, SpecClause::Ensures { .. }));
        let without_body = if is_ghost {
            &GHOST_WITHOUT_BODY
        } else {
            &COMPILED_WITHOUT_BODY
        };
        entry.add(
            !has_body && has_ensures && is_concrete && !entry.is_extern && !entry.is_axiom,
            without_body,
        );
    }

    fn extern_contract(&self, entry: &mut Entry, specs: &[SpecClause]) {
        let has_ensures = self.resolved.subset_outputs.contains(&entry.at)
            || (specs.iter()).any(|spec| matches!(spec, SpecClause::Ensures { .. }));
        let has_requires = self.resolved.subset_inputs.contains(&entry.at)
            || (specs.iter()).any(|spec| matches!(spec, SpecClause::Requires { .. }));
        let is_checked = entry.is_extern && !entry.is_axiom;
        entry.add(is_checked && has_ensures, &EXTERN_ENSURES);
        entry.add(is_checked && has_requires, &EXTERN_REQUIRES);
    }

    fn function(&self, d: &FunctionDecl, member: &TopDecl) -> (Entry, bool) {
        let is_ghost = d.is_ghost
            || !matches!(
                d.kind,
                FunctionKind::Function
                    | FunctionKind::FunctionMethod
                    | FunctionKind::Predicate
                    | FunctionKind::PredicateMethod
            );
        let mut entry = self.plain_member(&d.name, &d.attrs);
        self.contract(&mut entry, d.body.is_some(), &d.specs, is_ghost);
        entry.add(entry.is_extern, &EXTERN_FUNCTION);
        self.extern_contract(&mut entry, &d.specs);
        entry.findings.extend(body_findings(member, self.sources));
        (entry, is_ghost)
    }

    fn method(&self, d: &MethodDecl, member: &TopDecl) -> (Entry, bool) {
        let is_ghost =
            d.is_ghost || !matches!(d.kind, MethodKind::Method | MethodKind::Constructor);
        let constructor = Ident {
            name: "_ctor".to_owned(),
            span: d.span,
        };
        let mut entry = self.plain_member(d.name.as_ref().unwrap_or(&constructor), &d.attrs);
        self.contract(&mut entry, d.body.is_some(), &d.specs, is_ghost);
        self.extern_contract(&mut entry, &d.specs);
        let is_concurrent =
            |attrs: &[Attribute]| has(attrs, "assume_concurrent", "AssumeConcurrent");
        let reads = |spec: &SpecClause| matches!(spec, SpecClause::Reads { attrs, .. } if is_concurrent(attrs));
        let modifies = |spec: &SpecClause| matches!(spec, SpecClause::Modifies { attrs, .. } if is_concurrent(attrs));
        entry.add(d.specs.iter().any(reads), &CONCURRENT_READS);
        entry.add(d.specs.iter().any(modifies), &CONCURRENT_MODIFIES);
        entry.add(is_nonterminating(&d.specs), &NONTERMINATING);
        entry.findings.extend(body_findings(member, self.sources));
        (entry, is_ghost)
    }
}

fn render_rows(
    modules: &[Module],
    entries: &[Entry],
    [begin, separator, end]: [&str; 3],
    code: [&str; 2],
) -> String {
    let word = |value: bool| if value { "True" } else { "False" }.to_owned();
    let mut rows = String::new();
    for entry in entries {
        let path = modules.get(entry.module).map(|module| &module.path);
        let names: Vec<&str> = (path.into_iter().flatten())
            .chain(&entry.owner)
            .chain([&entry.name])
            .map(String::as_str)
            .collect();
        for (_, description) in &entry.findings {
            let cells = [
                names.join("."),
                word(!entry.is_ghost),
                word(entry.is_axiom),
                word(entry.is_extern),
                mark_code(description.issue, code[0], code[1]),
                mark_code(description.mitigation, code[0], code[1]),
            ];
            let _ = writeln!(rows, "{begin}{}{end}", cells.join(separator));
        }
    }
    rows
}

fn render_markdown(modules: &[Module], entries: &[Entry]) -> String {
    let rows = render_rows(modules, entries, ["| ", " | ", " |"], ["`", "`"]);
    format!(
        "|Name|Compiled|Explicit Assumption|Extern|Issue|Mitigation|\n|----|--------|-------------------|------|-----|----------|\n{rows}"
    )
}

fn render_html(modules: &[Module], entries: &[Entry]) -> String {
    let rows = render_rows(
        modules,
        entries,
        ["<tr><td>", "</td><td>", "</td></tr>"],
        ["<code>", "</code>"],
    );
    let table = format!(
        "<tr><th>Name</th><th>Compiled</th><th>Explicit Assumption</th><th>Extern</th><th>Issue</th><th>Mitigation</th></tr>\n{rows}"
    );
    TEMPLATE.replace("{{TABLE}}\n", &table)
}

fn render_ietf(modules: &[Module], entries: &[Entry]) -> String {
    let mut text = String::new();
    let mut done = Vec::new();
    // A module without a member, or a type that can have members, is not in the report.
    for entry in entries.iter().filter(|e| !e.is_type || e.has_members) {
        if done.contains(&entry.module) {
            continue;
        }
        done.push(entry.module);
        let name = modules.get(entry.module).and_then(|m| m.path.last());
        let _ = match name {
            Some(name) => writeln!(text, "# Module `{name}`"),
            None => writeln!(text, "# Default module"),
        };
        let mut heading: Option<Option<&str>> = None;
        for entry in entries.iter().filter(|e| e.module == entry.module) {
            let ty = if entry.is_type {
                Some(entry.name.as_str())
            } else {
                entry.owner.as_deref()
            };
            if heading != Some(ty) {
                let _ = match ty {
                    Some(name) => writeln!(text, "\n## Type `{name}`"),
                    None => writeln!(text, "\n## Top level"),
                };
                heading = Some(ty);
            }
            if !entry.is_type {
                let _ = writeln!(text, "\n### Member `{}`", entry.name);
            }
            for (_, description) in &entry.all_findings {
                let issue = mark_code(description.issue, "`", "`");
                let mitigation = mark_code(description.mitigation_ietf, "`", "`");
                let _ = writeln!(text, "\n* {issue} {mitigation}");
            }
        }
    }
    text
}

fn render_text(entries: &[Entry], sources: &SourceMap, opts: &DafnyOptions) -> String {
    let mut text = String::new();
    for entry in entries {
        let at = format_location(entry.at, sources, opts.use_basename_for_filename);
        for (_, message) in entry.warnings() {
            let _ = writeln!(text, "{at}:{message}");
        }
    }
    text
}
