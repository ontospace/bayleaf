//! `--expected-coverage-report`: marks the lines of the program as reachable or not, in HTML.

use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use bayleaf_core::{SourceFile, SourceMap};
use bayleaf_syntax::{LoadedUnit, TopDecl};

const STYLE: &str = include_str!("coverage.css");
const TITLE: &str = "Expected Test Coverage";
const SUFFIX: &str = "_tests_expected.html";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Label {
    Covered,
    NotCovered,
    Partial,
}

const LABELS: [Label; 3] = [Label::Covered, Label::NotCovered, Label::Partial];

impl Label {
    fn class(self) -> &'static str {
        match self {
            Self::Covered => "fc",
            Self::NotCovered => "nc",
            Self::Partial => "pc",
        }
    }
}

struct Module {
    name: String,
    /// The numbers of the first and the last line of which the first column is in the module.
    lines: (u32, u32),
}

struct File {
    /// The path of the source as Dafny prints it in the states.
    shown: String,
    uri: String,
    text: String,
    modules: Vec<Module>,
    labels: BTreeMap<u32, Label>,
}

/// The source files of a report. Take them before the program is rewritten.
#[derive(Default)]
pub struct CoverageReport {
    files: Vec<File>,
}

impl CoverageReport {
    /// `shown` has the same files as `sources`, with the paths that are in the output.
    pub fn new(units: &[LoadedUnit], sources: &SourceMap, shown: &SourceMap) -> Self {
        let mut files = Vec::new();
        let (roots, included): (Vec<_>, Vec<_>) = units.iter().partition(|u| u.is_root);
        for unit in roots.into_iter().chain(included) {
            let (Some(file), Some(shown)) = (sources.get(unit.file_id), shown.get(unit.file_id))
            else {
                continue;
            };
            if unit.program.decls.is_empty() {
                continue;
            }
            let mut modules = Vec::new();
            collect_modules(&unit.program.decls, "", file, &mut modules);
            modules.sort_by(|a, b| a.name.cmp(&b.name));
            let path = fs::canonicalize(&file.path).unwrap_or_else(|_| file.path.clone());
            files.push(File {
                shown: shown.display_path(false),
                uri: format!("file://{}", path.display()),
                text: file.text.clone(),
                modules,
                labels: BTreeMap::new(),
            });
        }
        Self { files }
    }

    /// `states` are the printed states, each with its verdict.
    pub(super) fn add_states<'a>(&mut self, states: impl Iterator<Item = (&'a str, bool)>) {
        let states: Vec<(&str, bool)> = states
            .map(|(state, covered)| (state.rsplit_once('#').map_or(state, |(s, _)| s), covered))
            .collect();
        // The two branches of an expression can have the same position. One is enough.
        let reached = states.iter().filter(|s| s.1).map(|s| s.0);
        let reached: HashSet<&str> = reached.collect();
        for &(state, _) in &states {
            let covered = reached.contains(state);
            let Some((file, line)) = position(state) else {
                continue;
            };
            let Some(file) = self.files.iter_mut().find(|f| f.shown == file) else {
                continue;
            };
            let new = if covered {
                Label::Covered
            } else {
                Label::NotCovered
            };
            file.labels
                .entry(line)
                .and_modify(|old| {
                    if *old != new {
                        *old = Label::Partial;
                    }
                })
                .or_insert(new);
        }
    }

    /// Record coverage for a single source line identified by display path.
    pub fn add_line_label(&mut self, display_path: &str, line: u32, covered: bool) {
        let Some(file) = self.files.iter_mut().find(|f| f.shown == display_path) else {
            return;
        };
        let new = if covered {
            Label::Covered
        } else {
            Label::NotCovered
        };
        file.labels
            .entry(line)
            .and_modify(|old| {
                if *old != new {
                    *old = Label::Partial;
                }
            })
            .or_insert(new);
    }

    /// Write the report to a new directory in `directory`, which has the time as its name.
    pub fn write(&self, directory: &Path, stdout: &mut impl io::Write) -> io::Result<()> {
        self.write_with_options(directory, TITLE, SUFFIX, false, stdout)
    }

    /// Write the report with a custom title, filename suffix, and optional timestamp directory.
    pub fn write_with_options(
        &self,
        directory: &Path,
        title: &str,
        suffix: &str,
        no_timestamp: bool,
        stdout: &mut impl io::Write,
    ) -> io::Result<()> {
        let session = if no_timestamp {
            directory.to_path_buf()
        } else {
            let now = SystemTime::now().duration_since(UNIX_EPOCH);
            let seconds = now.map_or(0, |d| d.as_secs());
            let local = seconds.saturating_add_signed(local_offset().unwrap_or(0));
            directory.join(session_name(local))
        };
        fs::create_dir_all(&session)?;
        if self.files.is_empty() {
            return writeln!(
                stdout,
                "(0,-1): Warning: No coverage data found in the reports."
            );
        }
        let resources = session.join(".resources");
        fs::create_dir_all(&resources)?;
        fs::write(resources.join("coverage.css"), STYLE)?;
        let places = self.places();
        for (file, (folder, name)) in self.files.iter().zip(&places) {
            let target = session.join(folder);
            fs::create_dir_all(&target)?;
            let depth = Path::new(folder).components().count();
            let root = if depth == 0 {
                ".".to_owned()
            } else {
                vec![".."; depth].join("/")
            };
            fs::write(
                target.join(format!("{name}{suffix}")),
                page(file, name, &root, title, suffix),
            )?;
        }
        fs::write(
            session.join(format!("index{suffix}")),
            self.index(&places, title, suffix),
        )
    }

    /// The folder in the report and the name of each file. Files keep only the part of their path
    /// that is not common to all of them.
    fn places(&self) -> Vec<(String, String)> {
        let split: Vec<(String, String)> = self
            .files
            .iter()
            .map(|f| {
                let (folder, name) = f.uri.rsplit_once('/').unwrap_or(("", &f.uri));
                // Dafny takes the length of the folder after it made one slash of `///`.
                (folder.replacen("///", "/", 1), name.to_owned())
            })
            .collect();
        let uris: Vec<Vec<char>> = self.files.iter().map(|f| f.uri.chars().collect()).collect();
        let shortest = split.iter().map(|(f, _)| f.chars().count()).min();
        let common = (0..shortest.unwrap_or(0))
            .take_while(|&i| uris.windows(2).all(|w| w[0].get(i) == w[1].get(i)))
            .count();
        split
            .into_iter()
            .map(|(folder, name)| {
                let rest: String = folder.chars().skip(common).collect();
                (rest.trim_start_matches('/').to_owned(), name)
            })
            .collect()
    }

    fn index(&self, places: &[(String, String)], title: &str, suffix: &str) -> String {
        let mut body = Vec::new();
        for (file, (folder, name)) in self.files.iter().zip(places) {
            let path = PathBuf::from(folder).join(name);
            let path = path.display();
            let count = |lines: (u32, u32)| {
                LABELS.map(|label| {
                    let in_range = file.labels.range(lines.0..=lines.1.max(lines.0));
                    in_range.filter(|(_, l)| **l == label).count()
                })
            };
            body.push(row(
                &format!("<a href = \"{path}{suffix}\"class = \"el_package\">{path}</a>"),
                "All modules",
                &count((0, u32::MAX)).map(|n| n.to_string()),
            ));
            for module in &file.modules {
                body.push(row(
                    "",
                    &module.name,
                    &count(module.lines).map(|n| n.to_string()),
                ));
            }
        }
        let total = LABELS.map(|label| {
            let all = self.files.iter().flat_map(|f| f.labels.values());
            all.filter(|l| **l == label).count().to_string()
        });
        let columns = [
            "Lines fully covered",
            "Lines not covered",
            "Lines partially covered",
        ];
        format!(
            r#"<?xml version="1.0" encoding="utf-8"?>
<!DOCTYPE html PUBLIC "-//W3C//DTD XHTML 1.0 Strict//EN" "http://www.w3.org/TR/xhtml1/DTD/xhtml1-strict.dtd">
<html
        xmlns="http://www.w3.org/1999/xhtml" lang="en" xml:lang="en">
<head>
    <meta http-equiv="Content-Type" content="text/html; charset=utf-8" />
    <link rel="stylesheet" href=".resources/coverage.css" type="text/css" />
    <title>{title}</title>
</head>
<body>
<div class="menu" id="menu">
    
</div>
<h1>{title}</h1>
<table class="coverage" cellspacing="0" id="coveragetable">
    <thead>
    {header}
    </thead>
    <tfoot>
    {footer}
    </tfoot>
    <tbody>
    {body}
    </tbody>
</table>
{FOOTER}"#,
            header = row("File", "Module", &columns.map(str::to_owned)),
            footer = row("Total", "", &total),
            body = body.join("\n"),
        )
    }
}

const FOOTER: &str = r#"<div class="footer">
    <span class="right">
        Created with 
        <a href="https://github.com/dafny-lang/dafny">Dafny</a>
    </span>
</div>
</body>
</html>"#;

fn row(file: &str, module: &str, counts: &[String; 3]) -> String {
    let mut out = String::from("<tr>\n");
    for cell in [file, module] {
        let _ = writeln!(out, "\t<td class=\"name\">{cell}</td>");
    }
    for cell in counts {
        let _ = writeln!(out, "\t<td class=\"ctr2\">{cell}</td>");
    }
    out.push_str("</tr>\n");
    out
}

/// The program text, with a mark at each line where the label changes.
fn page(file: &File, name: &str, root: &str, title: &str, suffix: &str) -> String {
    let mut code = String::from("<span class=\"na\" id=\"1:1\">");
    let mut last = "na";
    for (line, number) in file.text.split('\n').zip(1..) {
        // A label is a property of the characters, so an empty line does not end a span.
        if !line.is_empty() {
            let class = file.labels.get(&number).map_or("na", |l| l.class());
            if class != last {
                let _ = write!(code, "</span><span class=\"{class}\" id=\"{number}:1\">");
                last = class;
            }
        }
        code.push_str(line);
        code.push('\n');
    }
    code.push_str("</span>");
    format!(
        r#"<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE html PUBLIC "-//W3C//DTD XHTML 1.0 Strict//EN" "http://www.w3.org/TR/xhtml1/DTD/xhtml1-strict.dtd">
<html
        xmlns="http://www.w3.org/1999/xhtml" lang="en">
<head>
    <meta http-equiv="Content-Type" content="text/html;charset=UTF-8"/>
    <link rel="stylesheet" href="{root}/.resources/coverage.css" type="text/css"/>
    <title>{name}, {title}</title>
</head>
<body onload="window['PR_TAB_WIDTH']=4">
<div class="menu" id="menu">
    <a href="{root}/index{suffix}">Index</a>
    
</div>
<h1>{name}, {title}</h1>
<h1 hidden>{uri}</h1>
<pre class="source lang-java linenums">
{code}</pre>
{FOOTER}"#,
        uri = file.uri,
    )
}

fn collect_modules(decls: &[TopDecl], prefix: &str, file: &SourceFile, out: &mut Vec<Module>) {
    for decl in decls {
        let TopDecl::Module(module) = decl else {
            continue;
        };
        let names: Vec<&str> = module.name.iter().map(|n| n.name.as_str()).collect();
        let name = format!("{prefix}{}", names.join("."));
        let start = file.line_col(module.span.start);
        let first = start.line + u32::from(start.col_one_based > 1);
        let last = file.line_col(module.span.end).line;
        collect_modules(&module.decls, &format!("{name}."), file, out);
        out.push(Module {
            name,
            lines: (first, last),
        });
    }
}

/// The path and the line number in `path(line,column)...`.
fn position(state: &str) -> Option<(&str, u32)> {
    let (before, _) = state.rsplit_once(')')?;
    let (path, position) = before.rsplit_once('(')?;
    let (line, _) = position.split_once(',')?;
    Some((path, line.parse().ok()?))
}

/// The number of seconds from the time in UTC to the local time. The standard library cannot give it.
fn local_offset() -> Option<i64> {
    let output = Command::new("date").arg("+%z").output().ok()?;
    let text = String::from_utf8(output.stdout).ok()?;
    let offset: i64 = text.trim().parse().ok()?;
    Some((offset / 100 * 60 + offset % 100) * 60)
}

/// The time as `year-day-month--hour-minute-second`.
fn session_name(seconds: u64) -> String {
    let (days, time) = (seconds / 86_400, seconds % 86_400);
    let is_leap = |y: u64| y.is_multiple_of(4) && (!y.is_multiple_of(100) || y.is_multiple_of(400));
    let mut year = 1970;
    let mut day = days;
    while day >= 365 + u64::from(is_leap(year)) {
        day -= 365 + u64::from(is_leap(year));
        year += 1;
    }
    let february = 28 + u64::from(is_leap(year));
    let mut month = 1;
    for length in [31, february, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31] {
        if day < length {
            break;
        }
        day -= length;
        month += 1;
    }
    format!(
        "{year:04}-{:02}-{month}--{:02}-{:02}-{:02}",
        day + 1,
        time / 3600,
        time / 60 % 60,
        time % 60
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_directory_has_the_day_before_the_month() {
        assert_eq!(session_name(0), "1970-01-1--00-00-00");
        assert_eq!(session_name(951_868_799), "2000-29-2--23-59-59");
        assert_eq!(session_name(1_798_144_862), "2026-24-12--20-41-02");
    }

    #[test]
    fn a_state_with_a_suffix_has_a_position() {
        assert_eq!(
            position("a(1)/b.dfy(12,3):initialstate"),
            Some(("a(1)/b.dfy", 12))
        );
        assert_eq!(position("no position"), None);
    }
}
