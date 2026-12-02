//! `cargo xtask trust-report`: the inventory of what the verified crates trust rather than prove,
//! checked against docs/TRUSTED.md (docs/PLAN.md section 6.4).

mod scan;

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::mem;
use std::path::Path;

use anyhow::{Context, Result, ensure};

use self::scan::{Finding, scan};
use crate::workspace::{self, Package, Workspace};

pub fn run(workspace: &Workspace) -> Result<()> {
    let findings = inventory(workspace)?;
    let trusted = workspace.root.join("docs").join("TRUSTED.md");
    // Until the file exists, nothing is listed. A file that exists but can't be read is an error:
    // the stale-entry check depends on it.
    let entries = match fs::read_to_string(&trusted) {
        Ok(text) => entries(&text),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Vec::new(),
        Err(error) => {
            return Err(error).with_context(|| format!("failed to read {}", trusted.display()));
        }
    };
    let (mut calls, mut unlisted) = (0, 0);
    for (location, Finding { kind, item, line }) in &findings {
        let status = if matches!(*kind, "assume" | "admit") {
            calls += 1;
            "FORBIDDEN"
        } else if entries.contains(&(item.clone(), location.clone())) {
            "listed"
        } else {
            unlisted += 1;
            "UNLISTED"
        };
        println!("{status:<9} {kind:<28} {item}  {location}:{line}");
    }
    // An entry for a Rust item (a path in a .rs file) must still match a finding, or else name the
    // module that the file defines, as the hardware models' entries do.
    let stale: Vec<_> = (entries.iter())
        .filter(|(item, location)| item.contains("::") && location.ends_with(".rs"))
        .filter(|(item, location)| {
            !findings
                .iter()
                .any(|(l, f)| f.item == *item && l == location)
        })
        .filter(|(item, location)| module_at(workspace, location).as_ref() != Some(item))
        .collect();
    for (item, location) in &stale {
        println!("{:<9} {item}  {location}", "STALE");
    }
    // Each trusted item has exactly one entry, which names its path and file. So no entry may
    // appear twice, and no two trusted items in one file may share a path: one row would stand for
    // both.
    let duplicates = repeated(entries.iter().map(|(item, location)| (item, location)));
    for ((item, location), count) in &duplicates {
        println!(
            "{:<9} {item}  {location}: listed {count} times",
            "DUPLICATE"
        );
    }
    let trusted_items = (findings.iter())
        .filter(|(_, finding)| !matches!(finding.kind, "assume" | "admit"))
        .map(|(location, finding)| (&finding.item, location));
    let shared = repeated(trusted_items);
    for ((item, location), count) in &shared {
        println!("{:<9} {item}  {location}: {count} trusted items", "SHARED");
    }
    let (trusted, stale) = (findings.len() - calls, stale.len());
    // The items that share an entry, and the rows beyond each entry's first.
    let sharing: usize = shared.iter().map(|(_, count)| count).sum();
    let extra: usize = duplicates.iter().map(|(_, count)| count - 1).sum();
    println!(
        "{trusted} trusted items, {unlisted} unlisted, {sharing} sharing an entry; {stale} stale \
         and {extra} duplicate TRUSTED.md rows"
    );
    ensure!(
        calls == 0,
        "assume and admit aren't allowed on main: {calls} found"
    );
    ensure!(
        unlisted == 0 && stale == 0 && duplicates.is_empty(),
        "docs/TRUSTED.md doesn't match the code: add an entry for each UNLISTED item, fix or \
         remove each STALE entry, and remove each DUPLICATE one"
    );
    ensure!(
        shared.is_empty(),
        "trusted items that SHARE a path in one file can't each have their own entry: rename \
         them, or move them apart"
    );
    Ok(())
}

/// The (item, location) pairs that `pairs` holds more than once, with their counts.
fn repeated<'a>(
    pairs: impl IntoIterator<Item = (&'a String, &'a String)>,
) -> Vec<((&'a String, &'a String), usize)> {
    let mut counts = BTreeMap::new();
    for pair in pairs {
        *counts.entry(pair).or_insert(0) += 1;
    }
    counts.into_iter().filter(|&(_, count)| count > 1).collect()
}

/// The trust annotations of the verified crates, each with its repository-relative file.
fn inventory(workspace: &Workspace) -> Result<Vec<(String, Finding)>> {
    let verified = workspace.packages.iter().filter(|package| package.verified);
    let per_crate = verified.map(|package| findings(workspace, package));
    Ok(per_crate
        .collect::<Result<Vec<_>>>()?
        .into_iter()
        .flatten()
        .collect())
}

/// The trust annotations of `package`, each with its repository-relative file.
pub fn findings(workspace: &Workspace, package: &Package) -> Result<Vec<(String, Finding)>> {
    let mut findings = Vec::new();
    let src = package.dir.join("src");
    for file in workspace::rust_files(&src)? {
        let module = module(&package.name, file.strip_prefix(&src)?);
        let source = fs::read_to_string(&file)
            .with_context(|| format!("failed to read {}", file.display()))?;
        let location = file.strip_prefix(&workspace.root)?.to_string_lossy();
        let location = location.replace('\\', "/");
        let found =
            scan(&source, &module).with_context(|| format!("failed to tokenize {location}"))?;
        findings.extend(found.into_iter().map(|finding| (location.clone(), finding)));
    }
    Ok(findings)
}

/// The module path of the file at `relative` in the `src` directory of the crate `package`.
fn module(package: &str, relative: &Path) -> Vec<String> {
    let mut module = vec![package.replace('-', "_")];
    let parts = relative.with_extension("");
    module.extend(parts.iter().map(|part| part.to_string_lossy().into_owned()));
    // lib.rs and main.rs are the crate root, and foo/mod.rs is the module foo.
    let last = module.last().map(String::as_str);
    if module.len() > 1 && matches!(last, Some("lib" | "main" | "mod")) {
        module.pop();
    }
    module
}

/// The path of the module that the existing file `location` (repository-relative) defines.
fn module_at(workspace: &Workspace, location: &str) -> Option<String> {
    let file = workspace.root.join(location);
    if !file.is_file() {
        return None;
    }
    workspace.packages.iter().find_map(|package| {
        let relative = file.strip_prefix(package.dir.join("src")).ok()?;
        Some(module(&package.name, relative).join("::"))
    })
}

/// The (item, location) pairs in the rows of the Markdown tables that have Item and Location
/// columns, outside code blocks and HTML comments.
fn entries(markdown: &str) -> Vec<(String, String)> {
    let mut entries = Vec::new();
    // Inside a table: the Item and Location columns, if it has them.
    let mut table = None;
    for line in live_lines(markdown) {
        let Some(cells) = cells(&line) else {
            table = None;
            continue;
        };
        let column = |name: &str| {
            cells
                .iter()
                .position(|cell| cell.eq_ignore_ascii_case(name))
        };
        // The delimiter row under the header, such as `---|:---:`.
        let delimiter =
            |cell: &str| !cell.is_empty() && cell.chars().all(|c| matches!(c, '-' | ':'));
        match table {
            None => table = Some(column("item").zip(column("location"))),
            Some(Some((item, location))) => {
                if let (Some(item), Some(location)) = (cells.get(item), cells.get(location))
                    && !delimiter(item)
                {
                    entries.push((item.clone(), location.clone()));
                }
            }
            Some(None) => {}
        }
    }
    entries
}

/// The lines of `markdown` that a reader sees: a line of a fenced code block becomes empty, and so
/// does the text of an HTML comment. An example or a commented-out row then lists nothing, and an
/// empty line ends a table, as the code block or comment does.
fn live_lines(markdown: &str) -> Vec<String> {
    let mut lines = Vec::new();
    // The fence of the open code block, and whether an HTML comment is open.
    let mut fence = None;
    let mut comment = false;
    for line in markdown.lines() {
        let start = line.trim_start();
        if let Some(open) = fence {
            if start.starts_with(open) {
                fence = None;
            }
            lines.push(String::new());
            continue;
        }
        if !comment && let Some(open) = ["```", "~~~"].into_iter().find(|f| start.starts_with(f)) {
            fence = Some(open);
            lines.push(String::new());
            continue;
        }
        let mut live = String::new();
        let mut rest = line;
        loop {
            let delimiter = if comment { "-->" } else { "<!--" };
            let Some(at) = rest.find(delimiter) else {
                if !comment {
                    live.push_str(rest);
                }
                break;
            };
            if !comment {
                live.push_str(&rest[..at]);
            }
            comment = !comment;
            rest = &rest[at + delimiter.len()..];
        }
        lines.push(live);
    }
    lines
}

/// The cells of `line` if it's a table row, without backticks: a row contains a `|`, its outer pipes
/// are optional, and `\|` is a pipe inside a cell.
fn cells(line: &str) -> Option<Vec<String>> {
    let line = line.trim();
    if !line.contains('|') {
        return None;
    }
    let line = line.strip_prefix('|').unwrap_or(line);
    let line = (line.strip_suffix('|'))
        .filter(|rest| !rest.ends_with('\\'))
        .unwrap_or(line);
    let mut cells = Vec::new();
    let mut cell = String::new();
    let mut chars = line.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' if chars.as_str().starts_with('|') => {
                chars.next();
                cell.push('|');
            }
            '|' => cells.push(mem::take(&mut cell)),
            c => cell.push(c),
        }
    }
    cells.push(cell);
    Some(
        cells
            .iter()
            .map(|cell| cell.trim().replace('`', ""))
            .collect(),
    )
}

#[cfg(test)]
mod tests;
