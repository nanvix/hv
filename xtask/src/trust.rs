//! `cargo xtask trust-report`: the inventory of what the verified crates trust rather than prove,
//! checked against docs/TRUSTED.md (docs/PLAN.md section 6.4).

mod scan;

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, ensure};

use self::scan::{Finding, scan};
use crate::workspace::{self, Package, Workspace};

pub fn run(workspace: &Workspace) -> Result<()> {
    let findings = inventory(workspace)?;
    let trusted = workspace.root.join("docs").join("TRUSTED.md");
    // Until the file exists, nothing is listed.
    let entries = fs::read_to_string(trusted).map_or_else(|_| Vec::new(), |text| entries(&text));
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
    let (trusted, stale) = (findings.len() - calls, stale.len());
    println!("{trusted} trusted items, {unlisted} unlisted; {stale} stale TRUSTED.md entries");
    ensure!(
        calls == 0,
        "assume and admit aren't allowed on main: {calls} found"
    );
    ensure!(
        unlisted == 0 && stale == 0,
        "docs/TRUSTED.md doesn't match the code: add an entry for each UNLISTED item, and fix or \
         remove each STALE entry"
    );
    Ok(())
}

/// The trust annotations of the verified crates, each with its repository-relative file.
fn inventory(workspace: &Workspace) -> Result<Vec<(String, Finding)>> {
    let verified = workspace.packages.iter().filter(|package| package.verified);
    let findings = verified.map(|package| findings(workspace, package));
    Ok(findings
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
/// columns.
fn entries(markdown: &str) -> Vec<(String, String)> {
    let mut entries = Vec::new();
    // Inside a table: the Item and Location columns, if it has them.
    let mut table = None;
    for line in markdown.lines() {
        let Some(row) = line.trim().strip_prefix('|') else {
            table = None;
            continue;
        };
        let cells: Vec<_> = (row.trim_end_matches('|').split('|'))
            .map(|cell| cell.trim().replace('`', ""))
            .collect();
        let column = |name: &str| {
            cells
                .iter()
                .position(|cell| cell.eq_ignore_ascii_case(name))
        };
        match table {
            None => table = Some(column("item").zip(column("location"))),
            Some(Some((item, location))) => {
                if let (Some(item), Some(location)) = (cells.get(item), cells.get(location))
                    && !item.starts_with("---")
                {
                    entries.push((item.clone(), location.clone()));
                }
            }
            Some(None) => {}
        }
    }
    entries
}

#[cfg(test)]
mod tests;
