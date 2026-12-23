// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `cargo xtask margins`: one table of a tree's proof margins under several variants, beside another's,
//! from the shares that `cargo xtask verify --margins --save` wrote (docs/verification.md, "Budgets
//! and proof stability").

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use super::margins::LISTED;

/// The change of a function's share, in points, above which the table lists the function.
const MOVED: f64 = 2.0;

#[derive(clap::Args)]
pub struct Args {
    /// The directory of the shares: `branch/<variant>.tsv`, where <variant> is `default`,
    /// `seed-<n>`, or another name, and `base/<variant>.tsv` for the base, if it was measured
    dir: PathBuf,
}

/// One variant's shares, in % of the crate's budget: each crate's functions'.
type Shares = BTreeMap<String, BTreeMap<String, f64>>;

/// The shares by variant, in the order of the table's columns: the default seed, the other seeds by
/// number, and the rest.
type Variants = BTreeMap<(u32, String), Shares>;

pub fn run(args: &Args) -> Result<()> {
    let branch = read(&args.dir.join("branch"))?;
    let base = read(&args.dir.join("base"))?;
    print!("{}", table(&branch, &base));
    Ok(())
}

/// The shares in `dir`'s files, or none if there's no such directory.
fn read(dir: &Path) -> Result<Variants> {
    let mut variants = Variants::new();
    if !dir.exists() {
        return Ok(variants);
    }
    let failed = || format!("failed to read {}", dir.display());
    for entry in fs::read_dir(dir).with_context(failed)? {
        let path = entry?.path();
        let shares = parse(&fs::read_to_string(&path).with_context(failed)?);
        let shares = shares.with_context(|| format!("{} doesn't hold shares", path.display()))?;
        let name = path.file_stem().unwrap_or_default().to_string_lossy();
        variants.insert(variant(&name), shares);
    }
    Ok(variants)
}

/// The variant `name`, with its place among the columns.
fn variant(name: &str) -> (u32, String) {
    let place = match name.strip_prefix("seed-") {
        Some(seed) => seed.parse().unwrap_or(u32::MAX),
        None if name == "default" => 0,
        None => u32::MAX,
    };
    (place, name.to_owned())
}

/// The shares that `lines` holds, as [`super::margins::lines`] writes them.
fn parse(lines: &str) -> Option<Shares> {
    let mut shares = Shares::new();
    for line in lines.lines() {
        let (krate, share) = line.split_once('\t')?;
        let (function, percent) = share.split_once('\t')?;
        let functions = shares.entry(krate.to_owned()).or_default();
        functions.insert(function.to_owned(), percent.parse().ok()?);
    }
    Some(shares)
}

/// The Markdown table of `branch`'s functions above 70% under a variant, and of those that moved by
/// more than 2 points from `base`. In a crate that `base` has under the variant, a function that
/// `base` lacks is new, and moved from 0.
fn table(branch: &Variants, base: &Variants) -> String {
    let mut functions = BTreeSet::new();
    for (krate, shares) in branch.values().flatten() {
        functions.extend(shares.keys().map(|function| (krate.as_str(), function)));
    }
    if functions.is_empty() {
        return "No function was measured.\n".to_owned();
    }
    let mut rows = Vec::new();
    for &(krate, function) in &functions {
        let (mut cells, mut most, mut moved) = (String::new(), 0.0, false);
        for (variant, shares) in branch {
            let share = shares.get(krate).and_then(|shares| shares.get(function));
            if let Some(base) = base.get(variant).and_then(|shares| shares.get(krate)) {
                let before = base.get(function);
                cells.push_str(&format!(" {} →", cell(before)));
                moved |= share.is_some_and(|s| (s - before.unwrap_or(&0.0)).abs() > MOVED);
            }
            cells.push_str(&format!(" {} |", cell(share)));
            most = f64::max(most, *share.unwrap_or(&0.0));
        }
        if moved || most > LISTED {
            rows.push((most, format!("| `{function}` | {krate} |{cells}\n")));
        }
    }
    rows.sort_by(|a, b| b.0.total_cmp(&a.0));
    let crates: BTreeSet<_> = functions.iter().map(|&(krate, _)| krate).collect();
    let mut table = format!(
        "{} functions in {}: {} take more than {LISTED}% under a variant (bold), or moved by more \
         than {MOVED} points from the base. A share is the function's largest query, in % of its \
         crate's budget: the base's → the branch's, or the branch's alone.\n",
        functions.len(),
        crates.into_iter().collect::<Vec<_>>().join(", "),
        rows.len()
    );
    if rows.is_empty() {
        return table;
    }
    table.push_str("\n| Function | Crate |");
    for (_, name) in branch.keys() {
        table.push_str(&format!(" {name} |"));
    }
    table.push_str(&format!("\n|---|---|{}\n", "---:|".repeat(branch.len())));
    table.extend(rows.into_iter().map(|(_, row)| row));
    table
}

/// A share in one of the table's cells: bold above 70%, and a dash for a function that the run
/// didn't measure.
fn cell(share: Option<&f64>) -> String {
    match share {
        Some(share) if *share > LISTED => format!("**{share:.1}**"),
        Some(share) => format!("{share:.1}"),
        None => "–".to_owned(),
    }
}

#[cfg(test)]
mod tests;
