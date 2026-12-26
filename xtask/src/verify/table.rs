// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `cargo xtask margins`: one table of a tree's proof margins under several variants, beside another's,
//! and a list of the proofs whose margins swing between the variants, from the shares that `cargo xtask
//! verify --margins --save` wrote (docs/verification.md, "Budgets and proof stability").

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use super::margins::{FAILS, LISTED};

/// The change of a function's share, in points, above which the table lists the function.
const MOVED: f64 = 2.0;

/// The largest share over the variants, in %, from which the list of swings names a function.
const SWINGS: f64 = 40.0;

/// How many times the function's median over the variants that share is, at least.
const TIMES_MEDIAN: f64 = 1.5;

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
    print!("{}{}", table(&branch, &base), swings(&branch));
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
/// `base` lacks is new, and moved from 0. The crates that `base` lacks are named above the table,
/// since they weren't compared, unless there's no `base` at all.
fn table(branch: &Variants, base: &Variants) -> String {
    let mut functions = BTreeSet::new();
    let mut missing = BTreeMap::<_, Vec<_>>::new();
    for (variant, crates) in branch {
        for (krate, shares) in crates {
            functions.extend(shares.keys().map(|function| (krate.as_str(), function)));
            if !(base.get(variant)).is_some_and(|base| base.contains_key(krate)) {
                missing.entry(krate).or_default().push(variant.1.as_str());
            }
        }
    }
    if functions.is_empty() {
        return "No function was measured.\n".to_owned();
    }
    let mut rows = Vec::new();
    for &(krate, function) in &functions {
        let (mut cells, mut moved) = (String::new(), false);
        let (mut base_most, mut most) = (None, None);
        for (variant, crates) in branch {
            let share = crates.get(krate).and_then(|shares| shares.get(function));
            let base = base.get(variant).and_then(|crates| crates.get(krate));
            let before = base.map(|shares| shares.get(function));
            if let Some(before) = before {
                moved |= share.is_some_and(|s| (s - before.unwrap_or(&0.0)).abs() > MOVED);
                base_most = Some(larger(base_most.flatten(), before));
            }
            most = larger(most, share);
            cells.push_str(&cell(before, share));
        }
        let largest = cell(base_most, most);
        let most = most.copied().unwrap_or_default();
        if moved || most > LISTED {
            rows.push((
                most,
                format!("| `{function}` | {krate} |{largest}{cells}\n"),
            ));
        }
    }
    rows.sort_by(|a, b| b.0.total_cmp(&a.0));
    let crates: BTreeSet<_> = functions.iter().map(|&(krate, _)| krate).collect();
    let (mut moved, mut sides) = (String::new(), "");
    if !base.is_empty() {
        moved = format!(", or moved by more than {MOVED} points from the base");
        sides = ", the base's → the branch's";
    }
    let mut table = format!(
        "{} functions in {}: {} take more than {LISTED}% under a variant (bold, with ! above \
         {FAILS}%){moved}. A share is the function's largest query, in % of its crate's \
         budget{sides}.\n",
        functions.len(),
        crates.into_iter().collect::<Vec<_>>().join(", "),
        rows.len()
    );
    if !base.is_empty() && !missing.is_empty() {
        let crates = missing.iter();
        let crates = crates.map(|(krate, names)| format!("{krate} ({})", names.join(", ")));
        let crates = crates.collect::<Vec<_>>().join("; ");
        table.push_str(&format!(
            "\n**Not compared,** since the base has no shares there: {crates}.\n"
        ));
    }
    if rows.is_empty() {
        return table;
    }
    table.push_str("\n| Function | Crate | largest |");
    for (_, name) in branch.keys() {
        table.push_str(&format!(" {name} |"));
    }
    table.push_str(&format!(
        "\n|---|---|{}\n",
        "---:|".repeat(branch.len() + 1)
    ));
    table.extend(rows.into_iter().map(|(_, row)| row));
    table
}

/// The Markdown list of `branch`'s functions that swing: those whose largest share over the variants
/// is at least 40%, and at least 1.5 times their median. Where such a proof lands is luck, so a change
/// elsewhere can take it past the 80% that fail a run.
fn swings(branch: &Variants) -> String {
    let mut functions = BTreeMap::<_, Vec<_>>::new();
    for ((_, variant), crates) in branch {
        for (krate, shares) in crates {
            for (function, &share) in shares {
                let shares = functions.entry((krate, function)).or_default();
                shares.push((share, variant));
            }
        }
    }
    if functions.is_empty() {
        return String::new();
    }
    let mut rows = Vec::new();
    for ((krate, function), mut shares) in functions {
        shares.sort_by(|a, b| a.0.total_cmp(&b.0));
        let (most, variant) = shares[shares.len() - 1];
        let median = (shares[(shares.len() - 1) / 2].0 + shares[shares.len() / 2].0) / 2.0;
        if most >= SWINGS && most >= TIMES_MEDIAN * median {
            let row = format!("| `{function}` | {krate} | {most:.1} | {variant} | {median:.1} |\n");
            rows.push((most, row));
        }
    }
    rows.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut list = format!(
        "\n**Swings:** {} functions take at least {SWINGS}% under a variant, and at least \
         {TIMES_MEDIAN} times their median over the variants.\n",
        rows.len()
    );
    if !rows.is_empty() {
        list.push_str(&format!(
            "Where such a proof lands is luck: a change elsewhere can take it over {FAILS}%.\n\n\
             | Function | Crate | largest | under | median |\n|---|---|---:|---|---:|\n"
        ));
    }
    list.extend(rows.into_iter().map(|(_, row)| row));
    list
}

/// The larger of two shares, where either may be missing.
fn larger<'a>(a: Option<&'a f64>, b: Option<&'a f64>) -> Option<&'a f64> {
    if a > b { a } else { b }
}

/// One of the table's cells: the branch's share, after the base's if it was measured there. A
/// share is bold above 70%, with a mark above 80%, and a dash where the function has none.
fn cell(base: Option<Option<&f64>>, branch: Option<&f64>) -> String {
    let share = |share: Option<&f64>| match share {
        Some(share) if *share > FAILS => format!("**{share:.1}!**"),
        Some(share) if *share > LISTED => format!("**{share:.1}**"),
        Some(share) => format!("{share:.1}"),
        None => "–".to_owned(),
    };
    match base {
        Some(base) => format!(" {} → {} |", share(base), share(branch)),
        None => format!(" {} |", share(branch)),
    }
}

#[cfg(test)]
mod tests;
