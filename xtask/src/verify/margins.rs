// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `cargo xtask verify --margins`: how much of its crate's budget each verified function's largest
//! query takes (docs/verification.md, "Budgets and proof stability"). Verus's report, with `--time
//! --output-json`, gives each function's resource count over all of its queries. That bounds its
//! largest query's, which a replay of Verus's SMT log in Z3 gives exactly: Verus asks Z3 for its
//! statistics, the resource count among them, before and after each query.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::fs::{self, File};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::SystemTime;

use anyhow::{Context, Result, ensure};
use serde_json::Value;

use crate::workspace::Package;

/// The Verus options that make a crate's run print its report, as JSON, on its standard output,
/// and log what it sends to Z3 in the directory that follows them.
const VERUS_OPTIONS: [&str; 5] = ["--time", "--output-json", "--log", "smt", "--log-dir"];

/// Z3's resource count per unit of Verus's `--rlimit` (Verus's `RLIMIT_PER_SECOND_Z3`).
const COUNT_PER_RLIMIT: f64 = 3_000_000.0;

/// The share of its crate's budget, in %, above which the report lists a function.
const LISTED: f64 = 70.0;

/// The share above which a function fails the run, unless its crate's `above-margin` names it.
const FAILS: f64 = 80.0;

/// The kinds of the comments before Verus's queries in its SMT log, each `;; <kind> <function>`,
/// a kind with `-Profile-Rerun` after it when Verus reruns the query to profile it.
const QUERY_KINDS: [&str; 5] = [
    "Function-Def",
    "Spec-Termination",
    "Check-Api-Safety",
    "Function-Recommends",
    "Function-Expand-Errors",
];

/// What one function's largest query took in one crate's run.
#[derive(Debug)]
pub struct Share {
    pub krate: String,
    pub function: String,
    /// The crate's budget: its rlimit.
    pub budget: u64,
    /// The query's resource count, in % of the budget.
    pub percent: f64,
    /// The issue that the crate's `above-margin` names for the function.
    pub issue: Option<u64>,
}

/// Runs each crate's command under its budget, with its SMT log in `logs`, and replays the queries
/// of the functions that may be above 70% in Z3 (`z3`). Then prints the report of those that are,
/// under `options` (the Verus options of the run's variant), and fails if a run failed or a
/// function is above 80%. `whole` is whether the runs verify whole crates.
pub fn run(
    runs: Vec<(&Package, u64, Command)>,
    logs: &Path,
    z3: &Path,
    options: &str,
    whole: bool,
) -> Result<()> {
    let mut failures = Vec::new();
    let mut shares = Vec::new();
    for (package, budget, mut command) in runs {
        let name = &package.name;
        // cargo doesn't run Verus again on a crate that it verified with these options, and then
        // there's no report.
        for root in &package.roots {
            let file = File::options().write(true).open(root);
            let file = file.with_context(|| format!("failed to open {}", root.display()))?;
            file.set_modified(SystemTime::now())?;
        }
        let log = logs.join(name);
        if log.exists() {
            fs::remove_dir_all(&log)?;
        }
        command
            .args(VERUS_OPTIONS)
            .arg(&log)
            .stderr(Stdio::inherit());
        let output = command.output();
        let output = output.with_context(|| format!("failed to start {name}'s verification"))?;
        if !output.status.success() {
            failures.push(format!("{name}'s verification failed ({})", output.status));
        }
        let totals = match totals(&output.stdout) {
            Ok(totals) => totals,
            Err(error) => {
                failures.push(format!("{name}: {error:#}"));
                continue;
            }
        };
        for (function, issue) in package.above_margin.iter().filter(|_| whole) {
            if !totals.contains_key(function) {
                failures.push(format!(
                    "{name}'s above-margin names `{function}` (#{issue}), which isn't one of its \
                     verified functions"
                ));
            }
        }
        let percent = |count: u64| 100.0 * count as f64 / (budget as f64 * COUNT_PER_RLIMIT);
        let listed: BTreeSet<_> = (totals.iter())
            .filter(|&(_, &total)| percent(total) > LISTED)
            .map(|(function, _)| function.as_str())
            .collect();
        let largest = largest(&log, z3, &listed)?;
        if log.exists() {
            fs::remove_dir_all(&log)?;
        }
        shares.extend(totals.iter().map(|(function, &total)| Share {
            krate: name.clone(),
            function: function.clone(),
            budget,
            percent: percent(largest.get(function).copied().unwrap_or(total)),
            issue: package.above_margin.get(function).copied(),
        }));
    }
    let (mut report, over) = report(&shares, options);
    for failure in &failures {
        writeln!(report, "- **Failed:** {failure}.")?;
    }
    print!("{report}");
    for error in over.iter().chain(&failures) {
        eprintln!("error: {error}");
    }
    let (over, failures) = (over.len(), failures.len());
    ensure!(
        over == 0 && failures == 0,
        "{over} functions above {FAILS}% of their crate's budget, and {failures} other failures"
    );
    Ok(())
}

/// Each function's resource count over all of its queries, from `json`, one crate's Verus report.
/// A name that two functions share, as two impls' methods may, gets the larger count.
pub fn totals(json: &[u8]) -> Result<BTreeMap<String, u64>> {
    let report: Value = serde_json::from_slice(json).context("Verus printed no JSON report")?;
    let modules = report["times-ms"]["smt"]["smt-run-module-times"].as_array();
    let modules = modules.context("Verus's report has no SMT times")?;
    let mut totals = BTreeMap::new();
    for function in modules
        .iter()
        .flat_map(|module| (module["function-breakdown"].as_array().into_iter()).flatten())
    {
        let name = function["function"]
            .as_str()
            .context("a function without a name")?;
        let count = function["rlimit"].as_u64();
        let count = count.with_context(|| format!("`{name}` has no resource count"))?;
        let total = totals.entry(name.to_owned()).or_insert(0);
        *total = count.max(*total);
    }
    Ok(totals)
}

/// The resource count of the largest query of each of `functions`, from a replay in Z3 (`z3`) of
/// each SMT log in `log` that holds one of their queries.
fn largest(log: &Path, z3: &Path, functions: &BTreeSet<&str>) -> Result<BTreeMap<String, u64>> {
    let mut largest = BTreeMap::new();
    if functions.is_empty() {
        return Ok(largest);
    }
    let read = || format!("failed to read {}", log.display());
    for entry in fs::read_dir(log).with_context(read)? {
        let path = entry?.path();
        let smt = fs::read_to_string(&path).with_context(read)?;
        if !(smt.lines().filter_map(owner)).any(|function| functions.contains(function)) {
            continue;
        }
        let replay = Command::new(z3)
            .arg("-smt2")
            .arg(&path)
            .stderr(Stdio::inherit())
            .output();
        let replay = replay.with_context(|| format!("failed to start {}", z3.display()))?;
        let statistics = statistics(&String::from_utf8_lossy(&replay.stdout));
        let queries = queries(&smt, &statistics);
        for (function, count) in queries.with_context(|| format!("replaying {}", path.display()))? {
            let query = largest.entry(function.to_owned()).or_insert(0);
            *query = count.max(*query);
        }
    }
    Ok(largest)
}

/// The function whose query follows `line` in Verus's SMT log, if `line` is the comment that
/// heads a query.
fn owner(line: &str) -> Option<&str> {
    let (kind, function) = line.strip_prefix(";; ")?.split_once(' ')?;
    let kind = kind.strip_suffix("-Profile-Rerun").unwrap_or(kind);
    QUERY_KINDS.contains(&kind).then_some(function)
}

/// Z3's answers to `get-info` other than `:all-statistics`, each a list that starts with its keyword,
/// as `(:version "4.16.0")`. No statistic has one of these names.
const OTHER_INFO: [&str; 6] = [
    ":version",
    ":name",
    ":authors",
    ":error-behavior",
    ":reason-unknown",
    ":assertion-stack-levels",
];

/// Z3's resource count in each of the statistics reports in `replay`, Z3's output, in order: the
/// top-level lists whose first item is a keyword, other than the answers in [`OTHER_INFO`]. A report
/// without `:rlimit-count` counts 0, as Verus counts it.
fn statistics(replay: &str) -> Vec<u64> {
    let (mut counts, mut depth, mut start, mut quoted) = (Vec::new(), 0, 0, false);
    for (i, c) in replay.char_indices() {
        match c {
            '"' => quoted = !quoted,
            '(' if !quoted => {
                if depth == 0 {
                    start = i + 1;
                }
                depth += 1;
            }
            ')' if !quoted && depth > 0 => {
                depth -= 1;
                let mut tokens = replay[start..i].split_whitespace().peekable();
                let first = tokens.peek().copied().unwrap_or_default();
                if depth == 0 && first.starts_with(':') && !OTHER_INFO.contains(&first) {
                    let count = tokens.skip_while(|&token| token != ":rlimit-count").nth(1);
                    counts.push(count.and_then(|count| count.parse().ok()).unwrap_or(0));
                }
            }
            _ => {}
        }
    }
    counts
}
/// Each query in `smt`, a Verus SMT log, with its function and its resource count: what Z3 counted
/// from the last `(get-info :all-statistics)` before the query's `(check-sat)` to the first one
/// after it. `statistics` holds the count that Z3 reported for each of them, in order.
fn queries<'a>(smt: &'a str, statistics: &[u64]) -> Result<Vec<(&'a str, u64)>> {
    let mut statistic = statistics.iter().copied();
    let (mut function, mut last, mut open) = (None, None, None);
    let mut queries = Vec::new();
    for line in smt.lines() {
        if let Some(name) = owner(line) {
            function = Some(name);
        } else if line.trim() == "(get-info :all-statistics)" {
            let count = statistic
                .next()
                .context("Z3 reported fewer statistics than asked")?;
            if let Some((function, before)) = open.take() {
                queries.push((function, count.saturating_sub(before)));
            }
            last = Some(count);
        } else if line.trim() == "(check-sat)" {
            open = function.zip(last);
        }
    }
    ensure!(
        statistic.next().is_none(),
        "Z3 reported more statistics than asked"
    );
    Ok(queries)
}

/// The Markdown report of the functions in `shares` above 70% of their crate's budget under the
/// Verus options `options`, and a line for each one above 80% that no `above-margin` names.
pub fn report(shares: &[Share], options: &str) -> (String, Vec<String>) {
    let (variant, command) = match options {
        "" => (
            "the default seed".to_owned(),
            "cargo xtask verify --margins".to_owned(),
        ),
        options => (
            format!("`{options}`"),
            format!("cargo xtask verify --margins -- {options}"),
        ),
    };
    let mut listed: Vec<_> = shares.iter().filter(|s| s.percent > LISTED).collect();
    listed.sort_by(|a, b| b.percent.total_cmp(&a.percent));
    let crates: BTreeSet<_> = shares.iter().map(|s| &s.krate).collect();
    let mut report = format!(
        "### Proof margins under {variant}\n\n`{command}`: {} functions in {} crates, {} whose \
         largest query is above {LISTED}% of their crate's budget.\n\n",
        shares.len(),
        crates.len(),
        listed.len()
    );
    if !listed.is_empty() {
        report.push_str("| Share | Function | Crate | Above 80% |\n|---:|---|---|---|\n");
    }
    let mut over = Vec::new();
    for Share {
        krate,
        function,
        budget,
        percent,
        issue,
    } in &listed
    {
        let status = match issue {
            _ if *percent <= FAILS => String::new(),
            Some(issue) => format!("#{issue}"),
            None => {
                over.push(format!(
                    "{krate}'s `{function}` takes {percent:.1}% of rlimit {budget} under \
                     {variant}, above {FAILS}%"
                ));
                "**fails**".to_owned()
            }
        };
        let _ = writeln!(
            report,
            "| {percent:.1}% | `{function}` | {krate}, rlimit {budget} | {status} |"
        );
    }
    if !listed.is_empty() {
        report.push('\n');
    }
    for line in &over {
        let _ = writeln!(report, "- **Failed:** {line}.");
    }
    (report, over)
}

#[cfg(test)]
mod tests;
