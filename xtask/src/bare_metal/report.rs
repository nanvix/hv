// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A bundle's report (docs/bare-metal.md, "Reports"): `report.md` for people and agents, and
//! `facts.json`, the same facts for tools.

use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::Write as _;
use std::path::Path;

use anyhow::{Context, Result};
use serde::Serialize;
use serde_json::Value;

use super::bundle::{Bundle, Step};
use super::scrub;

#[derive(Serialize)]
struct Facts<'a> {
    format: u64,
    run: &'a str,
    /// Why the run ended, as the state says, or null if it says nothing.
    end: Option<&'a str>,
    budget_minutes: u64,
    max_boots: u64,
    steps: Vec<StepFacts<'a>>,
    problems: &'a [String],
}

#[derive(Serialize)]
struct StepFacts<'a> {
    #[serde(flatten)]
    step: &'a Step,
    /// The step's result in the state; for the step that the run stopped in, its status; or "not
    /// run".
    result: &'a str,
    boots: &'a [u32],
    reason: Option<&'a str>,
}

/// Writes `bundle`'s report to `out`. Every string that it writes is scrubbed once more, whatever
/// field of the bundle it comes from.
pub fn write(bundle: &Bundle, out: &Path) -> Result<()> {
    let facts = facts(bundle);
    let mut json = serde_json::to_value(&facts)?;
    scrub_strings(&mut json);
    let md: String = markdown(&facts)
        .lines()
        .map(|line| scrub::line(line) + "\n")
        .collect();
    fs::create_dir_all(out).with_context(|| format!("creating {}", out.display()))?;
    publish(
        &out.join("facts.json"),
        &(serde_json::to_string_pretty(&json)? + "\n"),
    )?;
    publish(&out.join("report.md"), &md)
}

/// Writes `text` to `path` as the formats write every file: to `<name>.tmp`, flushed, then renamed,
/// so that a run that stops halfway leaves the previous file whole.
fn publish(path: &Path, text: &str) -> Result<()> {
    let mut name = path.file_name().unwrap_or_default().to_owned();
    name.push(".tmp");
    let tmp = path.with_file_name(name);
    let mut file = File::create(&tmp).with_context(|| format!("creating {}", tmp.display()))?;
    file.write_all(text.as_bytes())?;
    file.sync_all()?;
    fs::rename(&tmp, path).with_context(|| format!("renaming {} into place", tmp.display()))
}

fn scrub_strings(value: &mut Value) {
    match value {
        Value::String(text) => *text = scrub::line(text),
        Value::Array(values) => values.iter_mut().for_each(scrub_strings),
        Value::Object(fields) => fields.values_mut().for_each(scrub_strings),
        _ => {}
    }
}

fn facts(bundle: &Bundle) -> Facts<'_> {
    let state = bundle.state.as_ref();
    let steps = bundle.plan.steps.iter().enumerate().map(|(index, step)| {
        let result = state.and_then(|state| state.results.iter().rfind(|r| r.step == step.name));
        let (result, boots, reason) = match (result, state) {
            (Some(r), _) => (r.result.as_str(), r.boots.as_slice(), r.reason.as_deref()),
            (None, Some(s)) if s.step == index && s.end.is_none() => {
                (s.status.as_str(), s.step_boots.as_slice(), None)
            }
            _ => ("not run", &[][..], None),
        };
        StepFacts {
            step,
            result,
            boots,
            reason,
        }
    });
    Facts {
        format: 1,
        run: &bundle.plan.run,
        end: state.and_then(|state| state.end.as_deref()),
        budget_minutes: bundle.plan.budget_minutes,
        max_boots: bundle.plan.max_boots,
        steps: steps.collect(),
        problems: &bundle.problems,
    }
}

fn markdown(facts: &Facts) -> String {
    let mut md = format!("# Bare-metal run `{}`\n\n", facts.run);
    let end = facts.end.unwrap_or("none recorded");
    let (max, budget) = (facts.max_boots, facts.budget_minutes);
    let _ = writeln!(
        md,
        "- End: {end}\n- Limits: {max} boots, {budget} minutes\n"
    );
    md += "## Steps\n\n| Step | Stage | Variant | Expect | Result | Boots | First error |\n";
    md += "|---|---|---|---|---|---|---|\n";
    for StepFacts {
        step,
        result,
        boots,
        reason,
    } in &facts.steps
    {
        let (name, stage, expect) = (&step.name, &step.stage, &step.expect);
        // In backticks, as the step's name is, so that the scrubbing never takes a variant named
        // like a label, such as `serialnumber`, for one.
        let variant = step
            .variant
            .as_deref()
            .map_or("-".to_owned(), |v| format!("`{v}`"));
        let (boots, reason) = (seqs(boots), cell(*reason));
        let _ = writeln!(
            md,
            "| `{name}` | {stage} | {variant} | {expect} | {result} | {boots} | {reason} |"
        );
    }
    md += "\n## Problems reading the bundle\n\n";
    for problem in facts.problems {
        let _ = writeln!(md, "- {problem}");
    }
    if facts.problems.is_empty() {
        md += "None.\n";
    }
    md
}

fn or_none(text: Option<&str>) -> &str {
    text.unwrap_or("-")
}

fn seqs(boots: &[u32]) -> String {
    let seqs: Vec<_> = boots.iter().map(|seq| format!("{seq:04}")).collect();
    if seqs.is_empty() {
        "-".to_owned()
    } else {
        seqs.join(", ")
    }
}

/// `text` as a table cell, which a `|` or a line break would end.
fn cell(text: Option<&str>) -> String {
    or_none(text).replace('|', "\\|").replace(['\r', '\n'], " ")
}

#[cfg(test)]
mod tests;
