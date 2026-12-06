// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A bundle's report (docs/bare-metal.md, "Reports"): `report.md` for people and agents, and
//! `facts.json`, the same facts for tools.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{ErrorKind, Write as _};
use std::path::Path;

use anyhow::{Context, Result};
use serde::Serialize;
use serde_json::Value;

use super::bundle::{self, Boot, Build, Bundle, Step};
use super::hvlog::{self, HvLog, Source};
use super::machine;
use super::predict::{self, Comparison};
use super::replay;
use super::scrub;
use super::stops;
use super::watchdog;

#[derive(Serialize)]
struct Facts<'a> {
    format: u64,
    run: &'a str,
    /// Why the run ended, as the state says, or null if it says nothing.
    end: Option<&'a str>,
    /// Why the runner refused the plan, for a run that ended on it, or null; the plan's fields are
    /// then null, and the run has no steps.
    plan_error: Option<&'a str>,
    budget_minutes: Option<u64>,
    max_boots: Option<u64>,
    steps: Vec<StepFacts<'a>>,
    boots: &'a [Boot],
    /// What each boot of hv logged, in order.
    logs: Vec<LogFacts>,
    /// The machine's record, from the last probe that ran, or null if none did.
    machine: Option<MachineFacts>,
    problems: &'a [String],
}

/// The machine's record, from boot `probe`'s probe.
#[derive(Serialize)]
struct MachineFacts {
    probe: u32,
    items: Vec<MachineItem>,
}

#[derive(Serialize)]
struct MachineItem {
    item: &'static str,
    value: String,
}

/// What a boot of hv logged, if its log survived anywhere, against the last probe's predictions
/// before it.
#[derive(Serialize)]
struct LogFacts {
    seq: u32,
    source: Option<Source>,
    #[serde(flatten)]
    log: Option<HvLog>,
    predictions: Option<Comparison>,
    /// Against the replay of the boot's own record, which shows hv.toml's overrides too.
    own_record: Option<Comparison>,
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

/// The line that `prevlog.txt` ends with when its copy ends in the middle of a record.
const CUT: &str = "[report: the copy ends in the middle of the record above]\n";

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
    remove_stale_logs(bundle, out)?;
    for boot in &bundle.boots {
        let Some(copy) = &boot.prevlog else {
            continue;
        };
        let dir = out.join(format!("boot/{:04}", boot.seq));
        fs::create_dir_all(&dir).with_context(|| format!("creating {}", dir.display()))?;
        let mut text: String = (copy.text.lines())
            .map(|line| scrub::line(line) + "\n")
            .collect();
        // A copy that a reset cut in the middle of a record says so, so that no reader takes that
        // record as whole.
        if !copy.text.is_empty() && !copy.text.ends_with('\n') {
            text += CUT;
        }
        publish(&dir.join("prevlog.txt"), &text)?;
    }
    publish(
        &out.join("facts.json"),
        &(serde_json::to_string_pretty(&json)? + "\n"),
    )?;
    publish(&out.join("report.md"), &md)
}

/// Removes each `boot/<seq>/prevlog.txt` in `out` that a report written there before left and
/// that `bundle` has no copy for, so that none passes for its evidence. Nothing else goes, and
/// nothing outside `out`.
fn remove_stale_logs(bundle: &Bundle, out: &Path) -> Result<()> {
    let dir = out.join("boot");
    let entries = match fs::read_dir(&dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error).with_context(|| format!("reading {}", dir.display())),
    };
    let copies: Vec<_> = (bundle.boots.iter())
        .filter(|boot| boot.prevlog.is_some())
        .map(|boot| boot.seq)
        .collect();
    for entry in entries {
        let entry = entry.with_context(|| format!("reading {}", dir.display()))?;
        // Only a boot's own directory, by the bundle's rule, and never a link to one elsewhere.
        let is_dir = entry.file_type().is_ok_and(|kind| kind.is_dir());
        let seq = bundle::seq(&entry.file_name().to_string_lossy());
        let stale = entry.path().join("prevlog.txt");
        if !is_dir || seq.is_none_or(|seq| copies.contains(&seq)) || !stale.is_file() {
            continue;
        }
        fs::remove_file(&stale).with_context(|| format!("removing {}", stale.display()))?;
        // Only an empty directory goes, so one that holds anything else stays.
        let _ = fs::remove_dir(entry.path());
    }
    Ok(())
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
    let plan = bundle.plan.as_ref();
    let steps = plan.iter().flat_map(|plan| &plan.steps).enumerate();
    let steps = steps.map(|(index, step)| {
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
    let steps: Vec<_> = steps.collect();
    // A boot whose summary didn't survive takes its step's stage, as its failure does.
    let stages: BTreeMap<u32, &str> = (steps.iter())
        .flat_map(|step| (step.boots.iter()).map(|&seq| (seq, step.step.stage.as_str())))
        .collect();
    Facts {
        format: 1,
        run: &bundle.run,
        end: state.and_then(|state| state.end.as_deref()),
        plan_error: bundle.plan_error.as_deref(),
        budget_minutes: plan.map(|plan| plan.budget_minutes),
        max_boots: plan.map(|plan| plan.max_boots),
        logs: logs(&bundle.boots, &stages),
        steps,
        boots: &bundle.boots,
        machine: (bundle.boots.iter().rfind(|boot| boot.probe)).map(|boot| MachineFacts {
            probe: boot.seq,
            items: (machine::items(&boot.records).into_iter())
                .map(|(item, value)| MachineItem { item, value })
                .collect(),
        }),
        problems: &bundle.problems,
    }
}

/// What each boot of hv logged, by `boot.json`'s stage, or else by `stages`, its step's, against
/// the predictions of the last probe that ran before it.
fn logs(boots: &[Boot], stages: &BTreeMap<u32, &str>) -> Vec<LogFacts> {
    let hv = |boot: &&Boot| match &boot.summary {
        Some(summary) => summary.stage == "hv",
        None => stages.get(&boot.seq) == Some(&"hv"),
    };
    (boots.iter().enumerate())
        .filter(|(_, boot)| hv(boot))
        .map(|(index, boot)| {
            let found = hvlog::of(boots, index);
            let log = found
                .filter(|(source, _)| *source != Source::Untouched)
                .map(|(_, text)| hvlog::parse(text));
            let probe = (boots[..index].iter().rev()).find(|boot| boot.probe);
            // A probe whose predictions didn't read leaves the boot uncompared, rather than
            // compared with an earlier probe's, which may no longer hold. The checks that the probe
            // leaves to the replay take the verdicts of the replay of the probe's own boot.
            let predictions = (probe.filter(|_| found.is_some()))
                .and_then(|probe| Some((probe, probe.predictions.as_ref()?)))
                .map(|(probe, predictions)| {
                    let mut predictions = predictions.clone();
                    if let Some(replayed) = probe.bootinfo.as_deref().and_then(replay::predictions)
                    {
                        replay::fill(&mut predictions, &replayed);
                    }
                    predict::compare(probe.seq, &predictions, log.as_ref())
                });
            let own_record = (boot.bootinfo.as_deref().filter(|_| found.is_some()))
                .and_then(replay::predictions)
                .map(|replayed| {
                    predict::compare_by(boot.seq, &replayed, log.as_ref(), "the replay")
                });
            LogFacts {
                seq: boot.seq,
                source: found.map(|(source, _)| source),
                log,
                predictions,
                own_record,
            }
        })
        .collect()
}

fn markdown(facts: &Facts) -> String {
    let mut md = format!("# Bare-metal run `{}`\n\n", facts.run);
    let end = facts.end.unwrap_or("none recorded");
    let boots = facts.boots.len();
    let _ = match (facts.max_boots, facts.budget_minutes) {
        (Some(max), Some(budget)) => writeln!(
            md,
            "- End: {end}\n- Boots: {boots}, of at most {max}, in {budget} minutes"
        ),
        _ => writeln!(md, "- End: {end}\n- Boots: {boots}"),
    };
    for boot in facts.boots.iter().filter(|boot| boot.bad_state) {
        let seq = boot.seq;
        let _ = writeln!(
            md,
            "- The state didn't parse: boot {seq:04} keeps it as `state.json.bad`"
        );
    }
    let found = facts.logs.iter().filter_map(|log| log.predictions.as_ref());
    let mismatches: usize = found.map(|found| found.mismatches.len()).sum();
    let _ = writeln!(
        md,
        "- Mismatches with the probe's predictions: {mismatches}"
    );
    let replayed: Vec<_> = (facts.logs.iter())
        .filter_map(|log| log.own_record.as_ref())
        .collect();
    if !replayed.is_empty() {
        let mismatches: usize = replayed.iter().map(|found| found.mismatches.len()).sum();
        let _ = writeln!(
            md,
            "- Mismatches with the replay of each boot's record: {mismatches}"
        );
    }
    md += "\n";
    if let Some(error) = facts.plan_error {
        block(
            &mut md,
            "The runner refused the plan, so the run has no steps:",
            error,
        );
        md += "\n";
    }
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
        let (variant, boots, reason) = (code(step.variant.as_deref()), seqs(boots), cell(*reason));
        let _ = writeln!(
            md,
            "| `{name}` | {stage} | {variant} | {expect} | {result} | {boots} | {reason} |"
        );
    }
    md += "\n## Boots\n\n| Boot | Step | Stage | Variant | hv | Outcome | Start | End | Reason |\n";
    md += "|---|---|---|---|---|---|---|---|---|\n";
    for boot in facts.boots {
        let _ = write!(md, "| {:04} | ", boot.seq);
        let Some(s) = &boot.summary else {
            md += "- | - | - | - | no boot.json | - | - | - |\n";
            continue;
        };
        let hv = s.hv.as_ref().map_or_else(|| "-".to_owned(), build);
        let next = if s.written_by == "next-boot" {
            " (from the next boot)"
        } else {
            ""
        };
        let _ = writeln!(
            md,
            "{} | {} | {} | {hv} | {}{next} | {} | {} | {} |",
            code(s.step.as_deref()),
            s.stage,
            code(s.variant.as_deref()),
            s.outcome,
            or_none(s.start.as_deref()),
            or_none(s.end.as_deref()),
            cell(s.reason.as_deref()),
        );
    }
    md += "\n## Tests that didn't pass\n\n";
    let failed: Vec<_> = (facts.boots.iter())
        .flat_map(|boot| boot.tests.iter().map(move |test| (boot.seq, test)))
        .filter(|(_, test)| !went_on(&test.result))
        .collect();
    for (seq, test) in &failed {
        let (name, result) = (&test.test, &test.result);
        let reason = (test.reason.as_deref()).map_or(String::new(), |reason| format!(": {reason}"));
        let _ = writeln!(md, "- Boot {seq:04}, `{name}`: {result}{reason}");
    }
    if failed.is_empty() {
        md += "None.\n";
    }
    // A test that asked for a reboot to run again (exit status 75) neither passed nor failed: the
    // next boot's run of it decides.
    let again: Vec<_> = (facts.boots.iter())
        .flat_map(|boot| boot.tests.iter().map(move |test| (boot.seq, test)))
        .filter(|(_, test)| test.result == AGAIN)
        .collect();
    if !again.is_empty() {
        md += "\n## Tests that ran again after a reboot\n\n";
        for (seq, test) in &again {
            let _ = writeln!(
                md,
                "- Boot {seq:04}, `{}`: rebooted to run again",
                test.test
            );
        }
    }
    md += "\n## hv's persistent log\n\n";
    let copies: Vec<_> = (facts.boots.iter())
        .filter_map(|boot| boot.prevlog.as_ref().map(|copy| (boot.seq, copy)))
        .collect();
    for (seq, copy) in &copies {
        let (boot, written) = (copy.boot, copy.written);
        let _ = writeln!(
            md,
            "- Boot {seq:04} found the log of the region's boot {boot}, of {written} bytes: \
             `boot/{seq:04}/prevlog.txt`"
        );
    }
    if copies.is_empty() {
        md += "None.\n";
    }
    md += "\n## hv's logs\n\n";
    for log in &facts.logs {
        let seq = log.seq;
        let _ = match (log.source, &log.log) {
            (Some(Source::Untouched), _) => writeln!(
                md,
                "- Boot {seq:04}: hv stopped before it took the persistent log region over"
            ),
            (Some(source), Some(hv)) => {
                let from = from(source, seq);
                match &hv.stop {
                    Some(stop) => writeln!(md, "- Boot {seq:04} stopped ({from}): {stop}"),
                    None => writeln!(
                        md,
                        "- Boot {seq:04}: no stop, and {} errors ({from})",
                        hv.errors.len()
                    ),
                }
            }
            _ => writeln!(md, "- Boot {seq:04}: no log survived"),
        };
        if log.log.as_ref().is_some_and(|hv| hv.replayed) {
            let _ = writeln!(md, "  - It replayed the previous boot's report.");
        }
        if let Some(found) = &log.predictions {
            let by = format!("boot {:04}'s probe", found.probe);
            comparison(&mut md, found, &by, "The probe", "  ");
            cpus(&mut md, found);
        }
        if let Some(found) = &log.own_record {
            md += "  - Against the replay of its own record:\n";
            comparison(&mut md, found, "the replay", "The replay", "    ");
        }
    }
    if facts.logs.is_empty() {
        md += "None.\n";
    }
    failures(&mut md, facts);
    md += "\n## The machine\n\n";
    match &facts.machine {
        Some(MachineFacts { probe, items }) => {
            let _ = writeln!(
                md,
                "From boot {probe:04}'s probe.\n\n| Item | Value |\n|---|---|"
            );
            for MachineItem { item, value } in items {
                let _ = writeln!(md, "| {item} | {} |", cell(Some(value)));
            }
        }
        None => md += "No probe ran.\n",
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

/// The results of a step that failed, whose boots' last lines the report shows.
const FAILED: [&str; 3] = ["failed", "timeout", "hung"];

/// A test's result when it exited with 75 to have the runner reboot and run it again
/// (docs/bare-metal.md): the test went on in the next boot, whose run of it decides.
const AGAIN: &str = "again";

/// Whether a test's record says that it went on: it passed, or it asked to run again after a reboot.
fn went_on(result: &str) -> bool {
    result == "passed" || result == AGAIN
}

/// For each boot of each step that failed, each attempt's, the last lines of its logs: hv's, the
/// journal's, and the output of each test that didn't pass; and, for a boot that hung, or that
/// ended in a way that nothing showed, the platform watchdog's evidence.
fn failures(md: &mut String, facts: &Facts) {
    *md += "\n## Failures\n";
    let failed = (facts.steps.iter()).filter(|step| FAILED.contains(&step.result));
    let boots: Vec<_> = failed
        .flat_map(|step| {
            // The state keeps a retried step's last attempt's boots only, but the earlier attempts'
            // boots stay in the bundle, and their summaries name the step.
            let name = Some(step.step.name.as_str());
            let named = (facts.boots.iter())
                .filter(move |boot| boot.summary.as_ref().and_then(|s| s.step.as_deref()) == name)
                .map(|boot| boot.seq);
            let seqs: BTreeSet<_> = step.boots.iter().copied().chain(named).collect();
            seqs.into_iter().map(move |seq| (step, seq))
        })
        .collect();
    for (step, seq) in &boots {
        let _ = writeln!(
            md,
            "\n### `{}`: {}, boot {seq:04}",
            step.step.name, step.result
        );
        let Some(index) = facts.boots.iter().position(|boot| boot.seq == *seq) else {
            *md += "\nThe bundle has no directory for this boot.\n";
            continue;
        };
        let boot = &facts.boots[index];
        // The step's stage stands in for a summary that didn't survive.
        let stage = (boot.summary.as_ref()).map_or(step.step.stage.as_str(), |s| s.stage.as_str());
        if stage == "hv" {
            match hvlog::of(facts.boots, index) {
                Some((Source::Untouched, _)) => {
                    *md += "\nhv stopped before it took the persistent log region over.\n";
                }
                Some((source, text)) => {
                    let lines: Vec<_> = text.lines().collect();
                    let last = &lines[lines.len().saturating_sub(bundle::TAIL)..];
                    let last: String = last.iter().map(|line| format!("{line}\n")).collect();
                    excerpt(md, &format!("hv's log, from {}", from(source, *seq)), &last);
                }
                None => *md += "\nNo log of hv survived.\n",
            }
            stop_facts(md, facts, *seq);
        }
        if let Some(journal) = &boot.journal {
            excerpt(md, "The journal", journal);
        }
        for test in boot.tests.iter().filter(|test| !went_on(&test.result)) {
            if let Some(output) = &test.output {
                excerpt(md, &format!("`{}`'s output", test.test), output);
            }
        }
        // A boot that ended without its runner, unless hv's log says why, may have ended in the
        // platform's watchdog, whose evidence is in hvloader's records.
        let outcome = boot
            .summary
            .as_ref()
            .map(|summary| summary.outcome.as_str());
        if matches!(outcome, Some("hung" | "unknown")) {
            // The boot right after this one, whose record tells. It ran if a later boot's directory
            // shows it, or if it wrote this boot's summary, though its own directory is missing,
            // and its record with it.
            let written = boot
                .summary
                .as_ref()
                .is_some_and(|s| s.written_by == "next-boot");
            let later = facts.boots.get(index + 1);
            let next = (written || later.is_some()).then(|| {
                let record = later.filter(|next| next.seq == seq + 1);
                (seq + 1, record.and_then(|next| next.bootinfo.as_deref()))
            });
            *md += "\nThe platform's watchdog, from hvloader's records:\n\n";
            for line in watchdog::lines(*seq, boot.bootinfo.as_deref(), next) {
                let _ = writeln!(md, "- {line}");
            }
        }
    }
    if boots.is_empty() {
        *md += "\nNone.\n";
    }
}

/// What the check that stopped boot `seq`'s hv reads, from the records of the last probe before
/// it, whose predictions the boot's log meets: the check whose line hv stopped on, as the
/// predictions find it, the probe's or else those of the replay of the boot's own record. A stop
/// that names no check that they know gets a note instead.
fn stop_facts(md: &mut String, facts: &Facts, seq: u32) {
    let Some(found) = facts.logs.iter().find(|log| log.seq == seq) else {
        return;
    };
    if found
        .log
        .as_ref()
        .and_then(|log| log.stop.as_ref())
        .is_none()
    {
        return;
    }
    let by = [&found.predictions, &found.own_record];
    let Some(id) = by.iter().find_map(|c| c.as_ref()?.stopped_by.as_deref()) else {
        *md += "\nhv's stop names no check that the predictions know, so the report shows none of \
                the probe's records for it.\n";
        return;
    };
    let Some(probe) = (facts.boots.iter()).rfind(|boot| boot.probe && boot.seq < seq) else {
        let _ = writeln!(
            md,
            "\nNo probe recorded what `{id}`, which stopped hv, reads."
        );
        return;
    };
    let Some(shown) = stops::facts(id, &probe.records) else {
        let _ = writeln!(
            md,
            "\nThe probe records none of what `{id}`, which stopped hv, reads."
        );
        return;
    };
    let _ = writeln!(
        md,
        "\nThe check that stopped hv, `{id}`, reads these records of boot {:04}'s probe:",
        probe.seq
    );
    for (path, shown) in shown {
        match shown {
            Some(text) => {
                *md += "\n";
                block(md, &format!("`{path}`:"), &text);
            }
            None => {
                let _ = writeln!(md, "\n`{path}`: not recorded");
            }
        }
    }
}

/// The last lines of a log, `text`, under `title`.
fn excerpt(md: &mut String, title: &str, text: &str) {
    *md += "\n";
    block(md, &format!("{title}, its last lines:"), text);
}

/// `text` after the line `intro`, in a code block whose fence no line of `text` closes, and which
/// a last line that a reset cut short ends all the same.
fn block(md: &mut String, intro: &str, text: &str) {
    let ticks = (text.split(|c| c != '`').map(str::len)).max().unwrap_or(0);
    let fence = "`".repeat(ticks.max(2) + 1);
    let cut = if text.is_empty() || text.ends_with('\n') {
        ""
    } else {
        "\n"
    };
    let _ = write!(md, "{intro}\n\n{fence}text\n{text}{cut}{fence}\n");
}

/// Where a boot of hv's log comes from: `hv.log`, or the next boot's copy of the region.
fn from(source: Source, seq: u32) -> String {
    if source == Source::Followed {
        "hv.log".to_owned()
    } else {
        format!("boot {:04}'s copy", seq + 1)
    }
}

/// A boot of hv's lines against the predictions, `found`, which `by` made, such as "boot 0000's
/// probe", and `who` names first in a line, each line after `indent`: its mismatches first, since
/// each is a bug in hv or in what predicted it.
fn comparison(md: &mut String, found: &Comparison, by: &str, who: &str, indent: &str) {
    let clear = [&found.mismatches, &found.unpredicted, &found.unseen];
    if clear.iter().all(|lines| lines.is_empty()) {
        let _ = writeln!(md, "{indent}- As {by} predicts.");
    }
    for mismatch in &found.mismatches {
        let _ = writeln!(md, "{indent}- Mismatch with {by}: {mismatch}");
    }
    for refusal in &found.unpredicted {
        let _ = writeln!(md, "{indent}- No check predicts: {refusal}");
    }
    let ids = |ids: &[String]| ids.iter().map(|id| format!("`{id}`")).collect::<Vec<_>>();
    if !found.unknown.is_empty() {
        let unknown = ids(&found.unknown).join(", ");
        let _ = writeln!(md, "{indent}- {who} couldn't decide: {unknown}");
    }
    if !found.unseen.is_empty() {
        let unseen = ids(&found.unseen).join(", ");
        let _ = writeln!(
            md,
            "{indent}- Unseen, as the log may lack the records that hold them: {unseen}"
        );
    }
}

/// The CPUs that the probe's predictions, `found`, say run no children.
fn cpus(md: &mut String, found: &Comparison) {
    let cpus: Vec<_> = (found.cpus_without_children.iter())
        .map(|(x2apic, index)| match index {
            Some(index) => format!("x2APIC ID {x2apic} (hv's CPU {index})"),
            None => format!("x2APIC ID {x2apic}"),
        })
        .collect();
    let _ = match found.children_on_every_cpu {
        None => writeln!(
            md,
            "  - The probe couldn't tell whether every CPU runs children."
        ),
        Some(false) => writeln!(md, "  - CPUs without children: {}", cpus.join(", ")),
        Some(true) => Ok(()),
    };
}

/// A variant's build, shortly: its commit's first 12 digits, its profile and features, and
/// whether the tree had changes beyond the commit.
fn build(build: &Build) -> String {
    // Scrubbed whole before it's cut short, which could otherwise leave a fragment that the
    // output's scrubbing no longer recognizes.
    let commit = scrub::line(&build.commit);
    let commit = commit.get(..12).unwrap_or(&commit);
    // Each name in backticks, as in `code`.
    let mut text = format!("`{commit}` {}", code(build.profile.as_deref()));
    for feature in &build.features {
        let _ = write!(text, " +`{feature}`");
    }
    if build.dirty {
        text += " (dirty)";
    }
    text
}

fn or_none(text: Option<&str>) -> &str {
    text.unwrap_or("-")
}

/// A name in backticks, as every step's, variant's, and test's is, so that the scrubbing never
/// takes one named like a label, such as `serialnumber`, for a label.
fn code(text: Option<&str>) -> String {
    text.map_or_else(|| "-".to_owned(), |text| format!("`{text}`"))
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
