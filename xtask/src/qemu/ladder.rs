//! A ladder's run (`[usb] ladder`): what HVRESULTS must hold once the stick powered itself off
//! (docs/bare-metal.md, "Unattended runs"). The run's records must say that it ended, as `[ladder]`
//! says if the scenario has one, with its steps' results; its bundle must be whole; and the report
//! must read the bundle without a problem.

use std::fs::File;
use std::io::Read;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use hv_bm::state::State;
use serde::Serialize;

use super::RESULTS_COPY;
use super::scenario::{Ladder, Scenario};
use crate::bare_metal;

/// Where a ladder's run unpacks the bundle, and writes its report, in its directory.
const UNPACKED: &str = "bundle";
const REPORT: &str = "report";

/// The most that state.json may hold, which the guest writes too: the runner's state takes a few
/// KiB.
const MAX_STATE: u64 = 1 << 20;

/// Checks the copy of HVRESULTS in `dir` after `scenario`'s run, against its `[ladder]` if any,
/// unpacks the run's bundle there, and writes its report there, as `cargo xtask bare-metal report`
/// does.
pub fn check(scenario: &Scenario, dir: &Path) -> Result<()> {
    let results = dir.join(RESULTS_COPY);
    let text = read_small(&results.join("state.json"), MAX_STATE)
        .context("HVRESULTS has no state.json that the runner wrote")?;
    let state = State::parse(&text).context("state.json")?;
    match &scenario.ladder {
        Some(expected) => check_state(&state, expected)?,
        None => ensure!(state.end.is_some(), "the run hasn't ended"),
    }
    let bundles = results.join("bundles");
    let bundle = bundles.join(format!("{}.tar.gz", state.run));
    // The report's reader checks the bundle against the sum beside it, which the runner writes.
    let sum = bundles.join(format!("{}.sha256", state.run));
    ensure!(sum.is_file(), "HVRESULTS lacks {}", sum.display());
    // The bundle's files were the volume's, beside the bundle itself.
    let volume = (scenario.usb.as_ref()).map_or(0, |usb| usb.results_mib << 20);
    let run = bare_metal::unpack::unpack(&bundle, &dir.join(UNPACKED), volume)
        .context("failed to unpack the bundle")?;
    // The reader takes any one top-level directory, and the bundle must be this run's.
    ensure!(
        run.ends_with(&state.run),
        "the bundle holds {}, not the run {}",
        run.display(),
        state.run
    );
    let problems = bare_metal::report(&run, &dir.join(REPORT))
        .context("the report doesn't read the bundle")?;
    ensure!(
        problems.is_empty(),
        "the report found problems in the bundle: {}",
        problems.join("; ")
    );
    Ok(())
}

/// Checks that `state`'s run ended as `expected` says, and that each step that `expected` names
/// ended so.
fn check_state(state: &State, expected: &Ladder) -> Result<()> {
    let end = state.end.as_ref().map_or("not yet".to_owned(), name);
    ensure!(
        state.end == Some(expected.end),
        "the run ended {end}, not {}",
        name(&expected.end)
    );
    for (step, outcome) in &expected.steps {
        let result = (state.results.iter())
            .find(|result| result.step == *step)
            .with_context(|| format!("the run has no result for the step {step}"))?;
        let why = (result.reason.as_deref()).map_or(String::new(), |why| format!(": {why}"));
        ensure!(
            result.result == *outcome,
            "the step {step} ended {}, not {}{why}",
            name(&result.result),
            name(outcome)
        );
    }
    Ok(())
}

/// The text of the file at `path`, which must hold at most `limit` bytes, since the guest wrote it.
fn read_small(path: &Path, limit: u64) -> Result<String> {
    let file = File::open(path).with_context(|| format!("HVRESULTS lacks {}", path.display()))?;
    let mut text = String::new();
    (file.take(limit + 1).read_to_string(&mut text))
        .with_context(|| format!("failed to read {}", path.display()))?;
    ensure!(
        text.len() as u64 <= limit,
        "{} holds more than {limit} bytes",
        path.display()
    );
    Ok(text)
}

/// The name that the formats give `value`, as state.json writes it.
fn name(value: &impl Serialize) -> String {
    let json = serde_json::to_string(value).unwrap_or_default();
    json.trim_matches('"').to_owned()
}

#[cfg(test)]
mod tests;
