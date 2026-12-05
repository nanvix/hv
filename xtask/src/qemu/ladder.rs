//! A ladder's run (`[usb] ladder`): what HVRESULTS must hold once the stick powered itself off
//! (docs/bare-metal.md, "Unattended runs"). The run's records must say that it ended, as `[ladder]`
//! says if the scenario has one, with its steps' results; its bundle must be whole; and the report
//! must read the bundle without a problem.

use std::fs::{self, File};
use std::io;
use std::path::{Component, Path};

use anyhow::{Context, Result, ensure};
use flate2::read::GzDecoder;
use hv_bm::state::State;
use serde::Serialize;
use sha2::{Digest, Sha256};
use tar::{Archive, EntryType};

use super::scenario::Ladder;
use crate::bare_metal;

/// Where a ladder's run unpacks the bundle, and writes its report, in its directory.
const UNPACKED: &str = "bundle";
const REPORT: &str = "report";

/// Checks the copy of HVRESULTS in `results`, against `expected` if any, unpacks the run's bundle
/// in `dir`, and writes its report there, as `cargo xtask bare-metal report` does.
pub fn check(results: &Path, expected: Option<&Ladder>, dir: &Path) -> Result<()> {
    let text = fs::read_to_string(results.join("state.json"))
        .context("HVRESULTS lacks state.json: the runner never ran")?;
    let state = State::parse(&text).context("state.json")?;
    match expected {
        Some(expected) => check_state(&state, expected)?,
        None => ensure!(state.end.is_some(), "the run hasn't ended"),
    }
    let bundles = results.join("bundles");
    let bundle = bundles.join(format!("{}.tar.gz", state.run));
    check_sum(&bundle, &bundles.join(format!("{}.sha256", state.run)))?;
    let unpacked = dir.join(UNPACKED);
    match fs::remove_dir_all(&unpacked) {
        Err(error) if error.kind() != io::ErrorKind::NotFound => {
            return Err(error).context("failed to remove the last run's unpacked bundle");
        }
        _ => {}
    }
    fs::create_dir_all(&unpacked)
        .with_context(|| format!("failed to create {}", unpacked.display()))?;
    unpack(&bundle, &state.run, &unpacked).context("failed to unpack the bundle")?;
    let problems = bare_metal::report(&unpacked.join(&state.run), &dir.join(REPORT))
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

/// Unpacks the bundle at `bundle`, the run `run`'s, into `to`. The guest wrote it, sum and all, so
/// every member must be a directory or a regular file inside `<run>/`: anything else, such as a
/// link or a FIFO, fails the check before anything is written.
fn unpack(bundle: &Path, run: &str, to: &Path) -> Result<()> {
    let open = || -> Result<Archive<GzDecoder<File>>> {
        let file =
            File::open(bundle).with_context(|| format!("failed to open {}", bundle.display()))?;
        Ok(Archive::new(GzDecoder::new(file)))
    };
    for entry in open()?.entries()? {
        let entry = entry?;
        let path = entry.path()?;
        let kind = entry.header().entry_type();
        ensure!(
            matches!(kind, EntryType::Regular | EntryType::Directory),
            "the bundle's {} is neither a file nor a directory",
            path.display()
        );
        let mut parts = path.components();
        let inside = parts.next() == Some(Component::Normal(run.as_ref()))
            && parts.all(|part| matches!(part, Component::Normal(_)));
        ensure!(
            inside,
            "the bundle's {} isn't inside {run}/",
            path.display()
        );
    }
    for entry in open()?.entries()? {
        entry?.unpack_in(to)?;
    }
    Ok(())
}

/// Checks that `sum`, as sha256sum writes it, holds the SHA-256 of `bundle`.
fn check_sum(bundle: &Path, sum: &Path) -> Result<()> {
    let data = fs::read(bundle).with_context(|| format!("HVRESULTS lacks {}", bundle.display()))?;
    let digest: String = (Sha256::digest(&data).iter())
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let text =
        fs::read_to_string(sum).with_context(|| format!("HVRESULTS lacks {}", sum.display()))?;
    let listed = text.split_whitespace().next().unwrap_or_default();
    ensure!(
        listed.eq_ignore_ascii_case(&digest),
        "{} doesn't hold the bundle's SHA-256",
        sum.display()
    );
    Ok(())
}

/// The name that the formats give `value`, as state.json writes it.
fn name(value: &impl Serialize) -> String {
    let json = serde_json::to_string(value).unwrap_or_default();
    json.trim_matches('"').to_owned()
}

#[cfg(test)]
mod tests;
