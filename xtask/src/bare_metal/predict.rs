// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The probe's predictions against what a boot of hv logged (docs/bare-metal.md, "The probe's
//! predictions"): the checks in hv's order, up to the first refusal that stops hv, since hv runs no
//! check after it.

use serde::{Deserialize, Serialize};

use super::hvlog::HvLog;

/// The check that hv makes before its persistent log starts: a boot that stopped there leaves
/// the next boot's copy of the region as it found it.
const BEFORE_LOG: &str = "bootinfo";

/// The start of the line that hv logs when it can't boot the root, for the root's ACPI view or for
/// the root kernel's own problems, and then runs on without it.
const NO_ROOT: &str = "the root kernel can't boot: ";

/// `probe/predict.json`.
#[derive(Clone, Deserialize, Serialize)]
pub struct Predictions {
    pub checks: Vec<Check>,
    /// Whether every CPU can run children, or null if the probe couldn't tell.
    pub children_on_every_cpu: Option<bool>,
    /// The CPUs that can't, by x2APIC ID.
    #[serde(default)]
    pub cpus_without_children: Vec<u32>,
}

/// A check's prediction.
#[derive(Clone, Deserialize, Serialize)]
pub struct Check {
    pub id: String,
    /// `pass`, `refuse`, or `unknown`.
    pub verdict: String,
    pub stops: bool,
    /// The line that hv would log, after `hv: error: `, or null if it would log nothing.
    pub message: Option<String>,
    pub detail: Option<String>,
}

/// How a boot of hv went against the predictions.
#[derive(Default, Serialize)]
pub struct Comparison {
    /// The boot whose probe made the predictions.
    pub probe: u32,
    /// The check whose refusal the probe predicts stops hv, if any.
    pub predicted_stop: Option<String>,
    /// Where hv's log contradicts the predictions, each a sentence: a bug in one or the other.
    pub mismatches: Vec<String>,
    /// The refusals that hv logged and that no check predicts.
    pub unpredicted: Vec<String>,
    /// The checks that hv runs and that the probe couldn't decide.
    pub unknown: Vec<String>,
    /// The checks whose predicted refusal, one that doesn't stop hv, the log lacks but may have
    /// lost, as a line in it marks (`hvlog::LOST`).
    pub unseen: Vec<String>,
    /// Whether every CPU can run children, as the probe says, or null if it couldn't tell.
    pub children_on_every_cpu: Option<bool>,
    /// The CPUs that can't, each by its x2APIC ID and by hv's index, if hv's log names it.
    pub cpus_without_children: Vec<(u32, Option<u32>)>,
    /// The check whose refusal hv stopped on, as predicted or by another check's line, if one did.
    pub stopped_by: Option<String>,
}

/// Compares `predictions`, which boot `probe`'s probe made, with a boot of hv's `log`, which is
/// `None` for a boot that stopped before its persistent log started.
pub fn compare(probe: u32, predictions: &Predictions, log: Option<&HvLog>) -> Comparison {
    compare_by(probe, predictions, log, "the probe")
}

/// Compares `predictions` with a boot of hv's `log`, as [`compare`] does, where `by` made them, as
/// the mismatches name it: "the probe", or "the replay" of a boot's record.
pub fn compare_by(
    probe: u32,
    predictions: &Predictions,
    log: Option<&HvLog>,
    by: &str,
) -> Comparison {
    let mut result = Comparison {
        probe,
        children_on_every_cpu: predictions.children_on_every_cpu,
        ..Comparison::default()
    };
    let checks = &predictions.checks;
    let stops = |check: &Check| check.verdict == "refuse" && check.stops;
    let reached = &checks[..checks
        .iter()
        .position(stops)
        .map_or(checks.len(), |at| at + 1)];
    let errors: &[String] = log.map_or(&[], |log| &log.errors);
    let stop = log.and_then(|log| log.stop.as_deref());
    // Whether a check other than `id` predicts `line`, which makes a stop on it that check's.
    let named = |line: &str, id: &str| {
        (checks.iter()).any(|check| check.id != id && check.message.as_deref() == Some(line))
    };
    let mut stopped_by = None;
    for check in reached {
        let (id, message) = (&check.id, check.message.as_deref());
        match (check.verdict.as_str(), check.stops) {
            ("unknown", _) => result.unknown.push(id.clone()),
            ("refuse", true) => {
                result.predicted_stop = Some(id.clone());
                let observed = match (log, stop) {
                    (None, _) if id == BEFORE_LOG => None,
                    (None, _) => Some("hv stopped before its persistent log started".to_owned()),
                    (Some(_), Some(stop)) if Some(stop) == message => None,
                    // A check whose line the records can't say matches a stop that no other check
                    // names, but BootInfo's stops hv before any log of it survives.
                    (Some(_), Some(stop))
                        if message.is_none() && id != BEFORE_LOG && !named(stop, id) =>
                    {
                        None
                    }
                    (Some(_), Some(stop)) => Some(format!("hv stopped on `{stop}`")),
                    (Some(_), None) => Some("hv didn't stop".to_owned()),
                };
                // hv stopped on this check's line, or on the line that it predicts without saying.
                if log.is_some() && observed.is_none() {
                    stopped_by = Some(id.clone());
                }
                if let Some(observed) = observed {
                    let predicted = match message {
                        Some(message) => format!("on `{message}`"),
                        None if id == BEFORE_LOG => "before its log starts".to_owned(),
                        None => "at this check".to_owned(),
                    };
                    let why =
                        format!("`{id}`: {by} predicts that hv stops {predicted}, but {observed}");
                    result.mismatches.push(why);
                }
            }
            // A refusal whose line the records can't say has nothing to compare.
            ("refuse", false) if message.is_some_and(|m| !errors.iter().any(|e| e == m)) => {
                if log.is_some_and(|log| log.lost) {
                    result.unseen.push(id.clone());
                    continue;
                }
                let message = message.unwrap_or_default();
                let why = format!("`{id}`: {by} predicts `{message}`, which hv didn't log");
                result.mismatches.push(why);
            }
            _ => {}
        }
    }
    if result.predicted_stop.is_none() {
        match (log, stop) {
            (None, _) => result
                .unpredicted
                .push("hv stopped before its persistent log started".into()),
            (Some(_), Some(stop)) => result.unpredicted.push(stop.to_owned()),
            (Some(_), None) => {}
        }
    }
    let predicted = |line: &str| {
        reached
            .iter()
            .any(|check| check.message.as_deref() == Some(line))
    };
    let no_root = errors
        .iter()
        .filter(|error| error.starts_with(NO_ROOT) && !predicted(error));
    result.unpredicted.extend(no_root.cloned());
    let cpus = log.map(|log| &log.cpus);
    for &id in &predictions.cpus_without_children {
        let index = cpus.and_then(|cpus| cpus.iter().find(|&(_, &x2apic)| x2apic == id));
        result
            .cpus_without_children
            .push((id, index.map(|(&index, _)| index)));
    }
    // A stop other than the predicted one is the check's whose line it is, if any check's is.
    result.stopped_by = stopped_by.or_else(|| {
        let stop = stop?;
        let check = checks
            .iter()
            .find(|check| check.message.as_deref() == Some(stop))?;
        Some(check.id.clone())
    });
    result
}

#[cfg(test)]
mod tests;
