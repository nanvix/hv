// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The replay of a boot's record, `bootinfo.bin` (docs/bare-metal.md, "Reports"): hv's own boot
//! checks, run here over what hvloader recorded (`hv-bm-replay`), as predictions in predict.json's
//! form.

use hv_bm_format::bootinfo::Record;
use hv_bm_replay::Verdict;

use super::predict::{Check, Predictions};

/// The detail of each check that the probe leaves to the replay.
const LEFT: &str = "the replay decides";

/// The replay of the record `bytes`, which the bundle's reading found whole, in hv's order up to
/// the first refusal that stops hv, as the replay stops there.
pub fn predictions(bytes: &[u8]) -> Option<Predictions> {
    let replay = hv_bm_replay::replay(&Record::parse(bytes).ok()?);
    let checks = (replay.checks.into_iter())
        .map(|check| Check {
            id: check.id.to_owned(),
            verdict: match check.verdict {
                Verdict::Pass => "pass",
                Verdict::Refuse => "refuse",
                Verdict::Unknown => "unknown",
            }
            .to_owned(),
            stops: check.stops,
            message: check.message,
            detail: check.detail,
        })
        .collect();
    Some(Predictions {
        checks,
        children_on_every_cpu: None,
        cpus_without_children: Vec::new(),
    })
}

/// Gives each check that the probe's `predictions` leave to the replay the verdict of `replayed`,
/// the replay of the probe's own boot, where that decides it.
pub fn fill(predictions: &mut Predictions, replayed: &Predictions) {
    let left =
        |check: &&mut Check| check.verdict == "unknown" && check.detail.as_deref() == Some(LEFT);
    for check in predictions.checks.iter_mut().filter(left) {
        let decided = (replayed.checks.iter())
            .find(|decided| decided.id == check.id && decided.verdict != "unknown");
        if let Some(decided) = decided {
            *check = decided.clone();
        }
    }
}

#[cfg(test)]
mod tests;
