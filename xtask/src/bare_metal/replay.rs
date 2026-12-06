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

/// The highest address that a record's memory may reach for the replay, which sizes its frame table
/// by the highest RAM address: 1 TiB, for a table of 512 MiB, far beyond a lab machine's.
pub const MAX_MEMORY_END: u64 = 1 << 40;

/// Whether `record`'s memory map keeps every descriptor that may be RAM, all but reserved memory
/// and MMIO, below [`MAX_MEMORY_END`], so that the replay's frame table stays within the host's
/// means. A map whose descriptors don't read as UEFI's doesn't.
pub fn within_means(record: &Record<'_>) -> bool {
    let Some(map) = record.memory_map() else {
        return true;
    };
    let size = usize::try_from(map.descriptor_size).unwrap_or(0);
    let field = |descriptor: &[u8], at: usize| {
        u64::from_le_bytes(descriptor[at..at + 8].try_into().unwrap_or_default())
    };
    size >= 32
        && (map.descriptors.chunks_exact(size)).all(|descriptor| {
            let kind = u32::from_le_bytes(descriptor[..4].try_into().unwrap_or_default());
            let end =
                field(descriptor, 8).saturating_add(field(descriptor, 24).saturating_mul(4096));
            // UEFI's reserved memory and MMIO, which the frame table gives no codes.
            matches!(kind, 0 | 11 | 12) || end <= MAX_MEMORY_END
        })
}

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
