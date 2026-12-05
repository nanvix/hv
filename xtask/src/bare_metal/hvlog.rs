// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a boot of hv logged (docs/bare-metal.md, "Reports"), read from its log's records: `hv: `,
//! then the level's name unless the level is `info`, then the message.

use std::collections::BTreeMap;

use serde::Serialize;

use super::bundle::{Boot, OVERWROTE};

/// The mark of the records that log the previous boot's lines again.
const REPLAY: &str = "previous boot: ";

/// The starts of the lines that mark where hv overwrote records before anything read them:
/// `hvctl log`'s, in what the runner followed, and the report's, atop a copy whose ring wrapped.
const LOST: [&str; 2] = ["[hvctl: hv overwrote ", OVERWROTE];

/// Where a boot of hv's log comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Source {
    /// The next boot's copy of the persistent log region.
    NextCopy,
    /// What the runner followed of the log while the root ran, `hv.log`.
    Followed,
    /// Nowhere: the next boot's copy is the one that this boot found, so hv stopped before it
    /// took the region over, and logged nothing that survived.
    Untouched,
}

/// The log of the boot of hv at `index` in `boots`, the bundle's boots in order, and where it comes
/// from. That's the next boot's copy of the persistent log region, unless it's the copy that this
/// boot found too, or else what the runner followed. A boot that started the region over
/// (`fresh`) wrote what the next copy holds, even if it repeats the copy before.
pub fn of(boots: &[Boot], index: usize) -> Option<(Source, &str)> {
    let boot = &boots[index];
    let next = boots.get(index + 1).filter(|next| next.seq == boot.seq + 1);
    if let Some(copy) = next.and_then(|next| next.prevlog.as_ref()) {
        let fresh = boot.summary.as_ref().is_some_and(|summary| summary.fresh);
        let same = boot.prevlog.as_ref().is_some_and(|own| {
            (own.boot, own.written, &own.text) == (copy.boot, copy.written, &copy.text)
        });
        return Some(if same && !fresh {
            (Source::Untouched, "")
        } else {
            (Source::NextCopy, &copy.text)
        });
    }
    boot.followed
        .as_deref()
        .map(|text| (Source::Followed, text))
}

#[derive(Default, Serialize)]
pub struct HvLog {
    /// The messages of its `error` records, in order, apart from the previous boot's.
    pub errors: Vec<String>,
    /// What stopped hv, if a fatal error did: the first record of the fatal report that ends the
    /// log, the run of error records that only the stop path's records follow, such as an
    /// exception's line before the registers that the report logs after it.
    pub stop: Option<String>,
    /// Whether it logged the previous boot's lines again.
    pub replayed: bool,
    /// Whether a line marks records that hv overwrote before anything read them, which the log
    /// may lack.
    pub lost: bool,
    /// The x2APIC ID of each CPU, by hv's index, as its boot lines name them.
    pub cpus: BTreeMap<u32, u32>,
}

/// The facts in the log `text`.
pub fn parse(text: &str) -> HvLog {
    let mut log = HvLog::default();
    // Whether the record before was an error, which an error goes on with rather than starts.
    let mut after_error = false;
    for line in text.lines() {
        log.lost |= LOST.iter().any(|mark| line.starts_with(mark));
        let Some(record) = line.strip_prefix("hv: ") else {
            continue;
        };
        let (error, message) = match record.strip_prefix("error: ") {
            Some(message) => (true, message),
            None => (
                false,
                ["warning: ", "debug: ", "trace: "]
                    .iter()
                    .find_map(|level| record.strip_prefix(level))
                    .unwrap_or(record),
            ),
        };
        if message.starts_with(REPLAY) {
            log.replayed = true;
            continue;
        }
        if let Some((index, id)) = cpu(message) {
            log.cpus.insert(index, id);
        }
        if error {
            log.errors.push(message.to_owned());
        }
        if stop_path(message) {
            continue;
        }
        if error && !after_error {
            log.stop = Some(message.to_owned());
        } else if !error {
            log.stop = None;
        }
        after_error = error;
    }
    log
}

/// The CPU index and x2APIC ID that a boot line names: "bootstrap processor: CPU i, x2APIC ID j",
/// or "NMI kick round trip on CPU i, x2APIC ID j".
fn cpu(message: &str) -> Option<(u32, u32)> {
    let rest = (message.strip_prefix("bootstrap processor: CPU "))
        .or_else(|| message.strip_prefix("NMI kick round trip on CPU "))?;
    let (index, id) = rest.split_once(", x2APIC ID ")?;
    Some((index.parse().ok()?, id.parse().ok()?))
}

/// Whether `message` is one that hv's stop path logs after a fatal error's report: whether the
/// other CPUs stopped, and test-crash's check that they no longer answer a kick.
fn stop_path(message: &str) -> bool {
    let (starts, ends) = (|p| message.starts_with(p), |s| message.ends_with(s));
    starts("the other CPUs stopped: ")
        || starts("CPU ") && ends(" didn't stop")
        || starts("test-crash: CPU ") && ends(" still answers a kick")
        || starts("test-crash: none of the ") && ends(" stopped CPUs answers a kick")
}

#[cfg(test)]
mod tests;
