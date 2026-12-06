// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a boot of hv logged (docs/bare-metal.md, "Reports"), read from its log's records: `hv: `,
//! then the level's name unless the level is `info`, then the message.

use std::collections::BTreeMap;

use serde::Serialize;

use super::bundle::{Boot, OVERWROTE, SKIPPED};

/// The mark of the records that log the previous boot's lines again.
const REPLAY: &str = "previous boot: ";

/// The record that hv logs, at the error level, before every fatal report (crash diagnostics).
const MARKER: &str = "fatal error; hv stops";

/// The start of each refusal's record.
const REFUSAL: &str = "hv refuses to start: ";

/// The start of the line that `hvctl log` writes where hv overwrote bytes before it read them,
/// which may end the record before it and start the one after it.
const GAP: &str = "[hvctl: hv overwrote ";

/// The starts of the lines that mark records that the log may lack: `hvctl log`'s, where hv
/// overwrote bytes before it read them, in what the runner followed, and the report's, atop a copy
/// whose ring wrapped, or atop a log of which it reads only the last bytes.
const LOST: [&str; 3] = [GAP, OVERWROTE, SKIPPED];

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
    /// What stopped hv, if a fatal error did: the first error after hv's marker, such as an
    /// exception's line rather than the registers after it, or the marker if no error follows it;
    /// or a refusal's line that hv logged without the marker.
    pub stop: Option<String>,
    /// Whether it logged the previous boot's lines again.
    pub replayed: bool,
    /// Whether a line marks records that the log may lack ([`LOST`]).
    pub lost: bool,
    /// The x2APIC ID of each CPU, by hv's index, as its boot lines name them.
    pub cpus: BTreeMap<u32, u32>,
}

/// The facts in the log `text`, from its whole records. A last line without its line break, which
/// a reset or a copy cut short, says too little to read, and so do the lines on either side of a
/// gap that `hvctl log` marks, even one whose mark a reset cut short. hv's stop ends a record that
/// it cut short with a line break before its marker, and logs no boot line after it, so CPUs' IDs
/// come only from the records before the one before the marker.
pub fn parse(text: &str) -> HvLog {
    let mut log = HvLog::default();
    let lines: Vec<_> = text.lines().collect();
    // The lines that a line break ends: all but a cut last one.
    let whole = lines.len() - usize::from(!text.is_empty() && !text.ends_with('\n'));
    let gap = |at: usize| {
        (lines.get(at))
            .is_some_and(|line| line.starts_with(GAP) || at == whole && GAP.starts_with(*line))
    };
    // CPU lines count up to the record before hv's first marker, which the stop may have cut.
    let cpu_lines = (lines[..whole].iter())
        .position(|line| line.strip_prefix("hv: error: ") == Some(MARKER))
        .map_or(whole, |at| at.saturating_sub(1));
    for (at, line) in lines[..whole].iter().enumerate() {
        log.lost |= LOST.iter().any(|mark| line.starts_with(mark));
        if at.checked_sub(1).is_some_and(gap) || gap(at + 1) {
            continue;
        }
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
        if let Some((index, id)) = cpu(message).filter(|_| at < cpu_lines) {
            log.cpus.insert(index, id);
        }
        if error {
            log.errors.push(message.to_owned());
        }
    }
    // A gap's mark that a reset cut short marks lost records too.
    log.lost |= gap(whole);
    log.stop = stop(&log.errors).map(str::to_owned);
    log
}

/// What stopped hv, from its `errors`, as the runner reads it for `boot.json`'s `reason`: the first
/// error after hv's fatal-report marker, or the marker itself if no error follows it. Only the
/// first marker counts, since hv logs it once a stop begins. Without the marker, only a refusal's
/// own line counts, never an error that hv logs and runs on after, such as a DMA fault.
fn stop(errors: &[String]) -> Option<&str> {
    match errors.iter().position(|error| error == MARKER) {
        Some(at) => Some(errors.get(at + 1).map_or(MARKER, String::as_str)),
        None => (errors.iter().map(String::as_str)).find(|error| error.starts_with(REFUSAL)),
    }
}

/// The CPU index and x2APIC ID that a boot line names: "bootstrap processor: CPU i, x2APIC ID j",
/// or "NMI kick round trip on CPU i, x2APIC ID j".
fn cpu(message: &str) -> Option<(u32, u32)> {
    let rest = (message.strip_prefix("bootstrap processor: CPU "))
        .or_else(|| message.strip_prefix("NMI kick round trip on CPU "))?;
    let (index, id) = rest.split_once(", x2APIC ID ")?;
    Some((index.parse().ok()?, id.parse().ok()?))
}

#[cfg(test)]
mod tests;
