// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why a boot of the current step ended without its runner (docs/bare-metal.md, "prevlog.bin"):
//! from the copies of hv's persistent log region that hvloader saved, and from the platform
//! watchdog's record.

use crate::ladder::Cause;

/// hv-console's persistent log region (crates/hv-console/src/persist.rs): its header's magic,
/// version, and size in pages; where its ring's bytes start, and how many there are; and where its
/// count of the bytes ever written is.
const MAGIC: u64 = 0x676f_6c74_7370_7668;
const VERSION: u32 = 1;
const PAGES: u32 = 17;
const BYTES: usize = 32;
const CAPACITY: usize = 0x1_0000;
const WRITTEN: usize = BYTES + CAPACITY;

/// The log in a copy of the region, `prevlog.bin`.
pub struct Prevlog {
    /// The boot of hv that wrote it, counted by the region.
    pub boot: u64,
    /// Its text, oldest first: what the ring still holds of what that boot wrote.
    pub text: Vec<u8>,
}

impl Prevlog {
    /// The log in `bytes`, if its header checks out as hv checks it.
    pub fn parse(bytes: &[u8]) -> Option<Self> {
        let word = |at: usize| Some(u64::from_le_bytes(bytes.get(at..at + 8)?.try_into().ok()?));
        let (magic, fields, boot, check) = (word(0)?, word(8)?, word(16)?, word(24)?);
        let (version, pages) = (fields as u32, (fields >> 32) as u32);
        let checksum = !(magic ^ boot ^ (u64::from(version) << 32 | u64::from(pages)));
        if magic != MAGIC || version != VERSION || pages != PAGES || check != checksum {
            return None;
        }
        let ring = bytes.get(BYTES..WRITTEN)?;
        let written = word(WRITTEN)?;
        let len = written.min(CAPACITY as u64);
        let first = written - len;
        let text = (first..written)
            .map(|position| ring[(position % CAPACITY as u64) as usize])
            .collect();
        Some(Self { boot, text })
    }
}

/// How the reports of hv's commonest fatal errors start, after `hv: error: `: a panic, an
/// exception (a machine check included), and the watchdog's stuck CPU (stop::fatal's callers in
/// hv/src). They mark a stop wherever they are.
const FATAL: [&str; 5] = [
    "panic at ",
    "panic: ",
    "exception ",
    "watchdog: ",
    "machine check: ",
];

/// How stop::fatal ends a report once it has stopped hv's other CPUs (hv/src/stop.rs).
const STOPPED: &str = "the other CPUs stopped: ";

/// How hv marks the lines of the previous boot's log that it logs again (hv/src/log.rs).
const REPLAYED: &str = "previous boot: ";

/// The levels that hv's records name after `hv: `, besides `error`.
const LEVELS: [&str; 3] = ["warning: ", "debug: ", "trace: "];

/// Whether the error `line` is one that hv goes on after: what VT-d's fault handler logs, a
/// device's DMA fault or the faults that a unit dropped (hv/src/vtd.rs). hv's other lines about a
/// unit that are errors refuse to start.
fn recoverable(line: &str) -> bool {
    line.starts_with("VT-d unit ")
}

/// Why the lost boot ended. `this` is the region as this boot found it, and `before` as the lost
/// boot found it: the region holds the lost boot's log only if a boot of hv wrote it since, which
/// starts it over with the next boot number. A lost boot whose one-shot had `fresh` has no
/// `before`: hvloader cleared the region before it started hv, which counts its boots from 0 again,
/// so any log that this boot finds is the lost boot's; the lines that it replays from the boot
/// before it don't count.
///
/// Its first line that refuses to start says why, or else the report of a fatal error: the first
/// line of a panic's, an exception's, or the watchdog's report, wherever it is, or else the first
/// of the error lines that end the log, or that stop::fatal's mark of the other CPUs' stop follows,
/// since a fatal error's report is the last thing that hv logs. Error lines that end a log without
/// that mark are a report only if the platform's watchdog didn't reset the machine, as it does
/// after a hang, which `watchdog` says; then the boot hung, or ended for a reason unknown.
pub fn cause(this: Option<&Prevlog>, before: Option<&Prevlog>, watchdog: bool) -> Cause {
    let lost = this.filter(|this| before.is_none_or(|before| before.boot != this.boot));
    if let Some(log) = lost {
        let text = String::from_utf8_lossy(&log.text);
        // This boot's records: whether each is an error, and its message.
        let records: Vec<(bool, &str)> = (text.lines())
            .filter_map(|line| line.strip_prefix("hv: "))
            .map(|line| match line.strip_prefix("error: ") {
                Some(message) => (true, message),
                None => (
                    false,
                    LEVELS
                        .iter()
                        .find_map(|level| line.strip_prefix(level))
                        .unwrap_or(line),
                ),
            })
            .filter(|(_, message)| !message.starts_with(REPLAYED))
            .collect();
        let mut errors = (records.iter())
            .filter(|(error, _)| *error)
            .map(|(_, message)| *message);
        if let Some(line) = errors
            .clone()
            .find(|line| line.starts_with("hv refuses to start"))
        {
            return Cause::Refused(line.to_owned());
        }
        if let Some(line) = errors.find(|line| FATAL.iter().any(|start| line.starts_with(start))) {
            return Cause::Stopped(line.to_owned());
        }
        let marked = (records.iter()).rposition(|(_, message)| message.starts_with(STOPPED));
        let end = marked.unwrap_or(records.len());
        let report = (records[..end].iter())
            .rposition(|&(error, message)| !error || recoverable(message))
            .map_or(0, |last| last + 1);
        if report < end && (marked.is_some() || !watchdog) {
            return Cause::Stopped(records[report].1.to_owned());
        }
        if let Some(mark) = marked {
            return Cause::Stopped(records[mark].1.to_owned());
        }
    }
    if watchdog {
        Cause::Hung
    } else {
        Cause::Unknown
    }
}

#[cfg(test)]
mod tests;
