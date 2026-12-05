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

/// The record that hv logs right before every fatal error's report, once per stop, with nothing
/// after it (hv/src/stop.rs; docs/architecture/crash-diagnostics.md): hv's error lines before it
/// are ones that hv went on after.
const MARKER: &str = "fatal error; hv stops";

/// How a refusal to start begins, which only a fatal error's report says.
const REFUSAL: &str = "hv refuses to start";

/// How hv marks the lines of the previous boot's log that it logs again (hv/src/log.rs).
const REPLAYED: &str = "previous boot: ";

/// Why the lost boot ended. `this` is the region as this boot found it, and `before` as the lost
/// boot found it: the region holds the lost boot's log only if a boot of hv wrote it since, which
/// starts it over with the next boot number. A lost boot whose one-shot had `fresh` has no
/// `before`: hvloader cleared the region before it started hv, which counts its boots from 0 again,
/// so any log that this boot finds is the lost boot's. The lines that the log replays from the boot
/// before it don't count.
///
/// If hv stopped on a fatal error, its marker says so, and the report's first line after it says
/// why: a refusal to start, or another fatal error. A refusal's line says so by itself, marker or
/// not. Otherwise, `watchdog` says whether the platform's watchdog reset the machine.
pub fn cause(this: Option<&Prevlog>, before: Option<&Prevlog>, watchdog: bool) -> Cause {
    let lost = this.filter(|this| before.is_none_or(|before| before.boot != this.boot));
    if let Some(log) = lost {
        let text = String::from_utf8_lossy(&log.text);
        let errors: Vec<&str> = (text.lines())
            .filter_map(|line| line.strip_prefix("hv: error: "))
            .filter(|line| !line.starts_with(REPLAYED))
            .collect();
        if let Some(marker) = errors.iter().position(|line| *line == MARKER) {
            let reason = errors.get(marker + 1).unwrap_or(&errors[marker]);
            return if reason.starts_with(REFUSAL) {
                Cause::Refused((*reason).to_owned())
            } else {
                Cause::Stopped((*reason).to_owned())
            };
        }
        if let Some(line) = errors.iter().find(|line| line.starts_with(REFUSAL)) {
            return Cause::Refused((*line).to_owned());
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
