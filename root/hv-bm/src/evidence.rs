// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why a boot of the current step ended without its runner (docs/bare-metal.md, "prevlog.bin"):
//! from the copies of hv's persistent log region that hvloader saved, and from the platform
//! watchdog's record.

use hv_bm_format::bootinfo::{Reading, Record, Tag, tco};
use hv_bm_format::prevlog::{Prevlog, printable};

use crate::ladder::Cause;

/// The record that hv logs right before every fatal error's report, once per stop, with nothing
/// after it (hv/src/stop.rs; docs/architecture/crash-diagnostics.md): hv's error lines before it
/// are ones that hv went on after.
const MARKER: &str = "fatal error; hv stops";

/// How a refusal to start begins, which only a fatal error's report says.
const REFUSAL: &str = "hv refuses to start";

/// How hv marks the lines of the previous boot's log that it logs again (hv/src/log.rs).
const REPLAYED: &str = "previous boot: ";

/// Whether the platform's watchdog reset the machine at the lost boot's end, from the records
/// (`bootinfo.bin`, docs/bare-metal.md) of the boot right after it, `next`, and of the lost boot,
/// `lost`, if it left one. `next`'s section 11 has TCO2_STS's SECOND_TO_STS, which hvloader reads
/// before it clears it: the TCO ran out a second time. That reset the machine only if GCS's
/// NO_REBOOT was clear, since firmware may leave the timer running with NO_REBOOT set, which sets
/// the bit without a reset. So the bit counts only where `next`'s hvloader found NO_REBOOT clear,
/// before it armed the TCO, and, where `lost`'s section 12 shows how its hvloader armed it, only if
/// that left the timer running (TMR_HLT clear) with NO_REBOOT clear. `None` if `next` doesn't
/// parse, or holds no reading of TCO2_STS, as on a machine without a TCO that hvloader finds.
pub fn watchdog_reset(next: &[u8], lost: Option<&[u8]>) -> Option<bool> {
    let next = Record::parse(next).ok()?;
    let status = next.reading(Tag::WATCHDOG, Reading::TCO, tco::TCO2_STS)?;
    let found = next.reading(Tag::WATCHDOG, Reading::RCBA, tco::GCS);
    let resets = found.is_some_and(|gcs| gcs & tco::NO_REBOOT == 0);
    let lost = lost.and_then(|lost| Record::parse(lost).ok());
    // A record without section 12 says nothing of the arming: an older hvloader's, or one that
    // never got that far. One with it, or one cut short, which may have lost it, must show the
    // timer running, with NO_REBOOT clear.
    let armed = (lost.as_ref())
        .filter(|lost| lost.section(Tag::WATCHDOG_ARMED).is_some() || !lost.complete())
        .is_none_or(|lost| {
            let control = lost.reading(Tag::WATCHDOG_ARMED, Reading::TCO, tco::TCO1_CNT);
            let gcs = lost.reading(Tag::WATCHDOG_ARMED, Reading::RCBA, tco::GCS);
            control.is_some_and(|control| control & tco::TMR_HLT == 0)
                && gcs.is_some_and(|gcs| gcs & tco::NO_REBOOT == 0)
        });
    Some(status & tco::SECOND_TO_STS != 0 && resets && armed)
}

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
pub fn cause(this: Option<&Prevlog<'_>>, before: Option<&Prevlog<'_>>, watchdog: bool) -> Cause {
    let lost = this.filter(|this| before.is_none_or(|before| before.boot != this.boot));
    if let Some(log) = lost {
        // The text is untrusted, so it's read as hv shows it.
        let (older, newer) = log.text();
        let text: String = (older.iter().chain(newer))
            .map(|&byte| char::from(printable(byte)))
            .collect();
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
