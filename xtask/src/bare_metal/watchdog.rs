// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform watchdog's evidence about a boot that ended without its runner (docs/bare-metal.md,
//! `bootinfo.bin`'s sections 11 and 12): how the boot's own hvloader armed the TCO, how the next
//! boot's hvloader found it, and whether the watchdog reset the machine, as the runner reads them.

#[cfg(test)]
pub(super) mod tests;

use hv_bm_format::bootinfo::{Reading, Record, Tag, tco};

/// The evidence about boot `seq`, whose record is `own`, from it and from the boot after it,
/// `next`: that boot's number and its record. A record is `None` where the boot has none that the
/// report reads, and `next` is `None` where no boot came after `seq`.
pub fn lines(seq: u32, own: Option<&[u8]>, next: Option<(u32, Option<&[u8]>)>) -> Vec<String> {
    let mut lines = vec![armed(seq, parse(own).as_ref())];
    let Some((after, next)) = next else {
        lines.push(format!("no boot came after boot {seq:04}"));
        return lines;
    };
    lines.push(found(after, parse(next).as_ref()));
    let reset = next.and_then(|next| hv_bm::evidence::watchdog_reset(next, own));
    let verdict = match reset {
        Some(true) => {
            "so the platform's watchdog reset the machine, as the runner reads these records"
        }
        Some(false) => {
            "so the runner doesn't take these records for a reset by the platform's watchdog"
        }
        None => "so these records don't say whether the platform's watchdog reset the machine",
    };
    lines.push(verdict.to_owned());
    lines
}

/// The record in `bytes`, if it parses.
fn parse(bytes: Option<&[u8]>) -> Option<Record<'_>> {
    Record::parse(bytes?).ok()
}

/// How boot `seq`'s hvloader armed the TCO, right before it handed over: its record's section 12.
fn armed(seq: u32, record: Option<&Record<'_>>) -> String {
    let Some(record) = record else {
        return format!("boot {seq:04} has no record that the report reads");
    };
    if record.section(Tag::WATCHDOG_ARMED).is_none() {
        let why = if !record.complete() {
            "its record is cut short, without section 12"
        } else if record.section(Tag::WATCHDOG).is_none() {
            "its hvloader found no TCO"
        } else {
            "its record has no section 12: its hvloader never got past arming the TCO, its \
             record's second write failed, or it predates section 12"
        };
        return format!("boot {seq:04}: {why}");
    }
    let at = |space, index| record.reading(Tag::WATCHDOG_ARMED, space, index);
    let control = at(Reading::TCO, tco::TCO1_CNT).map_or("TCO1_CNT not read".to_owned(), |value| {
        let timer = if value & tco::TMR_HLT == 0 {
            "the timer running"
        } else {
            "the timer halted (TMR_HLT)"
        };
        format!("TCO1_CNT {value:#06x}, {timer}")
    });
    let timeout = (at(Reading::TCO, tco::TCO_TMR)).map_or("TCO_TMR not read".to_owned(), |value| {
        format!("TCO_TMR {value:#06x}")
    });
    let gcs = gcs(at(Reading::RCBA, tco::GCS));
    format!("boot {seq:04}'s hvloader armed the TCO (section 12): {control}; {timeout}; {gcs}")
}

/// How boot `seq`'s hvloader found the TCO, before it cleared its status bits: its record's
/// section 11.
fn found(seq: u32, record: Option<&Record<'_>>) -> String {
    let Some(record) = record else {
        return format!("boot {seq:04} has no record that the report reads");
    };
    if record.section(Tag::WATCHDOG).is_none() {
        let why = if record.complete() {
            "its hvloader found no TCO"
        } else {
            "its record is cut short, without section 11"
        };
        return format!("boot {seq:04}: {why}");
    }
    let at = |space, index| record.reading(Tag::WATCHDOG, space, index);
    let status = at(Reading::TCO, tco::TCO2_STS).map_or("TCO2_STS not read".to_owned(), |value| {
        let second = if value & tco::SECOND_TO_STS != 0 {
            "SECOND_TO_STS set: the timer ran out a second time"
        } else {
            "SECOND_TO_STS clear"
        };
        format!("TCO2_STS {value:#06x}, {second}")
    });
    let gcs = gcs(at(Reading::RCBA, tco::GCS));
    format!("boot {seq:04}'s hvloader found the TCO (section 11): {status}; {gcs}")
}

/// GCS's reading, and what its NO_REBOOT says, where the record holds it: a record from before
/// hvloader read GCS doesn't.
fn gcs(value: Option<u64>) -> String {
    match value {
        Some(value) if value & tco::NO_REBOOT == 0 => format!("GCS {value:#010x}, NO_REBOOT clear"),
        Some(value) => {
            format!("GCS {value:#010x}, NO_REBOOT set, so the TCO can't reset the machine")
        }
        None => "GCS not read".to_owned(),
    }
}
