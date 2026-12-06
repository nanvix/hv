// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_bm_format::bootinfo::{Reading, Tag, Writer, tco};

use super::lines;

const TCO: u32 = Reading::TCO;
const RCBA: u32 = Reading::RCBA;

/// A section of readings: its tag, and each reading's space, index, and value.
type Section<'a> = (Tag, &'a [(u32, u32, u64)]);

/// A record with `sections`: ended, or cut short without its end marker.
pub(crate) fn record(sections: &[Section<'_>], ended: bool) -> Vec<u8> {
    let mut buffer = vec![0; 4096];
    let mut writer = Writer::new(&mut buffer).unwrap();
    for &(tag, readings) in sections {
        writer
            .section(tag, |payload| {
                for &(space, index, value) in readings {
                    payload.entry(&Reading {
                        space,
                        index,
                        value,
                    })?;
                }
                Ok(())
            })
            .unwrap();
    }
    if ended {
        writer.finish().to_vec()
    } else {
        writer.unfinished().to_vec()
    }
}

/// A record whose hvloader found the TCO with TCO2_STS and GCS as given, and armed it, leaving
/// TCO1_CNT and GCS as given.
pub(crate) fn boot(status: u64, found: u64, control: u64, armed: u64) -> Vec<u8> {
    let found = [(TCO, tco::TCO2_STS, status), (RCBA, tco::GCS, found)];
    let armed = [
        (TCO, tco::TCO1_CNT, control),
        (TCO, tco::TCO_TMR, 4),
        (RCBA, tco::GCS, armed),
    ];
    record(
        &[(Tag::WATCHDOG, &found), (Tag::WATCHDOG_ARMED, &armed)],
        true,
    )
}

#[test]
fn shows_the_watchdog_reset_as_the_runner_reads_it() {
    let (own, next) = (boot(0, 0, 0, 0), boot(tco::SECOND_TO_STS, 0, 0, 0));
    assert_eq!(
        lines(0, Some(&own), Some((1, Some(&next)))),
        [
            "boot 0000's hvloader armed the TCO (section 12): TCO1_CNT 0x0000, the timer running; \
             TCO_TMR 0x0004; GCS 0x00000000, NO_REBOOT clear",
            "boot 0001's hvloader found the TCO (section 11): TCO2_STS 0x0002, SECOND_TO_STS set: \
             the timer ran out a second time; GCS 0x00000000, NO_REBOOT clear",
            "so the platform's watchdog reset the machine, as the runner reads these records",
        ]
    );
    // Firmware's NO_REBOOT, as the next boot found it, a timer that hvloader left halted, or a next
    // record without GCS, from before hvloader read it, keeps the runner from taking the bit for a
    // reset, which it then doesn't establish.
    let next = boot(tco::SECOND_TO_STS, tco::NO_REBOOT, 0, 0);
    let shown = lines(0, Some(&own), Some((1, Some(&next))));
    let set = "GCS 0x00000020, NO_REBOOT set, so the TCO can't reset the machine";
    assert!(shown[1].ends_with(set), "{}", shown[1]);
    assert_eq!(
        shown[2],
        "so the runner doesn't take these records for a reset by the platform's watchdog"
    );
    let (own, next) = (
        boot(0, 0, tco::TMR_HLT, 0),
        boot(tco::SECOND_TO_STS, 0, 0, 0),
    );
    let shown = lines(0, Some(&own), Some((1, Some(&next))));
    let halted = "TCO1_CNT 0x0800, the timer halted (TMR_HLT)";
    assert!(shown[0].contains(halted), "{}", shown[0]);
    assert_eq!(
        shown[2],
        "so the runner doesn't take these records for a reset by the platform's watchdog"
    );
    let older = record(&[(Tag::WATCHDOG, &[(TCO, tco::TCO2_STS, 2)])], true);
    let shown = lines(0, Some(&boot(0, 0, 0, 0)), Some((1, Some(&older))));
    assert!(shown[1].ends_with("SECOND_TO_STS set: the timer ran out a second time; GCS not read"));
    assert_eq!(
        shown[2],
        "so the runner doesn't take these records for a reset by the platform's watchdog"
    );
}

#[test]
fn says_why_a_record_doesnt_show_the_tco() {
    let found = [(TCO, tco::TCO2_STS, 0)];
    let unarmed = record(&[(Tag::WATCHDOG, &found)], true);
    let cut = record(&[(Tag::WATCHDOG, &found)], false);
    let none = record(&[], true);
    let next = boot(tco::SECOND_TO_STS, 0, 0, 0);
    let first = |own: Option<&[u8]>| lines(0, own, Some((1, Some(&next))))[0].clone();
    assert_eq!(
        first(Some(&unarmed)),
        "boot 0000: its record has no section 12: its hvloader never got past arming the TCO, its \
         record's second write failed, or it predates section 12"
    );
    assert_eq!(
        first(Some(&cut)),
        "boot 0000: its record is cut short, without section 12"
    );
    assert_eq!(first(Some(&none)), "boot 0000: its hvloader found no TCO");
    assert_eq!(first(None), "boot 0000 has no record that the report reads");
    // A record without section 12 says nothing of the arming, so the next boot's reading decides.
    let reset = lines(0, Some(&unarmed), Some((1, Some(&next))));
    assert_eq!(
        reset[2],
        "so the platform's watchdog reset the machine, as the runner reads these records"
    );
    let own = boot(0, 0, 0, 0);
    let after = |next: Option<&[u8]>| lines(0, Some(&own), Some((1, next)));
    let unsaid = "so these records don't say whether the platform's watchdog reset the machine";
    assert_eq!(
        after(None)[1..],
        ["boot 0001 has no record that the report reads", unsaid]
    );
    assert_eq!(
        after(Some(&none))[1..],
        ["boot 0001: its hvloader found no TCO", unsaid]
    );
    assert_eq!(
        lines(0, Some(&own), None)[1],
        "no boot came after boot 0000"
    );
}
