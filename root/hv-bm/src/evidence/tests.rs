// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::alloc::{Layout, alloc_zeroed, dealloc};

use hv_bm_format::bootinfo::{Payload, Reading, Tag, Writer};
use hv_bm_format::prevlog::Prevlog;
use hv_console::persist::Region;

use super::{cause, watchdog_reset};
use crate::ladder::Cause;

/// The bytes of a persistent log region as hv lays it out: zeroed, started over for `boot`, and
/// then with `log` written to it, as hvloader copies it to `prevlog.bin`.
fn region(boot: u64, log: &[u8]) -> Vec<u8> {
    let layout = Layout::new::<Region>();
    // SAFETY: zeroed bytes are a valid region (integers and bytes only), which nothing else
    // references, and which is freed once copied.
    unsafe {
        let region = alloc_zeroed(layout).cast::<Region>();
        assert!(!region.is_null());
        (*region).restart(boot);
        (*region).write(log);
        let bytes = std::slice::from_raw_parts(region.cast::<u8>(), layout.size()).to_vec();
        dealloc(region.cast(), layout);
        bytes
    }
}

/// What [`cause`] says of a lost boot that left `log` in the region for `boot`, if it found the
/// region as `before`, which `fresh` leaves out.
fn lost(boot: u64, log: &str, before: Option<&Prevlog<'_>>, watchdog: bool) -> Cause {
    let this = region(boot, log.as_bytes());
    cause(Prevlog::parse(&this).as_ref(), before, watchdog)
}

#[test]
fn the_lost_boots_log_says_why_it_ended() {
    let found = region(4, b"hv: version 0.1.0\nhv: starting the root\n");
    let before = Prevlog::parse(&found);
    let before = before.as_ref();
    // hv's marker starts a fatal error's report, whose first line says why.
    let refused = "hv: version 0.1.0\nhv: error: VT-d unit 0: slow\nhv: error: fatal error; hv stops\n\
         hv: error: hv refuses to start: the firmware lists no DMAR\n";
    let no_dmar = Cause::Refused("hv refuses to start: the firmware lists no DMAR".to_owned());
    assert_eq!(lost(5, refused, before, true), no_dmar);
    // A refusal's line says so by itself, as before hv logged the marker.
    let unmarked = "hv: error: hv refuses to start: the firmware lists no DMAR\n";
    assert_eq!(lost(5, unmarked, before, false), no_dmar);
    // After `fresh`, the lost boot has no `before`, and its log may carry any boot number. The lines
    // that hv replays from the boot before don't count, its marker included.
    let stopped = "hv: error: previous boot: fatal error; hv stops\n\
         hv: error: previous boot: panic at hv/src/old.rs:1:1: old\n\
         hv: error: VT-d unit 0: DMA read of page 0x1000 by 0x0018 faulted, reason 0x6\n\
         hv: error: fatal error; hv stops\n\
         hv: error: watchdog: CPU 2 has been in hv for 1500 ms\nhv: error: and more\n";
    assert_eq!(
        lost(0, stopped, None, false),
        Cause::Stopped("watchdog: CPU 2 has been in hv for 1500 ms".to_owned())
    );
    // Errors that hv went on after, before the report or at the log's end, never say why.
    let nonfatal = "hv: error: vmx: CPU 1: VMX capabilities unlike the bootstrap processor's: it runs \
        no guests\nhv: error: CPUID doesn't give the SMT level: only the bootstrap processor runs a \
        root vCPU\nhv: error: root vCPU 0: a machine check failed its entry: reflecting it as #MC\n\
        hv: error: VT-d unit 0 dropped faults: its fault-recording registers were full\n";
    let reported = format!(
        "{nonfatal}hv: error: fatal error; hv stops\n\
         hv: error: the boot pool can't spare the CPUs' stacks\n"
    );
    assert_eq!(
        lost(5, &reported, before, false),
        Cause::Stopped("the boot pool can't spare the CPUs' stacks".to_owned())
    );
    assert_eq!(lost(5, nonfatal, before, false), Cause::Unknown);
    assert_eq!(lost(5, nonfatal, before, true), Cause::Hung);
    // A report that logged nothing after the marker still says that hv stopped, and only the exact
    // marker is one.
    assert_eq!(
        lost(5, "hv: error: fatal error; hv stops\n", before, true),
        Cause::Stopped("fatal error; hv stops".to_owned())
    );
    let unlike = "hv: error: fatal error; hv stops later\nhv: error: and more\n";
    assert_eq!(lost(5, unlike, before, false), Cause::Unknown);
    // Past the ring's 64 KiB, the report still reads in order, as hv shows it.
    let long = format!(
        "{}hv: error: fatal error; hv stops\nhv: error: panic at \u{1}x\n",
        "hv: a line of filler\n".repeat(4000)
    );
    assert_eq!(
        lost(5, &long, before, false),
        Cause::Stopped("panic at ?x".to_owned())
    );
    // A region that no boot of hv wrote since the lost boot started holds an older boot's log.
    let stale = "hv: error: hv refuses to start: an older boot's\n";
    assert_eq!(lost(4, stale, before, true), Cause::Hung);
    assert_eq!(lost(4, stale, before, false), Cause::Unknown);
    assert_eq!(lost(5, "hv: version 0.1.0\n", before, true), Cause::Hung);
    assert_eq!(cause(None, before, false), Cause::Unknown);
}

/// A boot's record, `bootinfo.bin`, with the TCO's `readings` in its section 11, if any.
fn record(readings: Option<&[Reading]>) -> Vec<u8> {
    let mut buffer = [0; 256];
    let mut writer = Writer::new(&mut buffer).unwrap();
    writer.section(Tag::DMAR, |p| p.put(b"DMAR")).unwrap();
    if let Some(readings) = readings {
        let section =
            |p: &mut Payload<'_, '_>| readings.iter().try_for_each(|reading| p.entry(reading));
        writer.section(Tag::WATCHDOG, section).unwrap();
    }
    writer.finish().to_vec()
}

#[test]
fn the_next_boots_record_says_whether_the_watchdog_reset_the_machine() {
    let tco = |index, value| Reading {
        space: Reading::TCO,
        index,
        value,
    };
    // TCO1_STS, TCO2_STS, and TCO1_CNT, as hvloader reads them: SECOND_TO_STS is TCO2_STS's bit 1.
    let reset = [tco(4, 0x8), tco(6, 0x2), tco(8, 0x800)];
    assert_eq!(watchdog_reset(&record(Some(&reset))), Some(true));
    let first_only = [tco(4, 0x8), tco(6, 0x1), tco(8, 0)];
    assert_eq!(watchdog_reset(&record(Some(&first_only))), Some(false));
    // Without a reading of TCO2_STS, the record doesn't say, and the runner asks the driver.
    assert_eq!(watchdog_reset(&record(Some(&[tco(4, 0x8)]))), None);
    assert_eq!(watchdog_reset(&record(None)), None);
    assert_eq!(watchdog_reset(b"HVBMREC0"), None);
}
