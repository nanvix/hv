// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::alloc::{Layout, alloc_zeroed, dealloc};

use hv_console::persist::Region;

use super::{Prevlog, cause};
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

#[test]
fn copies_of_hvs_region_read_back_its_log_in_order() {
    let log = Prevlog::parse(&region(7, b"hv: version 0.1.0\nhv: starting the root\n")).unwrap();
    assert_eq!(log.boot, 7);
    assert_eq!(log.text, b"hv: version 0.1.0\nhv: starting the root\n");
    // Past the ring's 64 KiB, the oldest bytes are gone, and the rest stays in order.
    let long: Vec<u8> = (0..70_000u32).map(|i| b'a' + (i % 26) as u8).collect();
    let log = Prevlog::parse(&region(8, &long)).unwrap();
    assert_eq!(log.text, long[70_000 - 0x1_0000..]);
}

#[test]
fn only_a_region_whose_header_checks_out_has_a_log() {
    let good = region(7, b"hv: version 0.1.0\n");
    for at in [0, 8, 12, 16, 24] {
        let mut bad = good.clone();
        bad[at] ^= 1;
        assert!(Prevlog::parse(&bad).is_none(), "byte {at}");
    }
    assert!(Prevlog::parse(&good[..good.len() - 1]).is_none());
    assert!(Prevlog::parse(&[]).is_none());
}

#[test]
fn the_lost_boots_log_says_why_it_ended() {
    let log = |boot, text: &str| Prevlog::parse(&region(boot, text.as_bytes())).unwrap();
    let before = log(4, "hv: version 0.1.0\nhv: starting the root\n");
    // hv's marker starts a fatal error's report, whose first line says why.
    let refused = log(
        5,
        "hv: version 0.1.0\nhv: error: VT-d unit 0: slow\nhv: error: fatal error; hv stops\n\
         hv: error: hv refuses to start: the firmware lists no DMAR\n",
    );
    let no_dmar = Cause::Refused("hv refuses to start: the firmware lists no DMAR".to_owned());
    assert_eq!(cause(Some(&refused), Some(&before), true), no_dmar);
    // A refusal's line says so by itself, as before hv logged the marker.
    let unmarked = log(
        5,
        "hv: error: hv refuses to start: the firmware lists no DMAR\n",
    );
    assert_eq!(cause(Some(&unmarked), Some(&before), false), no_dmar);
    // After `fresh`, the lost boot has no `before`, and its log may carry any boot number. The lines
    // that hv replays from the boot before don't count, its marker included.
    let stopped = log(
        0,
        "hv: error: previous boot: fatal error; hv stops\n\
         hv: error: previous boot: panic at hv/src/old.rs:1:1: old\n\
         hv: error: VT-d unit 0: DMA read of page 0x1000 by 0x0018 faulted, reason 0x6\n\
         hv: error: fatal error; hv stops\n\
         hv: error: watchdog: CPU 2 has been in hv for 1500 ms\nhv: error: and more\n",
    );
    assert_eq!(
        cause(Some(&stopped), None, false),
        Cause::Stopped("watchdog: CPU 2 has been in hv for 1500 ms".to_owned())
    );
    // Errors that hv went on after, before the report or at the log's end, never say why.
    let nonfatal = "hv: error: vmx: CPU 1: VMX capabilities unlike the bootstrap processor's: it runs \
        no guests\nhv: error: CPUID doesn't give the SMT level: only the bootstrap processor runs a \
        root vCPU\nhv: error: root vCPU 0: a machine check failed its entry: reflecting it as #MC\n\
        hv: error: VT-d unit 0 dropped faults: its fault-recording registers were full\n";
    let reported = log(
        5,
        &format!(
            "{nonfatal}hv: error: fatal error; hv stops\nhv: error: the boot pool can't spare the CPUs' stacks\n"
        ),
    );
    assert_eq!(
        cause(Some(&reported), Some(&before), false),
        Cause::Stopped("the boot pool can't spare the CPUs' stacks".to_owned())
    );
    let trailing = log(5, nonfatal);
    assert_eq!(cause(Some(&trailing), Some(&before), false), Cause::Unknown);
    assert_eq!(cause(Some(&trailing), Some(&before), true), Cause::Hung);
    // A report that logged nothing after the marker still says that hv stopped, and only the exact
    // marker is one.
    let bare = log(5, "hv: error: fatal error; hv stops\n");
    assert_eq!(
        cause(Some(&bare), Some(&before), true),
        Cause::Stopped("fatal error; hv stops".to_owned())
    );
    let unlike = log(
        5,
        "hv: error: fatal error; hv stops later\nhv: error: and more\n",
    );
    assert_eq!(cause(Some(&unlike), Some(&before), false), Cause::Unknown);
    // A region that no boot of hv wrote since the lost boot started holds an older boot's log.
    let stale = log(4, "hv: error: hv refuses to start: an older boot's\n");
    assert_eq!(cause(Some(&stale), Some(&before), true), Cause::Hung);
    assert_eq!(cause(Some(&stale), Some(&before), false), Cause::Unknown);
    let quiet = log(5, "hv: version 0.1.0\n");
    assert_eq!(cause(Some(&quiet), Some(&before), true), Cause::Hung);
    assert_eq!(cause(None, Some(&before), false), Cause::Unknown);
}
