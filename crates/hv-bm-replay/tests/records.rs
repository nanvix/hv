// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The replay over records that hvloader wrote under QEMU, with TCG on q35 and intel-iommu: the
//! first boot of hv in the oneshot scenario, and a native boot. Each record is whole, with its end
//! marker: BootInfo, the memory map, the DMAR, CPUID, the VMX and lock readings, the root's command
//! line, VT-d's units, the MTRRs, VT-d's queues, the watchdog, and the processor's own VT-d units,
//! of which a native boot records no BootInfo and no command line. Under TCG, the processor has no
//! VMX, and q35's host bridge is one whose locks and VT-d units hv doesn't know, so the last
//! section is empty. Re-record the files when BootInfo's layout or hvloader's sections change.

use hv_bm_format::bootinfo::Record;
use hv_bm_replay::{Census, Replay, Verdict, replay};
use hv_mm::frames::PoolSize;

use Verdict::{Pass, Refuse, Unknown};

/// Replays the record `bytes`.
fn replayed(bytes: &[u8]) -> Replay {
    replay(&Record::parse(bytes).unwrap())
}

/// Each check's name and verdict.
fn verdicts(replay: &Replay) -> Vec<(&'static str, Verdict)> {
    (replay.checks.iter())
        .map(|check| (check.id, check.verdict))
        .collect()
}

#[test]
fn replays_a_boot_of_hv_under_qemu() {
    let replay = replayed(include_bytes!("records/oneshot-boot0.bin"));
    // hv.toml's override lets hv start on a host bridge whose locks it doesn't know, and hv runs no
    // root on a processor without VMX.
    let checks = [
        ("bootinfo", Pass),
        ("locks-host-bridge", Refuse),
        ("dmar-present", Pass),
        ("dmar-table", Pass),
        ("dmar-units", Pass),
        ("dmar-unit-count", Pass),
        ("dmar-unit-window", Pass),
        ("dmar-own-units", Pass),
        ("frame-table", Pass),
        ("vtd-pool-reach", Pass),
        ("vtd-clflush", Pass),
        ("vtd-units", Pass),
        // The record doesn't show what else hv's heap takes of the boot pool.
        ("vtd-domain-pool", Unknown),
        ("vtd-takeover", Pass),
        ("root-mtrrs", Pass),
        ("root-maxphyaddr", Pass),
        ("root-ept", Pass),
        // Nor the other CPUs.
        ("mitigations", Unknown),
    ];
    assert_eq!(verdicts(&replay), checks);
    assert!(!(replay.notes.iter()).any(|note| note.contains("cut short")));
    let bridge = &replay.checks[1];
    assert_eq!((bridge.stops, bridge.message.as_deref()), (false, None));
    let census = Census {
        frames: 0x1000_0000,
        span: 0x10_0000,
        hv: 0x659c,
        root: 0x1_9428,
        reserved: 0xffe_063c,
        bound: 0x10_0000,
        pool: PoolSize {
            capacity: 0x650,
            bytes: 0x3287,
        },
    };
    assert_eq!(replay.census, Some(census));
}

#[test]
fn replays_a_native_boot_under_qemu() {
    let replay = replayed(include_bytes!("records/native-boot0.bin"));
    assert!(!(replay.notes.iter()).any(|note| note.contains("cut short")));
    // A native boot's record doesn't show hv.toml's override, without which hv refuses q35's host
    // bridge.
    assert_eq!(
        verdicts(&replay),
        [("bootinfo", Unknown), ("locks-host-bridge", Refuse)]
    );
    let line = (replay.checks.last()).and_then(|check| check.message.as_deref());
    let refusal = "hv refuses to start: hv doesn't know the lock bits of host bridge 8086:29c0";
    assert_eq!(line, Some(refusal));
}
