// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The replay over records that hvloader wrote under QEMU, with TCG on q35 and intel-iommu: the
//! first boot of hv in the oneshot scenario, and a native boot. hvloader recorded BootInfo, the
//! memory map, the DMAR, CPUID, and the root's command line, and not yet the MSR, host-bridge, and
//! VT-d readings. Re-record them when BootInfo's layout or hvloader's sections change.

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
    // The record has no lock readings yet. QEMU's processor has no VMX under TCG, so hv runs no
    // root.
    let checks = [
        ("bootinfo", Pass),
        ("locks-host-bridge", Unknown),
        ("dmar-present", Pass),
        ("dmar-table", Pass),
        ("dmar-units", Pass),
        ("dmar-unit-count", Pass),
        ("dmar-unit-window", Pass),
        ("frame-table", Pass),
        ("root-mtrrs", Pass),
        ("root-maxphyaddr", Pass),
        ("root-ept", Pass),
    ];
    assert_eq!(verdicts(&replay), checks);
    let census = Census {
        frames: 0x1000_0000,
        span: 0x10_0000,
        hv: 0x5324,
        root: 0x1_a6a0,
        reserved: 0xffe_063c,
        bound: 0x10_0000,
        pool: PoolSize {
            capacity: 0x69a,
            bytes: 0x34d7,
        },
    };
    assert_eq!(replay.census, Some(census));
}

#[test]
fn replays_a_native_boot_under_qemu() {
    let replay = replayed(include_bytes!("records/native-boot0.bin"));
    // QEMU's DMAR has no unit that catches every device. hv refuses that unless hv.toml's override
    // lets it, which a native boot's record doesn't show.
    let checks = [
        ("bootinfo", Unknown),
        ("locks-host-bridge", Unknown),
        ("dmar-present", Pass),
        ("dmar-table", Pass),
        ("dmar-units", Refuse),
    ];
    assert_eq!(verdicts(&replay), checks);
    let line = (replay.checks.last()).and_then(|check| check.message.as_deref());
    assert_eq!(
        line,
        Some("hv refuses to start: the DMAR's units: NoCatchAll")
    );
}
