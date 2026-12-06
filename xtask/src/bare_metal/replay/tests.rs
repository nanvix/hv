// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_bm_format::bootinfo::{MemoryMap, Record, Writer};

use super::{fill, predictions, within_means};
use crate::bare_metal::predict::{Check, Predictions};

/// hvloader's record of a native boot under QEMU, with TCG on q35, whose host bridge's locks hv
/// doesn't know: the replay crate's own fixture.
const NATIVE: &[u8] =
    include_bytes!("../../../../crates/hv-bm-replay/tests/records/native-boot0.bin");

/// The line that hv logs for q35's host bridge.
const BRIDGE: &str = "hv refuses to start: hv doesn't know the lock bits of host bridge 8086:29c0";

fn check(id: &str, verdict: &str, detail: Option<&str>) -> Check {
    Check {
        id: id.to_owned(),
        verdict: verdict.to_owned(),
        stops: true,
        message: None,
        detail: detail.map(str::to_owned),
    }
}

fn verdicts(predictions: &Predictions) -> Vec<(&str, &str)> {
    (predictions.checks.iter())
        .map(|check| (check.id.as_str(), check.verdict.as_str()))
        .collect()
}

#[test]
fn replays_a_record() {
    // A native record shows no BootInfo, and no override of hv.toml's, so hv stops at the bridge.
    let replayed = predictions(NATIVE).unwrap();
    let decided = [("bootinfo", "unknown"), ("locks-host-bridge", "refuse")];
    assert_eq!(verdicts(&replayed), decided);
    let bridge = &replayed.checks[1];
    assert_eq!(
        (bridge.stops, bridge.message.as_deref()),
        (true, Some(BRIDGE))
    );
    assert!(predictions(b"not a record").is_none());
}

#[test]
fn decides_only_what_the_probe_leaves_to_it() {
    let left = Some("the replay decides");
    let probe = |bridge| Predictions {
        checks: vec![
            check("x2apic", "pass", None),
            check("bootinfo", "unknown", left),
            check("locks-host-bridge", "unknown", bridge),
            check("locks-closed", "unknown", left),
        ],
        children_on_every_cpu: Some(true),
        cpus_without_children: Vec::new(),
    };
    let replayed = predictions(NATIVE).unwrap();
    // The replay can't decide BootInfo on a native boot, and stops at the bridge, as hv does.
    let mut filled = probe(left);
    fill(&mut filled, &replayed);
    let expected = [
        ("x2apic", "pass"),
        ("bootinfo", "unknown"),
        ("locks-host-bridge", "refuse"),
        ("locks-closed", "unknown"),
    ];
    assert_eq!(verdicts(&filled), expected);
    assert_eq!(filled.checks[2].message.as_deref(), Some(BRIDGE));
    // A check that the probe couldn't decide for a reason of its own stays undecided.
    let mut own = probe(Some("the probe couldn't read the host bridge's ID"));
    fill(&mut own, &replayed);
    assert_eq!(own.checks[2].verdict, "unknown");
}

/// A record of `descriptors` alone, UEFI memory descriptors of 48 bytes.
fn record(descriptors: &[u8]) -> Vec<u8> {
    let mut buffer = vec![0; 4096];
    let mut writer = Writer::new(&mut buffer).unwrap();
    let map = MemoryMap {
        descriptor_size: 48,
        descriptor_version: 1,
        descriptors,
    };
    writer.memory_map(&map).unwrap();
    writer.finish().to_vec()
}

/// A UEFI memory descriptor of `kind`, from `start` for `pages` pages.
fn descriptor(kind: u32, start: u64, pages: u64) -> Vec<u8> {
    let mut bytes = vec![0; 48];
    bytes[..4].copy_from_slice(&kind.to_le_bytes());
    bytes[8..16].copy_from_slice(&start.to_le_bytes());
    bytes[24..32].copy_from_slice(&pages.to_le_bytes());
    bytes
}

#[test]
fn replays_only_memory_within_the_hosts_means() {
    let means = |descriptors: &[u8]| within_means(&Record::parse(&record(descriptors)).unwrap());
    // MMIO far beyond 1 TiB gets no codes in the frame table, but memory there would.
    let mmio = [descriptor(7, 0x10_0000, 0x100), descriptor(11, 1 << 45, 1)].concat();
    assert!(means(&mmio));
    assert!(!means(&descriptor(7, 1 << 41, 1)));
    assert!(within_means(&Record::parse(NATIVE).unwrap()));
}
