// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's MSR policy: the table's shape, and what it says about the MSRs that matter.

use hv_partition::root::msr::{Kind, TABLE, exits, kind};

#[test]
fn table_is_sorted_and_disjoint() {
    for (first, last, ..) in TABLE {
        assert!(first <= last, "{first:#x}");
    }
    for pair in TABLE.windows(2) {
        assert!(pair[0].1 < pair[1].0, "{:#x}", pair[1].0);
    }
}

#[test]
fn every_range_decides_its_msrs() {
    for (first, last, read, write) in TABLE {
        for msr in [first, last, first + (last - first) / 2] {
            assert_eq!(
                (kind(msr, false), kind(msr, true)),
                (read, write),
                "{msr:#x}"
            );
            assert_eq!(exits(msr, false), read != Kind::Native, "{msr:#x}");
            assert_eq!(exits(msr, true), write != Kind::Native, "{msr:#x}");
        }
    }
}

#[test]
fn unlisted_msrs_are_denied() {
    for msr in [
        0x0, 0x6, 0x11, 0x9b, 0x480, 0x493, 0x560, 0x570, 0x600, 0x3f1, 0x1d0, 0x17d0,
    ] {
        assert_eq!(
            (kind(msr, false), kind(msr, true)),
            (Kind::Gp, Kind::Gp),
            "{msr:#x}"
        );
    }
    for msr in [
        0x2000,
        0x4000_0000,
        0xc000_0000,
        0xc000_0104,
        0xc001_0000,
        u32::MAX,
    ] {
        assert!(exits(msr, false) && exits(msr, true), "{msr:#x}");
    }
}

/// The root owns the PMU that IA32_PERF_CAPABILITIES describes, top-down metrics included.
#[test]
fn performance_monitoring_is_native() {
    for msr in [0xc1, 0x186, 0x309, 0x30c, 0x329, 0x345, 0x38f] {
        assert_eq!(
            (kind(msr, false), kind(msr, true)),
            (Kind::Native, Kind::Native),
            "{msr:#x}"
        );
    }
}

#[test]
fn virtualized_msrs_reach_their_handlers() {
    let cases = [
        (0x1b, Kind::Native, Kind::ApicBase),
        (0x3a, Kind::FeatureControl, Kind::Gp),
        (0x79, Kind::Native, Kind::MicrocodeUpdate),
        (0xbd, Kind::XapicDisableStatus, Kind::Gp),
        (0xfe, Kind::Mtrr, Kind::Gp),
        (0x10a, Kind::ArchCapabilities, Kind::Gp),
        (0x1d9, Kind::Native, Kind::DebugCtl),
        (0x20f, Kind::Mtrr, Kind::Mtrr),
        (0x2ff, Kind::Mtrr, Kind::Mtrr),
        (0x830, Kind::Native, Kind::Icr),
        (0x982, Kind::Native, Kind::Gp),
        (0xda0, Kind::Native, Kind::Xss),
    ];
    for (msr, read, write) in cases {
        assert_eq!(
            (kind(msr, false), kind(msr, true)),
            (read, write),
            "{msr:#x}"
        );
    }
}
