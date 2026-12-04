// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::region::RegionKind;
use crate::table::Owner;

/// RAM at frames 0..0x100, and nothing else below 1 << 24.
fn regions() -> [Region; 1] {
    [Region {
        start: 0,
        pages: 0x100,
        kind: RegionKind::Ram,
    }]
}

#[test]
fn a_units_size_field_gives_its_registers_bytes() {
    assert_eq!(register_bytes(0), 0x1000);
    assert_eq!(register_bytes(2), 0x4000);
    assert_eq!(register_bytes(0xf), 0x800_0000);
    assert_eq!(register_bytes(0xf2), 0x4000);
}

#[test]
fn a_window_takes_every_frame_that_its_bytes_touch() {
    let rmrr = |base, last| Rmrr { base, last }.frames();
    assert_eq!(rmrr(0x1000, 0x1fff), Some(Range { start: 1, pages: 1 }));
    assert_eq!(rmrr(0x1800, 0x2800), Some(Range { start: 1, pages: 2 }));
    assert_eq!(rmrr(0x1800, 0x1800), Some(Range { start: 1, pages: 1 }));
    assert_eq!(
        rmrr(u64::MAX, u64::MAX),
        Some(Range {
            start: 0xf_ffff_ffff_ffff,
            pages: 1
        })
    );
    assert_eq!(rmrr(0x2000, 0x1fff), None);
    let unit = |base, size| Unit { base, size }.frames();
    assert_eq!(
        unit(0xfed9_0000, 0),
        Some(Range {
            start: 0xfed90,
            pages: 1
        })
    );
    assert_eq!(
        unit(0xfed9_0800, 1),
        Some(Range {
            start: 0xfed90,
            pages: 3
        })
    );
    assert_eq!(
        unit(0xffff_ffff_ffff_f000, 0),
        Some(Range {
            start: 0xf_ffff_ffff_ffff,
            pages: 1
        })
    );
    assert_eq!(unit(0xffff_ffff_ffff_f001, 0), None);
}

#[test]
fn boot_reserves_the_rmrrs_and_keeps_the_units_registers() {
    let rmrrs = [Rmrr {
        base: 0x1_0800,
        last: 0x1_1fff,
    }];
    let units = [Unit {
        base: 0xfed9_0000,
        size: 0,
    }];
    let table = FrameTable::boot_dmar(&regions(), 1 << 24, &[], &rmrrs, &units).unwrap();
    assert_eq!(table.owner(0xf), Owner::Root);
    assert_eq!(table.owner(0x10), Owner::Reserved);
    assert_eq!(table.owner(0x11), Owner::Reserved);
    assert_eq!(table.owner(0x12), Owner::Root);
    assert_eq!(table.owner(0xfed90), Owner::Hv);
    assert_eq!(table.owner(0xfed91), Owner::Reserved);
}

#[test]
fn boot_refuses_records_that_make_no_sense() {
    let boot = |rmrrs: &[Rmrr], units: &[Unit]| {
        FrameTable::boot_dmar(&regions(), 1 << 24, &[], rmrrs, units).err()
    };
    let empty = Rmrr {
        base: 0x2000,
        last: 0x1fff,
    };
    assert_eq!(boot(&[empty], &[]), Some(Refusal::Rmrr(empty)));
    let wraps = Unit {
        base: 0xffff_ffff_ffff_f000,
        size: 1,
    };
    assert_eq!(boot(&[], &[wraps]), Some(Refusal::Unit(wraps)));
    let unit = Unit {
        base: 0xfed9_0000,
        size: 0,
    };
    let over = Rmrr {
        base: 0xfed8_0000,
        last: 0xfed9_0000,
    };
    assert_eq!(
        boot(&[over], &[unit]),
        Some(Refusal::RmrrUnit { rmrr: over, unit })
    );
    let beyond = Rmrr {
        base: 1 << 36,
        last: (1 << 36) + 0xfff,
    };
    assert_eq!(
        boot(&[beyond], &[]),
        Some(Refusal::Firmware(Range {
            start: 1 << 24,
            pages: 1
        }))
    );
}
