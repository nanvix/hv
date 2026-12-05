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
    let rmrr = |base, last| Reserved { base, last }.frames();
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
    let rmrrs = [Reserved {
        base: 0x1_0800,
        last: 0x1_1fff,
    }];
    let units = [Unit {
        base: 0xfed9_0000,
        size: 0,
    }];
    let table = FrameTable::boot_iommu(&regions(), 1 << 24, &[], &rmrrs, &units).unwrap();
    assert_eq!(table.owner(0xf), Owner::Root);
    assert_eq!(table.owner(0x10), Owner::Reserved);
    assert_eq!(table.owner(0x11), Owner::Reserved);
    assert_eq!(table.owner(0x12), Owner::Root);
    assert_eq!(table.owner(0xfed90), Owner::Hv);
    assert_eq!(table.owner(0xfed91), Owner::Reserved);
}

#[test]
fn boot_refuses_records_that_make_no_sense() {
    let boot = |rmrrs: &[Reserved], units: &[Unit]| {
        FrameTable::boot_iommu(&regions(), 1 << 24, &[], rmrrs, units).err()
    };
    let empty = Reserved {
        base: 0x2000,
        last: 0x1fff,
    };
    assert_eq!(boot(&[empty], &[]), Some(Refusal::Reserved(empty)));
    let wraps = Unit {
        base: 0xffff_ffff_ffff_f000,
        size: 1,
    };
    assert_eq!(boot(&[], &[wraps]), Some(Refusal::Unit(wraps)));
    let unit = Unit {
        base: 0xfed9_0000,
        size: 0,
    };
    let over = Reserved {
        base: 0xfed8_0000,
        last: 0xfed9_0000,
    };
    assert_eq!(
        boot(&[over], &[unit]),
        Some(Refusal::ReservedUnit { memory: over, unit })
    );
    let beyond = Reserved {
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

#[test]
fn the_identity_domain_stops_at_the_memory_that_the_platform_describes() {
    // The span covers the first 4 GiB, frames 0..1 << 20, of a table of 1 << 24 frames.
    let table = FrameTable::boot_iommu(&regions(), 1 << 24, &[], &[], &[]).unwrap();
    let above = Reserved {
        base: 0x2_0000_0800,
        last: 0x2_0000_1000,
    };
    let beyond = Reserved {
        base: 1 << 40,
        last: (1 << 40) + 0xfff,
    };
    let empty = Reserved {
        base: 1 << 40,
        last: (1 << 40) - 1,
    };
    // DMA addresses of 39 bits.
    assert_eq!(table.domain_bound(39, &[]), 1 << 20);
    assert_eq!(table.domain_bound(39, &[above, empty]), 0x20_0002);
    assert_eq!(table.domain_bound(32, &[above]), 1 << 20);
    assert_eq!(table.domain_bound(39, &[beyond]), 1 << 24);
    assert_eq!(table.domain_bound(24, &[beyond]), 1 << 12);
    assert_eq!(table.domain_bound(6, &[]), 1);
    // DMA addresses of 52 bits, past what the domain's 4-level tables translate.
    let far = Reserved {
        base: 1 << 50,
        last: (1 << 50) + 0xfff,
    };
    let wide = FrameTable::boot_iommu(&regions(), 1 << 40, &[], &[], &[]).unwrap();
    assert_eq!(wide.domain_bound(52, &[far]), 1 << 36);
}
