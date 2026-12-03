// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const UC: u8 = 0;
const WC: u8 = 1;
const WT: u8 = 4;
const WP: u8 = 5;
const WB: u8 = 6;

/// IA32_MTRR_DEF_TYPE's E and FE flags.
const E: u64 = 1 << 11;
const FE: u64 = 1 << 10;
/// IA32_MTRR_PHYSMASKn's valid flag.
const V: u64 = 1 << 11;

/// Eight fixed ranges of type `t`.
const fn eight(t: u8) -> u64 {
    u64::from_le_bytes([t; 8])
}

/// WB RAM below 640 KiB, the VGA window UC, the video BIOS WP, and the system BIOS WP.
const FIXED: [u64; 11] = [
    eight(WB),
    eight(WB),
    eight(UC),
    eight(WP),
    eight(WB),
    eight(WB),
    eight(WB),
    eight(WB),
    eight(WB),
    eight(WB),
    eight(WP),
];

/// The masks of 64 GiB, 2 GiB, and 1 GiB ranges with MAXPHYADDR 39, valid.
const SIZE_64G: u64 = 0x70_0000_0000 | V;
const SIZE_2G: u64 = 0x7f_8000_0000 | V;
const SIZE_1G: u64 = 0x7f_c000_0000 | V;

fn mtrrs(def_type: u64, variable: &[(u64, u64)]) -> MtrrValues<'_> {
    MtrrValues {
        def_type,
        fixed: FIXED,
        variable,
        maxphyaddr: 39,
    }
}

#[test]
fn without_the_mtrrs_everything_is_uc() {
    let variable = [(u64::from(WB), SIZE_64G)];
    let m = mtrrs(u64::from(WB) | FE, &variable);
    for pa in [0, 0xa_0000, 0x10_0000, 0x1_0000_0000] {
        assert_eq!(mtrr_type_at(&m, pa), Some(UC));
    }
}

#[test]
fn the_fixed_ranges_type_the_first_mib() {
    let m = mtrrs(E | FE, &[]);
    for (pa, t) in [
        (0, WB),
        (0x9_f000, WB),
        (0xa_0000, UC),
        (0xb_ffff, UC),
        (0xc_0000, WP),
        (0xc_8000, WB),
        (0xf_7fff, WB),
        (0xf_8000, WP),
        (0xf_ffff, WP),
        (0x10_0000, UC),
    ] {
        assert_eq!(mtrr_type_at(&m, pa), Some(t), "{pa:#x}");
    }
    let m = mtrrs(E | u64::from(WB), &[]);
    assert_eq!(mtrr_type_at(&m, 0xa_0000), Some(WB));
}

#[test]
fn variable_ranges_and_their_overlaps() {
    let variable = [
        (u64::from(WB), SIZE_64G),
        (0x8000_0000 | u64::from(UC), SIZE_2G),
        (0x1_0000_0000 | u64::from(WT), SIZE_1G),
        (0x2_0000_0000 | u64::from(WC), SIZE_1G),
        (0x1000 | u64::from(UC), 0x7f_ffff_f000),
    ];
    let m = mtrrs(E | FE, &variable);
    for (pa, t) in [
        (0x10_0000, Some(WB)),
        (0x7fff_ffff, Some(WB)),
        (0x8000_0000, Some(UC)),
        (0xffff_ffff, Some(UC)),
        (0x1_0000_0000, Some(WT)),
        (0x1_4000_0000, Some(WB)),
        (0x2_0000_0000, None),
        (0x10_0000_0000, Some(UC)),
    ] {
        assert_eq!(mtrr_type_at(&m, pa), t, "{pa:#x}");
    }
    assert_eq!(mtrr_type_at(&mtrrs(E, &variable), 0x1000), Some(WB));
}

#[test]
fn a_reserved_default_type_leaves_the_type_undefined() {
    let variable = [(0x4000_0000 | u64::from(WB), SIZE_1G)];
    let m = mtrrs(E | 2, &variable);
    assert_eq!(mtrr_type_at(&m, 0x4000_0000), Some(WB));
    assert_eq!(mtrr_type_at(&m, 0), None);
}

#[test]
fn mmio_takes_only_uncached_types() {
    for kind in [Kind::Ram, Kind::Reserved] {
        assert_eq!(memtype(kind, None), UC);
        for t in [UC, WC, WT, WP, WB] {
            assert_eq!(memtype(kind, Some(t)), t);
        }
    }
    assert_eq!(memtype(Kind::Mmio, Some(WC)), WC);
    for t in [None, Some(UC), Some(WT), Some(WP), Some(WB)] {
        assert_eq!(memtype(Kind::Mmio, t), UC);
    }
}

extern crate std;
use std::vec::Vec;

const SIZE_4G: u64 = 0x7f_0000_0000 | V;
const SIZE_256M: u64 = 0x7f_f000_0000 | V;

/// A machine's variable ranges, over a UC default: WB below 2 GiB and from 4 to 8 GiB, and a WC
/// framebuffer at 3 GiB.
const MACHINE: [(u64, u64); 3] = [
    (WB as u64, SIZE_2G),
    (0x1_0000_0000 | WB as u64, SIZE_4G),
    (0xc000_0000 | WC as u64, SIZE_256M),
];

/// The runs that cover the frames from `start` to `end`, of `kind`, as (start, end, memory type).
fn runs(m: &MtrrValues, start: u64, end: u64, kind: Kind) -> Vec<(u64, u64, u8)> {
    let region = Region {
        start,
        pages: (end - start) / 0x1000,
        kind,
    };
    let mut out = Vec::new();
    let mut pa = start;
    while pa < end {
        let r = run_at(m, &region, pa);
        assert_eq!(r.start, pa);
        out.push((pa, pa + r.pages * 0x1000, r.memtype));
        pa += r.pages * 0x1000;
    }
    out
}

#[test]
fn runs_reach_as_far_as_the_type() {
    let m = mtrrs(E | FE, &MACHINE);
    assert_eq!(
        runs(&m, 0x10_0000, 0x8000_0000, Kind::Ram),
        [(0x10_0000, 0x8000_0000, WB)]
    );
    assert_eq!(
        runs(&m, 0x1_0000_0000, 0x1_8000_0000, Kind::Ram),
        [(0x1_0000_0000, 0x1_8000_0000, WB)]
    );
    assert_eq!(
        runs(&m, 0x7000_0000, 0x9000_0000, Kind::Ram),
        [
            (0x7000_0000, 0x8000_0000, WB),
            (0x8000_0000, 0x9000_0000, UC)
        ]
    );
}

#[test]
fn mmio_runs_keep_write_combining() {
    let m = mtrrs(E | FE, &MACHINE);
    assert_eq!(
        runs(&m, 0xc000_0000, 0xd000_0000, Kind::Mmio),
        [(0xc000_0000, 0xd000_0000, WC)]
    );
    assert_eq!(
        runs(&m, 0x7fff_0000, 0x8001_0000, Kind::Mmio),
        [(0x7fff_0000, 0x8001_0000, UC)]
    );
}

#[test]
fn runs_follow_the_fixed_ranges() {
    let m = mtrrs(E | FE, &MACHINE);
    assert_eq!(runs(&m, 0, 0xa_0000, Kind::Ram), [(0, 0xa_0000, WB)]);
    assert_eq!(
        runs(&m, 0xf_0000, 0x20_0000, Kind::Reserved),
        [
            (0xf_0000, 0xf_8000, WB),
            (0xf_8000, 0x10_0000, WP),
            (0x10_0000, 0x20_0000, WB)
        ]
    );
    let off = mtrrs(u64::from(WB), &MACHINE);
    assert_eq!(
        runs(&off, 0, 0x1_0000_0000, Kind::Ram),
        [(0, 0x1_0000_0000, UC)]
    );
}

/// The address bits of IA32_MTRR_PHYSMASKn with MAXPHYADDR 39: the `field` that `boundary` takes.
const FIELD: u64 = 0x7f_ffff_f000;

#[test]
fn a_small_range_cuts_runs_only_at_its_edges() {
    let variable = [(0x20_0000 | u64::from(UC), FIELD | V)];
    let m = mtrrs(E | u64::from(WB), &variable);
    assert_eq!(boundary(&m, FIELD, 0x10_0000), 0x20_0000);
    assert_eq!(boundary(&m, FIELD, 0x20_0000), 0x20_1000);
    assert_eq!(boundary(&m, FIELD, 0x1_0000_0000), 0x80_0000_0000);
    assert_eq!(
        runs(&m, 0x1_0000_0000, 0x1_4000_0000, Kind::Ram),
        [(0x1_0000_0000, 0x1_4000_0000, WB)]
    );
    // A mask with a hole maps the 4 KiB at 2 MiB and again 1 GiB above it, so runs stop at the end
    // of every block that the mask's lowest bit selects.
    let holed = [(0x20_0000 | u64::from(UC), (FIELD & !(1 << 30)) | V)];
    let m = mtrrs(E | u64::from(WB), &holed);
    assert_eq!(boundary(&m, FIELD, 0x1_0000_0000), 0x1_0000_1000);
}
