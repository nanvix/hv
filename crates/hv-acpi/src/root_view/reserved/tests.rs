use super::*;
use crate::dmar::{ATSR, DRHD};
use crate::ivrs::{IVHD_10H, IVMD_ALL, IVMD_ALL_50H, IVMD_RANGE, IVMD_SELECT, IVMD_SELECT_51H};
use crate::testing::table;

fn dmar(structures: &[Vec<u8>]) -> Vec<u8> {
    let mut body = vec![38, 0];
    body.extend_from_slice(&[0; 10]);
    structures.iter().for_each(|s| body.extend_from_slice(s));
    table(b"DMAR", 1, &body)
}

/// An IVRS whose definition blocks are `blocks`, after IVinfo and the reserved bytes.
fn ivrs(blocks: &[Vec<u8>]) -> Vec<u8> {
    let mut body = vec![0; ivrs::FIXED_LEN - crate::sdt::HEADER_LEN];
    blocks.iter().for_each(|b| body.extend_from_slice(b));
    table(b"IVRS", 2, &body)
}

/// An IVMD of type `kind` (Table 112) for the `length` bytes from `start`, for DeviceID 0.
fn ivmd(kind: u8, flags: u8, start: u64, length: u64) -> Vec<u8> {
    let fixed = [&[kind, flags][..], &32u16.to_le_bytes(), &[0; 12]].concat();
    [
        fixed,
        start.to_le_bytes().to_vec(),
        length.to_le_bytes().to_vec(),
    ]
    .concat()
}

const EMPTY: Reserved = Reserved {
    start: 0,
    end: 0,
    kind: ReservedKind::Tables,
};

fn structure(kind: u16, fields: &[u8]) -> Vec<u8> {
    let len = u16::try_from(4 + fields.len()).unwrap();
    [&kind.to_le_bytes(), &len.to_le_bytes(), fields].concat()
}

fn rmrr(base: u64, limit: u64) -> Vec<u8> {
    let fields = [&[0; 4][..], &base.to_le_bytes(), &limit.to_le_bytes()].concat();
    structure(RMRR, &fields)
}

const VIEW: RootView = RootView {
    rsdp: 0x1f_f000,
    madt: 0x1f_f028,
    xsdt: 0x1f_f0b8,
    rsdt: 0x1f_f110,
    hvctl: None,
    len: 0x1100,
};

#[test]
fn reserves_every_rmrr_then_the_view() {
    let drhd = structure(DRHD, &[0; 12]);
    let atsr = structure(ATSR, &[0; 4]);
    let bytes = dmar(&[
        drhd,
        rmrr(0x7d00_0000, 0x7d7f_ffff),
        atsr,
        rmrr(0x7e00_0000, 0x7e00_0fff),
    ]);
    let mut out = [Reserved {
        start: 0,
        end: 0,
        kind: ReservedKind::Tables,
    }; 4];
    assert_eq!(reserved(Some(&bytes), None, &VIEW, &mut out), Ok(3));
    let rmrr = |start, end| Reserved {
        start,
        end,
        kind: ReservedKind::Rmrr,
    };
    let view = Reserved {
        start: 0x1f_f000,
        end: 0x20_1000,
        kind: ReservedKind::Tables,
    };
    assert_eq!(
        out[..3],
        [
            rmrr(0x7d00_0000, 0x7d80_0000),
            rmrr(0x7e00_0000, 0x7e00_1000),
            view
        ]
    );
    assert_eq!(reserved(None, None, &VIEW, &mut out), Ok(1));
    assert_eq!(out[0], view);
}

#[test]
fn rejects_unaligned_rmrrs_and_too_little_room() {
    let mut out = [Reserved {
        start: 0,
        end: 0,
        kind: ReservedKind::Tables,
    }; 1];
    for (base, limit) in [
        (0x1000, 0x1ffe),
        (0x1001, 0x1fff),
        (0x2000, 0xfff),
        (0, u64::MAX),
    ] {
        let bytes = dmar(&[rmrr(base, limit)]);
        assert_eq!(
            reserved(Some(&bytes), None, &VIEW, &mut out),
            Err(Error::Alignment)
        );
    }
    let bytes = dmar(&[rmrr(0x1000, 0x1fff)]);
    assert_eq!(
        reserved(Some(&bytes), None, &VIEW, &mut out),
        Err(Error::Space)
    );
    assert_eq!(reserved(None, None, &VIEW, &mut []), Err(Error::Space));
}

/// Each IVMD that reports any memory, of any type and with any flags, reserves every page that its
/// range touches, after the RMRRs and before the view; IVHDs reserve nothing.
#[test]
fn reserves_every_ivmd_rounded_out_to_whole_pages() {
    let ivhd = [&[IVHD_10H, 0][..], &24u16.to_le_bytes(), &[0; 20]].concat();
    let table = ivrs(&[
        ivhd,
        // Unity, readable and writable, in whole pages.
        ivmd(IVMD_ALL, 0x7, 0x7f00_0000, 0x10_0000),
        // An exclusion range within one page.
        ivmd(IVMD_SELECT, 0x8, 0x1234, 0x10),
        // A range that no device may reach, across a page boundary.
        ivmd(IVMD_RANGE, 0, 0x1ff0, 0x20),
        // An empty range.
        ivmd(IVMD_ALL, 0x7, 0x9000, 0),
        // The first two again, as types 50h and 51h.
        ivmd(IVMD_ALL_50H, 0x7, 0x7f00_0000, 0x10_0000),
        ivmd(IVMD_SELECT_51H, 0x8, 0x1234, 0x10),
    ]);
    let bytes = dmar(&[rmrr(0x7d00_0000, 0x7d7f_ffff)]);
    let mut out = [EMPTY; 7];
    assert_eq!(reserved(Some(&bytes), Some(&table), &VIEW, &mut out), Ok(7));
    let ivmd = |start, end| Reserved {
        start,
        end,
        kind: ReservedKind::Ivmd,
    };
    let rmrr = Reserved {
        start: 0x7d00_0000,
        end: 0x7d80_0000,
        kind: ReservedKind::Rmrr,
    };
    let view = Reserved {
        start: 0x1f_f000,
        end: 0x20_1000,
        kind: ReservedKind::Tables,
    };
    assert_eq!(
        out,
        [
            rmrr,
            ivmd(0x7f00_0000, 0x7f10_0000),
            ivmd(0x1000, 0x2000),
            ivmd(0x1000, 0x3000),
            ivmd(0x7f00_0000, 0x7f10_0000),
            ivmd(0x1000, 0x2000),
            view
        ]
    );
}

/// An IVMD whose range runs into the address space's last page, an IVRS whose blocks don't parse,
/// and too little room fail; a range that ends where the last page starts is reserved.
#[test]
fn refuses_ivmds_that_it_cant_reserve() {
    let mut out = [EMPTY; 2];
    for (start, length) in [
        (MAX_END, 1),
        (MAX_END - 0x10, 0x11),
        (u64::MAX, 1),
        (1, u64::MAX),
    ] {
        let table = ivrs(&[ivmd(IVMD_ALL, 0x7, start, length)]);
        assert_eq!(
            reserved(None, Some(&table), &VIEW, &mut out),
            Err(Error::Range)
        );
    }
    let short = [&[IVMD_ALL, 0][..], &24u16.to_le_bytes(), &[0; 20]].concat();
    let table = ivrs(&[short]);
    assert_eq!(
        reserved(None, Some(&table), &VIEW, &mut out),
        Err(Error::Entry)
    );
    let table = ivrs(&[ivmd(IVMD_ALL, 0x7, MAX_END - 0x1800, 0x1800)]);
    assert_eq!(reserved(None, Some(&table), &VIEW, &mut out), Ok(2));
    let top = Reserved {
        start: MAX_END - 0x2000,
        end: MAX_END,
        kind: ReservedKind::Ivmd,
    };
    assert_eq!(out[0], top);
    assert_eq!(
        reserved(None, Some(&table), &VIEW, &mut out[..1]),
        Err(Error::Space)
    );
}
