use super::*;
use crate::dmar::{ATSR, DRHD};
use crate::testing::table;

fn dmar(structures: &[Vec<u8>]) -> Vec<u8> {
    let mut body = vec![38, 0];
    body.extend_from_slice(&[0; 10]);
    structures.iter().for_each(|s| body.extend_from_slice(s));
    table(b"DMAR", 1, &body)
}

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
    assert_eq!(reserved(Some(&bytes), &VIEW, &mut out), Ok(3));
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
    assert_eq!(reserved(None, &VIEW, &mut out), Ok(1));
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
            reserved(Some(&bytes), &VIEW, &mut out),
            Err(Error::Alignment)
        );
    }
    let bytes = dmar(&[rmrr(0x1000, 0x1fff)]);
    assert_eq!(reserved(Some(&bytes), &VIEW, &mut out), Err(Error::Space));
    assert_eq!(reserved(None, &VIEW, &mut []), Err(Error::Space));
}
