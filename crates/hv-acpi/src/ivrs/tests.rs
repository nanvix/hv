// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::table;

fn ivrs(info: u32, blocks: &[Vec<u8>]) -> Vec<u8> {
    let body = [&info.to_le_bytes()[..], &[0; 8], &blocks.concat()].concat();
    table(b"IVRS", 2, &body)
}

fn block(kind: u8, flags: u8, fields: &[&[u8]]) -> Vec<u8> {
    let fields = fields.concat();
    let len = u16::try_from(4 + fields.len()).unwrap();
    [&[kind, flags][..], &len.to_le_bytes(), &fields].concat()
}

/// An IVHD for the IOMMU at DeviceID 2 of segment 0, with registers at 0xfeb8_0000, and `rest`
/// after the fields that every type has.
fn ivhd(kind: u8, flags: u8, rest: &[&[u8]]) -> Vec<u8> {
    let common: &[u8] = &[
        2, 0, 0x40, 0, 0, 0, 0xb8, 0xfe, 0, 0, 0, 0, 0, 0, 0x05, 0x13,
    ];
    block(kind, flags, &[&[common], rest].concat())
}

#[test]
fn ivhds_of_each_format() {
    let select: &[u8] = &[2, 0x10, 0, 0];
    let (efr, efr2) = (0x29d3u64.to_le_bytes(), (1u64 << 11).to_le_bytes());
    let images: &[&[u8]] = &[&[0; 4], &efr, &efr2];
    let blocks = [
        ivhd(IVHD_10H, 0xd1, &[&0x8000_0044u32.to_le_bytes(), select]),
        ivhd(IVHD_11H, 0x11, images),
        ivhd(IVHD_40H, 0x11, &[images, &[select]].concat()),
    ];
    let bytes = ivrs(EFR_SUP | 40 << 8, &blocks);
    let ivrs = Ivrs::parse(&bytes).unwrap();
    assert_eq!(ivrs.info(), EFR_SUP | 40 << 8);
    let mut ivhds = Vec::new();
    for block in ivrs.blocks() {
        let Block::Ivhd(h) = block else {
            panic!("expected an IVHD, got {block:?}");
        };
        let iommu = (h.device_id, h.capability_offset, h.base_address);
        assert_eq!(
            (iommu, h.segment, h.info),
            ((2, 0x40, 0xfeb8_0000), 0, 0x1305)
        );
        let entries: Vec<_> = h.entries.map(|e| (e.kind, e.device_id)).collect();
        ivhds.push((h.kind, h.flags, h.features, h.efr, h.efr2, entries));
    }
    let (efr, efr2, select) = (Some(0x29d3), Some(1 << 11), (devices::SELECT, 0x10));
    assert_eq!(
        ivhds,
        [
            (IVHD_10H, 0xd1, 0x8000_0044, None, None, vec![select]),
            (IVHD_11H, 0x11, 0, efr, efr2, vec![]),
            (IVHD_40H, 0x11, 0, efr, efr2, vec![select]),
        ]
    );
}

#[test]
fn ivmds_and_other_blocks() {
    // An exclusion range for every device, then IR, IW, and Unity for one device, IR for a range of
    // DeviceIDs in segment 1, and the first two again as types 50h and 51h.
    let all = Ivmd {
        kind: IVMD_ALL,
        flags: 1 << 3,
        device_id: 0,
        last_device_id: 0,
        segment: 0,
        start_address: 0x7f00_0000,
        length: 0x10_0000,
    };
    let select = Ivmd {
        kind: IVMD_SELECT,
        flags: 0b111,
        device_id: 0xa0,
        ..all
    };
    let range = Ivmd {
        kind: IVMD_RANGE,
        flags: 0b10,
        last_device_id: 0x1ff,
        segment: 1,
        ..select
    };
    let all_50h = Ivmd {
        kind: IVMD_ALL_50H,
        ..all
    };
    let select_51h = Ivmd {
        kind: IVMD_SELECT_51H,
        ..select
    };
    let ivmds = [all, select, range, all_50h, select_51h];
    let ivmd = |m: &Ivmd| {
        let ids = [m.device_id, m.last_device_id, m.segment].map(u16::to_le_bytes);
        let (start, length) = (m.start_address.to_le_bytes(), m.length.to_le_bytes());
        block(m.kind, m.flags, &[&ids.concat(), &[0; 6], &start, &length])
    };
    let mut blocks: Vec<_> = ivmds.iter().map(ivmd).collect();
    blocks.push(block(0x52, 0, &[&[0; 4]]));
    let parsed: Vec<_> = Ivrs::parse(&ivrs(0, &blocks))
        .unwrap()
        .blocks()
        .map(|block| match block {
            Block::Ivmd(m) => Ok(m),
            Block::Other { kind } => Err(kind),
            _ => panic!("expected an IVMD, got {block:?}"),
        })
        .collect();
    let expected: Vec<_> = ivmds.map(Ok).into_iter().chain([Err(0x52)]).collect();
    assert_eq!(parsed, expected);
}

#[test]
fn rejects_malformed_blocks() {
    let mut past_end = block(0x52, 0, &[&[0; 4]]);
    past_end[2] += 1;
    let mut zero_length = past_end.clone();
    zero_length[2] = 0;
    // Type 11h and 40h IVHDs with only type 10h's fields, a type 10h IVHD and an IVMD a byte short
    // each, half a block header, and IVHDs with half a device entry, or one whose length hv doesn't
    // know.
    let short = [
        ivhd(IVHD_11H, 0, &[&[0; 4]]),
        ivhd(IVHD_40H, 0, &[&[0; 4]]),
        block(IVHD_10H, 0, &[&[0; 19]]),
        block(IVMD_RANGE, 0, &[&[0; 27]]),
        vec![IVHD_10H, 0],
        ivhd(IVHD_10H, 0, &[&[0; 4], &[devices::SELECT, 0]]),
        ivhd(IVHD_10H, 0, &[&[0; 4], &[0x80, 0, 0, 0]]),
    ];
    for blocks in [past_end, zero_length].into_iter().chain(short) {
        assert_eq!(Ivrs::parse(&ivrs(0, &[blocks])).err(), Some(Error::Entry));
    }
    let no_info = table(b"IVRS", 2, &[0; 8]);
    assert_eq!(Ivrs::parse(&no_info).err(), Some(Error::Length));
}
