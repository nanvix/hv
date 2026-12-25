// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use hv_acpi::ivrs::devices::{
    ACPI_HID, ALIAS_SELECT, ALIAS_START_OF_RANGE, ALL, END_OF_RANGE, EXTENDED_SELECT,
    EXTENDED_START_OF_RANGE, SELECT, SPECIAL, START_OF_RANGE,
};
use hv_acpi::ivrs::{
    IVHD_10H, IVHD_11H, IVHD_40H, IVMD_ALL, IVMD_ALL_50H, IVMD_RANGE, IVMD_SELECT, IVMD_SELECT_51H,
};

/// The end of an entry identity map that covers the first 4 GiB.
const IDENTITY_END: u64 = 1 << 32;

/// An IVRS with `blocks`, and with a correct length and checksum.
fn ivrs(blocks: &[Vec<u8>]) -> Vec<u8> {
    ivrs_info(0, blocks)
}

/// An IVRS with IVinfo `info` and `blocks`, and with a correct length and checksum.
fn ivrs_info(info: u32, blocks: &[Vec<u8>]) -> Vec<u8> {
    let mut t = [
        &b"IVRS"[..],
        &[0; 4],
        &[2, 0],
        &[0; 26],
        &info.to_le_bytes(),
        &[0; 8],
    ]
    .concat();
    t.extend(blocks.concat());
    let len = u32::try_from(t.len()).unwrap();
    t[4..8].copy_from_slice(&len.to_le_bytes());
    t[9] = t
        .iter()
        .fold(0u8, |sum, b| sum.wrapping_add(*b))
        .wrapping_neg();
    t
}

/// An IVHD of type `kind` for the IOMMU at `device_id` of `segment`, with registers at `base`,
/// without device entries.
fn ivhd(kind: u8, device_id: u16, segment: u16, base: u64) -> Vec<u8> {
    let len: u16 = if kind == IVHD_10H { 24 } else { 40 };
    let fields = [
        &[kind, 0][..],
        &len.to_le_bytes(),
        &device_id.to_le_bytes(),
        &0x40u16.to_le_bytes(),
        &base.to_le_bytes(),
        &segment.to_le_bytes(),
    ]
    .concat();
    let mut block = fields;
    block.resize(usize::from(len), 0);
    block
}

/// An IVMD for DeviceIDs 0 to 0xff of `length` bytes from `start`.
fn ivmd(start: u64, length: u64) -> Vec<u8> {
    ivmd_of(IVMD_RANGE, start, length)
}

/// `ivmd`'s block, as type `kind`.
fn ivmd_of(kind: u8, start: u64, length: u64) -> Vec<u8> {
    [
        &[kind, 1, 32, 0, 0, 0, 0xff, 0][..],
        &[0; 8],
        &start.to_le_bytes(),
        &length.to_le_bytes(),
    ]
    .concat()
}

#[test]
fn takes_the_iommus_of_the_highest_type_and_the_ivmds() {
    let table = ivrs(&[
        ivhd(IVHD_10H, 2, 0, 0xfeb8_0000),
        ivhd(IVHD_11H, 2, 0, 0xfeb8_0000),
        ivmd(0x7c00_0000, 0x10_0000),
        ivhd(IVHD_11H, 0x40, 0, 0xfd00_0000),
        ivmd(0x7d00_0000, 0),
    ]);
    let taken = take(Some(&table), IDENTITY_END).unwrap();
    assert_eq!(taken.kind, IVHD_11H);
    let iommus: Vec<_> = taken.iommus.iter().map(|i| (i.device_id, i.base)).collect();
    assert_eq!(iommus, [(2, 0xfeb8_0000), (0x40, 0xfd00_0000)]);
    let windows: Vec<_> = taken.windows.iter().map(|w| (w.base, w.size)).collect();
    assert_eq!(windows, [(0xfeb8_0000, 2), (0xfd00_0000, 2)]);
    // The empty IVMD reserves nothing.
    assert_eq!(
        taken.ivmds,
        [Reserved {
            base: 0x7c00_0000,
            last: 0x7c0f_ffff
        }]
    );
}

/// Tables whose type 40h IVHD has an IVMD of its own after it, which repeats the one after the type
/// 11h IVHD: as type 51h, like six known notebooks', or as type 50h, for every device.
#[test]
fn takes_the_ivmds_that_follow_a_type_40h_ivhd() {
    let (base, start, length) = (0xfe00_0000, 0x7132_f000, 0x26_0000);
    for (kind, again) in [(IVMD_SELECT, IVMD_SELECT_51H), (IVMD_ALL, IVMD_ALL_50H)] {
        let table = ivrs(&[
            ivhd(IVHD_10H, 2, 0, base),
            ivhd(IVHD_11H, 2, 0, base),
            ivmd_of(kind, start, length),
            ivhd(IVHD_40H, 2, 0, base),
            ivmd_of(again, start, length),
        ]);
        let taken = take(Some(&table), IDENTITY_END).unwrap();
        assert_eq!((taken.kind, taken.iommus.len()), (IVHD_40H, 1));
        let memory = Reserved {
            base: start,
            last: start + length - 1,
        };
        assert_eq!(taken.ivmds, [memory; 2]);
    }
}

/// `ivhd`'s block with IOMMU Feature Reporting `features` and, in types 11h and 40h, EFR image
/// `efr`.
fn ivhd_with(kind: u8, device_id: u16, base: u64, features: u32, efr: u64) -> Vec<u8> {
    let mut block = ivhd(kind, device_id, 0, base);
    block[20..24].copy_from_slice(&features.to_le_bytes());
    if kind != IVHD_10H {
        block[24..32].copy_from_slice(&efr.to_le_bytes());
    }
    block
}

#[test]
fn sizes_each_window_by_its_performance_counters() {
    let windows_with = |info: u32, blocks: &[Vec<u8>]| -> Vec<(u64, u8)> {
        let taken = take(Some(&ivrs_info(info, blocks)), IDENTITY_END).unwrap();
        taken.windows.iter().map(|w| (w.base, w.size)).collect()
    };
    let windows = |blocks: &[Vec<u8>]| windows_with(EFR_SUP, blocks);
    // Types 11h and 40h: the EFR image's PCSup (bit 9).
    assert_eq!(
        windows(&[
            ivhd_with(IVHD_11H, 2, 0xfe80_0000, 0, 1 << 9),
            ivhd_with(IVHD_11H, 0x40, 0xfd00_0000, 0, 0),
        ]),
        [(0xfe80_0000, WINDOW_512K), (0xfd00_0000, WINDOW_16K)]
    );
    // Type 10h: PNCounters or PNBanks nonzero.
    assert_eq!(
        windows(&[
            ivhd_with(IVHD_10H, 2, 0xfe80_0000, PN_BANKS, 0),
            ivhd_with(IVHD_10H, 0x40, 0xfd00_0000, 0, 0),
        ]),
        [(0xfe80_0000, WINDOW_512K), (0xfd00_0000, WINDOW_16K)]
    );
    // Without EFRSup, the fields are reserved, and hv reads no counters.
    assert_eq!(
        windows_with(0, &[ivhd_with(IVHD_10H, 2, 0xfe80_0000, PN_BANKS, 0)]),
        [(0xfe80_0000, WINDOW_16K)]
    );
}

#[test]
fn refuses_what_hv_cant_drive_with_its_line() {
    let iommu = ivhd(IVHD_11H, 2, 0, 0xfeb8_0000);
    let mut bad_checksum = ivrs(core::slice::from_ref(&iommu));
    bad_checksum[9] = bad_checksum[9].wrapping_add(1);
    let many: Vec<Vec<u8>> = (0..=512)
        .map(|id| ivhd(IVHD_11H, id, 0, 0xfeb8_0000))
        .collect();
    let cases = [
        (None, Refusal::NoIvrs, "the firmware lists no IVRS"),
        (
            Some(bad_checksum),
            Refusal::Table(hv_acpi::Error::Checksum),
            "the IVRS: Checksum",
        ),
        (
            Some(ivrs(&[ivmd(0x1000, 0x1000)])),
            Refusal::NoIommu,
            "the IVRS describes no IOMMU",
        ),
        (
            Some(ivrs(&[ivhd(IVHD_11H, 2, 1, 0xfeb8_0000)])),
            Refusal::Segment {
                device_id: 2,
                segment: 1,
            },
            "the IOMMU at DeviceID 0x0002 lies on PCI segment 0x0001, not 0",
        ),
        // A second IOMMU that only a type-10h block describes, where hv reads type 11h, and that
        // only its DeviceID tells from the first.
        (
            Some(ivrs(&[
                ivhd(IVHD_10H, 2, 0, 0xfeb8_0000),
                iommu.clone(),
                ivhd(IVHD_10H, 0x40, 0, 0xfeb8_0000),
            ])),
            Refusal::Unread {
                device_id: 0x40,
                offset: 0x40,
                base: 0xfeb8_0000,
            },
            "the IVRS describes the IOMMU at DeviceID 0x0040, with its capability block at 0x40 \
             and its registers at 0xfeb80000, only in IVHD types that hv doesn't read",
        ),
        (
            Some(ivrs(&[iommu.clone(), ivhd(IVHD_11H, 2, 0, 0xfd00_0000)])),
            Refusal::Duplicate { device_id: 2 },
            "the IVRS describes one IOMMU at DeviceID 0x0002 twice, or two there",
        ),
        // A 16-KByte-aligned base, which hv's stricter reading refuses even without counters.
        (
            Some(ivrs(&[ivhd(IVHD_11H, 2, 0, 0xfeb8_4000)])),
            Refusal::Base {
                device_id: 2,
                base: 0xfeb8_4000,
            },
            "the IOMMU at DeviceID 0x0002 has its registers at 0xfeb84000, which isn't a nonzero, \
             512-KByte-aligned base",
        ),
        (
            Some(ivrs(&[iommu.clone(), ivhd(IVHD_11H, 0x40, 0, 0xfeb8_0000)])),
            Refusal::SharedBase { base: 0xfeb8_0000 },
            "two IOMMUs share the register base 0xfeb80000",
        ),
        (
            Some(ivrs(&many)),
            Refusal::TooManyIommus,
            "more than 512 IOMMUs",
        ),
        (
            Some(ivrs(&[ivhd(IVHD_11H, 2, 0, IDENTITY_END)])),
            Refusal::BeyondIdentity { base: IDENTITY_END },
            "the IOMMU at 0x100000000 lies beyond the entry identity map",
        ),
        (
            Some(ivrs(&[iommu.clone(), ivmd(u64::MAX, 2)])),
            Refusal::Ivmd { start: u64::MAX },
            "the IVMD range at 0xffffffffffffffff runs past the end of the address space",
        ),
        // A type that would be the twin of 22h, which AMD's firmware code doesn't have either.
        (
            Some(ivrs(&[iommu.clone(), ivmd_of(0x52, 0x1000, 0x1000)])),
            Refusal::Unknown { kind: 0x52 },
            "the IVRS has a block of type 0x52, which hv doesn't know",
        ),
        (
            Some(ivrs(&[ivhd_entries(
                IVHD_11H,
                &[entry(END_OF_RANGE, 0x10, 0)],
            )])),
            Refusal::RangeUnopened { last: 0x10 },
            "the IVRS's device entries end a range at DeviceID 0x0010 that none started",
        ),
        (
            Some(ivrs(&[ivhd_entries(
                IVHD_11H,
                &[entry(START_OF_RANGE, 0x10, 0), entry(END_OF_RANGE, 0xf, 0)],
            )])),
            Refusal::RangeBackwards {
                first: 0x10,
                last: 0xf,
            },
            "the IVRS's device entries end the range from DeviceID 0x0010 below it, at 0x000f",
        ),
        (
            Some(ivrs(&[ivhd_entries(
                IVHD_11H,
                &[
                    entry(START_OF_RANGE, 0x10, 0),
                    entry8(ALIAS_START_OF_RANGE, 0x20, 0, 0x30 << 8),
                ],
            )])),
            Refusal::RangeNested {
                first: 0x10,
                next: 0x20,
            },
            "the IVRS's device entries start a range at DeviceID 0x0020 inside the one from 0x0010",
        ),
        (
            Some(ivrs(&[ivhd_entries(
                IVHD_11H,
                &[entry8(EXTENDED_START_OF_RANGE, 0x10, 0, 0)],
            )])),
            Refusal::RangeUnclosed { first: 0x10 },
            "the IVRS's device entries leave the range from DeviceID 0x0010 open",
        ),
    ];
    for (table, refusal, line) in cases {
        assert_eq!(take(table.as_deref(), IDENTITY_END).err(), Some(refusal));
        assert_eq!(refusal.to_string(), format!("hv refuses to start: {line}"));
    }
}

/// One PCI function may hold several IOMMUs, each with a capability block of its own (§3.1). An
/// IVHD of a type that hv doesn't read describes the IOMMU that hv takes only where it gives the
/// same capability offset and register base, not just the same function.
#[test]
fn refuses_another_iommu_of_the_function_that_hv_doesnt_read() {
    let at = |kind: u8, offset: u16, base: u64| {
        let mut block = ivhd(kind, 2, 0, base);
        block[6..8].copy_from_slice(&offset.to_le_bytes());
        block
    };
    let take_beside = |offset: u16, base: u64| {
        let blocks = [at(IVHD_10H, offset, base), at(IVHD_11H, 0x40, 0xfeb8_0000)];
        take(Some(&ivrs(&blocks)), IDENTITY_END).map(|taken| taken.iommus.len())
    };
    assert_eq!(take_beside(0x40, 0xfeb8_0000), Ok(1));
    for (offset, base) in [
        (0x60, 0xfd00_0000),
        (0x60, 0xfeb8_0000),
        (0x40, 0xfd00_0000),
    ] {
        let refusal = Refusal::Unread {
            device_id: 2,
            offset,
            base,
        };
        assert_eq!(take_beside(offset, base), Err(refusal));
    }
}

/// The IVHD of type `kind` for the IOMMU at DeviceID 2, with the device entries `entries`.
fn ivhd_entries(kind: u8, entries: &[Vec<u8>]) -> Vec<u8> {
    let mut block = ivhd(kind, 2, 0, 0xfeb8_0000);
    block.extend(entries.concat());
    let len = u16::try_from(block.len()).unwrap();
    block[2..4].copy_from_slice(&len.to_le_bytes());
    block
}

/// A 4-byte device entry of type `kind` for `device_id`, whose DTE setting has SysMgt `sysmgt`.
fn entry(kind: u8, device_id: u16, sysmgt: u8) -> Vec<u8> {
    [&[kind][..], &device_id.to_le_bytes(), &[sysmgt << 4]].concat()
}

/// An 8-byte device entry, with `extra` in its bytes 4 to 7.
fn entry8(kind: u8, device_id: u16, sysmgt: u8, extra: u32) -> Vec<u8> {
    [entry(kind, device_id, sysmgt), extra.to_le_bytes().to_vec()].concat()
}

/// The DeviceIDs whose SysMgt isn't 0, with it.
fn covered(sysmgt: &[u8]) -> Vec<(u16, u8)> {
    (0..=u16::MAX)
        .filter(|&d| sysmgt[usize::from(d)] != 0)
        .map(|d| (d, sysmgt[usize::from(d)]))
        .collect()
}

#[test]
fn takes_each_devices_sysmgt_as_linux_reads_the_entries() {
    let acpi_hid = [entry(ACPI_HID, 0x700, 2), vec![0; 18]].concat();
    let table = ivrs(&[
        // A type-10h block that hv doesn't read, since a type-11h one describes the same IOMMU.
        ivhd_entries(IVHD_10H, &[entry(ALL, 0, 3)]),
        ivhd_entries(
            IVHD_11H,
            &[
                entry(SELECT, 0x10, 1),
                // A range, with an entry before its end, which applies as usual.
                entry(START_OF_RANGE, 0x100, 2),
                entry(SELECT, 0x300, 1),
                entry(END_OF_RANGE, 0x103, 0),
                entry8(ALIAS_SELECT, 0x200, 3, 0x210 << 8),
                entry8(ALIAS_START_OF_RANGE, 0x400, 1, 0x500 << 8),
                entry(END_OF_RANGE, 0x401, 0),
                entry8(EXTENDED_SELECT, 0x600, 2, 0),
                // An I/O APIC (variety 1) with handle 5 at DeviceID 0xa0.
                entry8(SPECIAL, 0, 1, (1 << 24) | (0xa0 << 8) | 5),
                // ACPI_HID outside a type-40h block, which Linux skips.
                acpi_hid.clone(),
                // The same DeviceID again: the values combine.
                entry(SELECT, 0x10, 2),
            ],
        ),
    ]);
    let taken = take(Some(&table), IDENTITY_END).unwrap();
    assert_eq!(taken.sysmgt.len(), 0x1_0000);
    assert_eq!(
        covered(&taken.sysmgt),
        [
            (0x10, 3),
            (0xa0, 1),
            (0x100, 2),
            (0x101, 2),
            (0x102, 2),
            (0x103, 2),
            (0x200, 3),
            (0x210, 3),
            (0x300, 1),
            (0x400, 1),
            (0x401, 1),
            (0x500, 1),
            (0x600, 2),
        ]
    );
    let type_40h = ivrs(&[ivhd_entries(IVHD_40H, &[acpi_hid])]);
    let taken = take(Some(&type_40h), IDENTITY_END).unwrap();
    assert_eq!(covered(&taken.sysmgt), [(0x700, 2)]);
    let all = ivrs(&[ivhd_entries(IVHD_11H, &[entry(ALL, 0, 1)])]);
    let taken = take(Some(&all), IDENTITY_END).unwrap();
    assert!(taken.sysmgt.iter().all(|&s| s == 1));
}

#[test]
fn reads_hatdis_only_in_types_11h_and_40h_with_efrsup() {
    let hat_dis = |info, kind| {
        let table = ivrs_info(info, &[ivhd_with(kind, 2, 0xfeb8_0000, HAT_DIS, 0)]);
        take(Some(&table), IDENTITY_END).unwrap().iommus[0].hat_dis
    };
    assert!(hat_dis(EFR_SUP, IVHD_11H));
    assert!(hat_dis(EFR_SUP, IVHD_40H));
    // Bit 0 of type 10h's IOMMU Feature Reporting is XTSup.
    assert!(!hat_dis(EFR_SUP, IVHD_10H));
    // Without EFRSup, the attributes are reserved.
    assert!(!hat_dis(0, IVHD_11H));
    assert!(!hat_dis(0, IVHD_40H));
}
