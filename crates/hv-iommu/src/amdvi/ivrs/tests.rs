// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use hv_acpi::ivrs::{IVHD_10H, IVHD_11H, IVMD_RANGE};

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
    [
        &[IVMD_RANGE, 1, 32, 0, 0, 0, 0xff, 0][..],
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
        // A second IOMMU that only a type-10h block describes, where hv reads type 11h.
        (
            Some(ivrs(&[
                ivhd(IVHD_10H, 2, 0, 0xfeb8_0000),
                iommu.clone(),
                ivhd(IVHD_10H, 0x40, 0, 0xfd00_0000),
            ])),
            Refusal::Unread { device_id: 0x40 },
            "the IVRS describes the IOMMU at DeviceID 0x0040 only in IVHD types that hv doesn't \
             read",
        ),
        (
            Some(ivrs(&[iommu.clone(), ivhd(IVHD_11H, 2, 0, 0xfd00_0000)])),
            Refusal::Duplicate { device_id: 2 },
            "the IVRS describes the IOMMU at DeviceID 0x0002 twice",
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
    ];
    for (table, refusal, line) in cases {
        assert_eq!(take(table.as_deref(), IDENTITY_END).err(), Some(refusal));
        assert_eq!(refusal.to_string(), format!("hv refuses to start: {line}"));
    }
}
