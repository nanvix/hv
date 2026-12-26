// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::drhd::{INCLUDE_PCI_ALL, Invalid};

/// The end of an entry identity map that covers the first 4 GiB.
const IDENTITY_END: u64 = 1 << 32;

/// A DMAR whose host address width field is 38, with `structures`, and with a correct length and
/// checksum.
fn dmar(structures: &[Vec<u8>]) -> Vec<u8> {
    let mut t = [&b"DMAR"[..], &[0; 4], &[1, 0], &[0; 26], &[38, 0], &[0; 10]].concat();
    t.extend(structures.concat());
    let len = u32::try_from(t.len()).unwrap();
    t[4..8].copy_from_slice(&len.to_le_bytes());
    t[9] = t
        .iter()
        .fold(0u8, |sum, b| sum.wrapping_add(*b))
        .wrapping_neg();
    t
}

/// A DRHD on segment 0, without device scopes.
fn drhd(flags: u8, size: u8, base: u64) -> Vec<u8> {
    let header = [0, 0, 16, 0, flags, size, 0, 0];
    [&header[..], &base.to_le_bytes()].concat()
}

/// An RMRR of bytes `base..=limit` on segment 0, without device scopes.
fn rmrr(base: u64, limit: u64) -> Vec<u8> {
    let header = [1, 0, 24, 0, 0, 0, 0, 0];
    [&header[..], &base.to_le_bytes(), &limit.to_le_bytes()].concat()
}

/// `structure` with a device scope of type `kind`: from bus `bus`, the (device, function) hops of
/// `path`.
fn scoped(mut structure: Vec<u8>, kind: u8, bus: u8, path: &[(u8, u8)]) -> Vec<u8> {
    let hops = path
        .iter()
        .flat_map(|&(device, function)| [device, function]);
    structure.extend([kind, 6 + 2 * path.len() as u8, 0, 0, 0, bus]);
    structure.extend(hops);
    let len = structure.len() as u16;
    structure[2..4].copy_from_slice(&len.to_le_bytes());
    structure
}

#[test]
fn finds_the_unit_that_names_a_function() {
    // The imaging unit, 00:05.0, on a unit that names another function first.
    let unit = scoped(drhd(0, 0, 0xfed9_2000), 1, 0, &[(2, 0)]);
    let table = dmar(&[
        drhd(INCLUDE_PCI_ALL, 0, 0xfed9_1000),
        scoped(unit, 1, 0, &[(5, 0)]),
    ]);
    assert_eq!(unit_of(&table, 5 << 3), Some(0xfed9_2000));
    assert_eq!(unit_of(&table, 2 << 3), Some(0xfed9_2000));
    assert_eq!(unit_of(&table, 5 << 3 | 1), None);
    assert_eq!(unit_of(&table, 0), None);
    // An RMRR's device, a bridge with everything behind it, a device behind a bridge, and one on
    // another bus don't count, and neither does a DMAR that doesn't parse.
    let unit = |kind, bus, path: &[_]| dmar(&[scoped(drhd(0, 0, 0xfed9_2000), kind, bus, path)]);
    for table in [
        dmar(&[scoped(rmrr(0x7c00_0000, 0x7c7f_ffff), 1, 0, &[(5, 0)])]),
        unit(2, 0, &[(5, 0)]),
        unit(1, 0, &[(5, 0), (0, 0)]),
        unit(1, 1, &[(5, 0)]),
        unit(1, 0, &[(5, 0)])[..70].to_vec(),
    ] {
        assert_eq!(unit_of(&table, 5 << 3), None);
    }
}

#[test]
fn takes_the_units_their_registers_and_the_rmrrs() {
    let table = dmar(&[
        drhd(0, 0, 0xfed9_0000),
        rmrr(0x7c00_0000, 0x7c7f_ffff),
        drhd(INCLUDE_PCI_ALL, 1, IDENTITY_END - 0x2000),
    ]);
    let taken = take(Some(&table), IDENTITY_END, false).unwrap();
    assert_eq!(taken.haw, 38);
    let units: Vec<_> = taken
        .units
        .iter()
        .map(|u| (u.base, u.segment, u.flags))
        .collect();
    let windows: Vec<_> = taken.windows.iter().map(|w| (w.base, w.size)).collect();
    let rmrrs: Vec<_> = taken.rmrrs.iter().map(|r| (r.base, r.last)).collect();
    let top = IDENTITY_END - 0x2000;
    assert_eq!(units, [(0xfed9_0000, 0, 0), (top, 0, INCLUDE_PCI_ALL)]);
    assert_eq!(windows, [(0xfed9_0000, 0), (top, 1)]);
    assert_eq!(rmrrs, [(0x7c00_0000, 0x7c7f_ffff)]);
    assert_eq!(taken.identity_end, IDENTITY_END);
    // QEMU's DMAR lists every device in its one unit's scope, so hv takes it only when told to.
    let qemu = dmar(&[drhd(0, 0, 0xfed9_0000)]);
    assert!(take(Some(&qemu), IDENTITY_END, true).is_ok());
}

#[test]
fn refuses_with_hvs_lines() {
    let mut corrupt = dmar(&[drhd(INCLUDE_PCI_ALL, 0, 0xfed9_0000)]);
    corrupt[9] ^= 1;
    let units = 0..=MAX_UNITS as u64;
    let many: Vec<_> = units
        .map(|i| drhd(INCLUDE_PCI_ALL, 0, (i + 1) << 12))
        .collect();
    let cases = [
        (None, Refusal::NoDmar, "the firmware lists no DMAR"),
        (
            Some(corrupt),
            Refusal::Table(hv_acpi::Error::Checksum),
            "the DMAR: Checksum",
        ),
        (
            Some(dmar(&[drhd(0, 0, 0xfed9_0000)])),
            Refusal::Units(Invalid::NoCatchAll),
            "the DMAR's units: NoCatchAll",
        ),
        (
            Some(dmar(&many)),
            Refusal::TooManyUnits,
            "more than 1024 VT-d units",
        ),
        // Two pages of registers that cross the end of the entry identity map.
        (
            Some(dmar(&[drhd(INCLUDE_PCI_ALL, 1, IDENTITY_END - 0x1000)])),
            Refusal::UnitBeyondIdentity {
                base: IDENTITY_END - 0x1000,
            },
            "the VT-d unit at 0xfffff000 lies beyond the entry identity map",
        ),
        // Registers that run past the end of the address space.
        (
            Some(dmar(&[drhd(INCLUDE_PCI_ALL, 1, 0xffff_ffff_ffff_f000)])),
            Refusal::UnitBeyondIdentity {
                base: 0xffff_ffff_ffff_f000,
            },
            "the VT-d unit at 0xfffffffffffff000 lies beyond the entry identity map",
        ),
    ];
    for (table, refusal, line) in cases {
        assert_eq!(
            take(table.as_deref(), IDENTITY_END, false).err(),
            Some(refusal)
        );
        assert_eq!(refusal.to_string(), format!("hv refuses to start: {line}"));
    }
}
