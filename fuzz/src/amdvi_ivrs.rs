// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `amdvi-ivrs` target: hv-iommu's `ivrs::take` on the IVRS that the firmware hands hv, and
//! each DeviceID's SysMgt that it reads from the IVHDs' device entries (`sysmgt::of`). It takes
//! libFuzzer's bytes as they are, and fixed up into a table (`acpi::table`). It also takes their
//! longest prefix of whole device entries as the entries of a type-11h IVHD and of a type-40h one,
//! so that every input reaches the entries. Only the
//! SysMgt's bound is verified, each value 0 to 3, so the target checks which DeviceIDs the entries
//! cover against a model of Linux's `init_iommu_from_acpi` (docs/architecture/boot.md, "AMD-Vi
//! first"), which reads the table's bytes itself:
//! - it reads the IVHD blocks of the type that hv reads: the highest type of the blocks that
//!   describe the first block's IOMMU;
//! - ALL covers every DeviceID; SELECT and EXTENDED_SELECT cover their own, and so does ACPI_HID,
//!   in a type-40h block alone; ALIAS_SELECT covers its own and its alias; SPECIAL covers the
//!   DeviceID that it names;
//! - a range's start covers every DeviceID up to the END_OF_RANGE after it, and an alias's range
//!   covers its alias too, while the entries between them apply as usual;
//! - where entries cover a DeviceID more than once, their values combine bit by bit;
//! - hv refuses an END_OF_RANGE with no start before it, an end below its start, a start while
//!   another is open, and a start still open at the end of its block.
//!
//! Where hv takes the table, every DeviceID's SysMgt must be the model's. Where hv refuses a range,
//! the model must refuse the same one, the first in the table; hv's other refusals come before it
//! reads the entries.

use std::slice;

use hv_iommu::amdvi::ivrs::{self, Refusal};

use crate::acpi;

#[cfg(test)]
mod tests;

/// The end of the entry identity map that the target gives `take`: the first 4 GiB.
const IDENTITY_END: u64 = 1 << 32;

/// The DeviceIDs of segment 0.
const DEVICE_IDS: usize = 0x1_0000;

/// The IVRS's header: ACPI's 36 bytes, IVinfo, and 8 reserved bytes (Table 88).
const HEADER: usize = 48;

/// IVHD block types (Table 89), and their headers' lengths.
const IVHD_10H: u8 = 0x10;
const IVHD_11H: u8 = 0x11;
const IVHD_40H: u8 = 0x40;

/// Device entry types (Tables 103 to 110).
const ALL: u8 = 0x01;
const SELECT: u8 = 0x02;
const START_OF_RANGE: u8 = 0x03;
const END_OF_RANGE: u8 = 0x04;
const ALIAS_SELECT: u8 = 0x42;
const ALIAS_START_OF_RANGE: u8 = 0x43;
const EXTENDED_SELECT: u8 = 0x46;
const EXTENDED_START_OF_RANGE: u8 = 0x47;
const SPECIAL: u8 = 0x48;
const ACPI_HID: u8 = 0xf0;

/// The most bytes of entries that an IVHD of type 11h or 40h holds: its length is 16 bits.
const ENTRIES_MAX: usize = u16::MAX as usize - 40;

/// Runs `take` on `data` as it is, and fixed up into an IVRS. Then it runs it on the longest prefix
/// of `data` that holds whole device entries, as the entries of a type-11h IVHD and of a type-40h
/// one, the only type whose ACPI_HID entries count, in a valid IVRS. It checks each against the
/// model.
pub fn run(data: &[u8]) {
    check(data);
    check(&acpi::table(b"IVRS", data));
    let entries = whole_entries(data).to_vec();
    for kind in [IVHD_11H, IVHD_40H] {
        check(&ivrs(&[ivhd(kind, 2, slice::from_ref(&entries))]));
    }
}

/// The longest prefix of `data`, of at most `ENTRIES_MAX` bytes, that holds whole device entries of
/// types whose lengths are known: entries that hv-acpi takes in an IVHD, so that `take` reaches
/// `sysmgt::of` on every input.
fn whole_entries(data: &[u8]) -> &[u8] {
    let data = &data[..data.len().min(ENTRIES_MAX)];
    let mut at = 0;
    while let Some(len) = entry_len(data, at) {
        at += len;
    }
    &data[..at]
}

/// Checks what `take` makes of `table` against the model.
fn check(table: &[u8]) {
    match ivrs::take(Some(table), IDENTITY_END) {
        Ok(taken) => match model(table) {
            Some(Ok(sysmgt)) => {
                assert_eq!(taken.sysmgt.len(), DEVICE_IDS);
                if let Some(d) = (0..DEVICE_IDS).find(|&d| taken.sysmgt[d] != sysmgt[d]) {
                    let (hv, model) = (taken.sysmgt[d], sysmgt[d]);
                    panic!("DeviceID {d:#06x}'s SysMgt is {hv}, and the model's {model}");
                }
            }
            other => panic!("hv took an IVRS that the model makes {other:?} of"),
        },
        Err(refusal) if is_range(&refusal) => {
            assert_eq!(model(table).map(Result::err), Some(Some(refusal)));
        }
        Err(_) => {}
    }
}

/// Whether hv refuses a range of device entries with `refusal`.
fn is_range(refusal: &Refusal) -> bool {
    matches!(
        refusal,
        Refusal::RangeUnopened { .. }
            | Refusal::RangeBackwards { .. }
            | Refusal::RangeNested { .. }
            | Refusal::RangeUnclosed { .. }
    )
}

/// An IVHD block: its type, its IOMMU's DeviceID, and its device entries' bytes.
struct Ivhd<'a> {
    kind: u8,
    device_id: u16,
    entries: &'a [u8],
}

/// A device entry: its type, DeviceID, DTE setting, and bytes 4 to 7 of an 8-byte entry.
struct Entry {
    kind: u8,
    device_id: u16,
    setting: u8,
    extra: u32,
}

fn u16_at(t: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([t[at], t[at + 1]])
}

/// The model of hv's SysMgt for `t`: each DeviceID's, or the range that hv refuses first. `None`
/// for a table whose blocks or entries it can't read one way, which hv-acpi's parser refuses too.
fn model(t: &[u8]) -> Option<Result<Vec<u8>, Refusal>> {
    let ivhds = ivhds(t)?;
    let first = ivhds.first()?.device_id;
    let kind = ivhds
        .iter()
        .filter(|b| b.device_id == first)
        .map(|b| b.kind)
        .max()?;
    let mut s = vec![0u8; DEVICE_IDS];
    for block in ivhds.iter().filter(|b| b.kind == kind) {
        if let Err(refusal) = cover(&mut s, &entries(block.entries)?, kind == IVHD_40H) {
            return Some(Err(refusal));
        }
    }
    Some(Ok(s))
}

/// The IVHD blocks of the IVRS `t`, in order, over the length that its header gives.
fn ivhds(t: &[u8]) -> Option<Vec<Ivhd<'_>>> {
    let len = usize::try_from(u32::from_le_bytes(t.get(4..8)?.try_into().ok()?)).ok()?;
    let t = t.get(..len)?;
    let mut ivhds = Vec::new();
    let mut at = HEADER;
    while at < t.len() {
        let block = t.get(at..at + 4)?;
        let len = usize::from(u16_at(block, 2));
        let block = t.get(at..at + len)?;
        let header = match block[0] {
            IVHD_10H => 24,
            IVHD_11H | IVHD_40H => 40,
            _ => 4,
        };
        if len < header {
            return None;
        }
        if header > 4 {
            ivhds.push(Ivhd {
                kind: block[0],
                device_id: u16_at(block, 4),
                entries: &block[header..],
            });
        }
        at += len;
    }
    Some(ivhds)
}

/// The length of the device entry at `e[at]`, if `at` is inside `e`, the entry's type has a length
/// that hv knows, and the entry ends inside `e`.
fn entry_len(e: &[u8], at: usize) -> Option<usize> {
    let len = match *e.get(at)? {
        0x00..=0x3f => 4,
        0x40..=0x7f => 8,
        ACPI_HID => 22 + usize::from(*e.get(at + 21)?),
        _ => return None,
    };
    (len <= e.len() - at).then_some(len)
}

/// The device entries of `e`, which must hold whole entries of types whose lengths are known.
fn entries(e: &[u8]) -> Option<Vec<Entry>> {
    let mut entries = Vec::new();
    let mut at = 0;
    while at < e.len() {
        let len = entry_len(e, at)?;
        let entry = &e[at..at + len];
        let extra = if len == 8 {
            u32::from_le_bytes(entry[4..8].try_into().ok()?)
        } else {
            0
        };
        entries.push(Entry {
            kind: entry[0],
            device_id: u16_at(entry, 1),
            setting: entry[3],
            extra,
        });
        at += len;
    }
    Some(entries)
}

/// Combines into `s` the SysMgt that `entries` give each DeviceID, as Linux reads them, taking
/// ACPI_HID only if `acpi_hid`. Fails on a range that hv refuses.
fn cover(s: &mut [u8], entries: &[Entry], acpi_hid: bool) -> Result<(), Refusal> {
    // The open range's first DeviceID, its SysMgt, and its alias.
    let mut open: Option<(u16, u8, Option<u16>)> = None;
    let mut set = |first: u16, last: u16, value: u8| {
        for d in first..=last {
            s[usize::from(d)] |= value;
        }
    };
    for e in entries {
        let value = (e.setting >> 4) & 3;
        let source = (e.extra >> 8) as u16;
        match e.kind {
            END_OF_RANGE => {
                let Some((first, value, alias)) = open.take() else {
                    return Err(Refusal::RangeUnopened { last: e.device_id });
                };
                if e.device_id < first {
                    return Err(Refusal::RangeBackwards {
                        first,
                        last: e.device_id,
                    });
                }
                set(first, e.device_id, value);
                if let Some(alias) = alias {
                    set(alias, alias, value);
                }
            }
            START_OF_RANGE | ALIAS_START_OF_RANGE | EXTENDED_START_OF_RANGE => {
                if let Some((first, ..)) = open {
                    return Err(Refusal::RangeNested {
                        first,
                        next: e.device_id,
                    });
                }
                let alias = (e.kind == ALIAS_START_OF_RANGE).then_some(source);
                open = Some((e.device_id, value, alias));
            }
            ALL => set(0, u16::MAX, value),
            SELECT | EXTENDED_SELECT => set(e.device_id, e.device_id, value),
            ACPI_HID if acpi_hid => set(e.device_id, e.device_id, value),
            ALIAS_SELECT => {
                set(e.device_id, e.device_id, value);
                set(source, source, value);
            }
            SPECIAL => set(source, source, value),
            _ => {}
        }
    }
    match open {
        Some((first, ..)) => Err(Refusal::RangeUnclosed { first }),
        None => Ok(()),
    }
}

/// The seed corpus, fuzz/corpus/amdvi-ivrs/: hv-iommu's tables of device entries, as IVRSs.
pub fn seeds() -> Vec<(&'static str, Vec<u8>)> {
    let acpi_hid = [entry(ACPI_HID, 0x700, 2), vec![0; 18]].concat();
    vec![
        (
            "linux-coverage",
            ivrs(&[
                ivhd(IVHD_10H, 2, &[entry(ALL, 0, 3)]),
                ivhd(
                    IVHD_11H,
                    2,
                    &[
                        entry(SELECT, 0x10, 1),
                        entry(START_OF_RANGE, 0x100, 2),
                        entry(SELECT, 0x300, 1),
                        entry(END_OF_RANGE, 0x103, 0),
                        entry8(ALIAS_SELECT, 0x200, 3, 0x210 << 8),
                        entry8(ALIAS_START_OF_RANGE, 0x400, 1, 0x500 << 8),
                        entry(END_OF_RANGE, 0x401, 0),
                        entry8(EXTENDED_SELECT, 0x600, 2, 0),
                        entry8(EXTENDED_START_OF_RANGE, 0x800, 1, 0),
                        entry(END_OF_RANGE, 0x8ff, 0),
                        entry8(SPECIAL, 0, 1, (1 << 24) | (0xa0 << 8) | 5),
                        acpi_hid.clone(),
                        entry(SELECT, 0x10, 2),
                    ],
                ),
            ]),
        ),
        ("acpi-hid", ivrs(&[ivhd(IVHD_40H, 2, &[acpi_hid])])),
        ("all", ivrs(&[ivhd(IVHD_11H, 2, &[entry(ALL, 0, 1)])])),
        (
            "two-iommus",
            ivrs(&[
                ivhd(IVHD_11H, 2, &[entry(SELECT, 0x20, 1)]),
                ivhd(
                    IVHD_11H,
                    0x40,
                    &[
                        entry(START_OF_RANGE, 0x4000, 3),
                        entry(END_OF_RANGE, 0x40ff, 0),
                    ],
                ),
            ]),
        ),
        (
            "range-unopened",
            ivrs(&[ivhd(IVHD_11H, 2, &[entry(END_OF_RANGE, 0x10, 0)])]),
        ),
        (
            "range-backwards",
            ivrs(&[ivhd(
                IVHD_11H,
                2,
                &[entry(START_OF_RANGE, 0x10, 1), entry(END_OF_RANGE, 0xf, 0)],
            )]),
        ),
        (
            "range-nested",
            ivrs(&[ivhd(
                IVHD_11H,
                2,
                &[
                    entry(START_OF_RANGE, 0x10, 1),
                    entry(START_OF_RANGE, 0x20, 1),
                ],
            )]),
        ),
        (
            "range-unclosed",
            ivrs(&[ivhd(IVHD_11H, 2, &[entry(START_OF_RANGE, 0x10, 1)])]),
        ),
    ]
}

/// An IVRS with `blocks`, with its length and checksum right.
fn ivrs(blocks: &[Vec<u8>]) -> Vec<u8> {
    let mut t = [&b"IVRS"[..], &[0; 4], &[2, 0], &[0; HEADER - 10]].concat();
    t.extend(blocks.concat());
    acpi::table(b"IVRS", &t)
}

/// An IVHD of type `kind` for the IOMMU at `device_id` on segment 0, with registers at a
/// 512-KByte-aligned base that its DeviceID gives, below 4 GiB for DeviceIDs below 60h, and
/// `entries`.
fn ivhd(kind: u8, device_id: u16, entries: &[Vec<u8>]) -> Vec<u8> {
    let header = if kind == IVHD_10H { 24 } else { 40 };
    let base = 0xfd00_0000 + (u64::from(device_id) << 19);
    let mut block = [
        &[kind, 0][..],
        &[0; 2],
        &device_id.to_le_bytes(),
        &0x40u16.to_le_bytes(),
        &base.to_le_bytes(),
    ]
    .concat();
    block.resize(header, 0);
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
