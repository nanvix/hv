// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The device entries of an IVHD block (§5.2.2.1, Tables 103 to 110): the devices that the IOMMU
//! serves, and the DTE setting of each. The parser keeps them raw: pairing a range's start with its
//! end, and applying the settings, is its caller's.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::bytes::{read_u16, read_u32};
use vstd::prelude::*;

verus! {

/// A 4-byte device entry's `Type` (Table 105): every DeviceID that the IOMMU serves.
pub const ALL: u8 = 0x01;

/// One DeviceID.
pub const SELECT: u8 = 0x02;

/// The first DeviceID of a range, which the next entry, an `END_OF_RANGE`, closes.
pub const START_OF_RANGE: u8 = 0x03;

/// The last DeviceID of a range, inclusive.
pub const END_OF_RANGE: u8 = 0x04;

/// An 8-byte device entry's `Type` (Table 107): one DeviceID, whose requests carry the source
/// DeviceID in `extra`.
pub const ALIAS_SELECT: u8 = 0x42;

/// The first DeviceID of a range whose requests all carry the source DeviceID in `extra`.
pub const ALIAS_START_OF_RANGE: u8 = 0x43;

/// One DeviceID, with the extended DTE setting (Table 108) in `extra`.
pub const EXTENDED_SELECT: u8 = 0x46;

/// The first DeviceID of a range, with the extended DTE setting in `extra`.
pub const EXTENDED_START_OF_RANGE: u8 = 0x47;

/// An I/O APIC or an HPET, which `extra` names (Table 109).
pub const SPECIAL: u8 = 0x48;

/// The variable-length entry of a device that ACPI's namespace names (Table 110): 22 bytes, and
/// then the UID, whose length is byte 21.
pub const ACPI_HID: u8 = 0xf0;

/// An IVHD device entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceEntry {
    /// Types 00h to 3Fh take 4 bytes, and 40h to 7Fh 8 bytes. Of types 80h to FFh, whose length
    /// varies, hv knows `ACPI_HID` alone (Table 103).
    pub kind: u8,
    /// Bytes 1 and 2: the DeviceID that the entry describes, or the first or last of a range;
    /// `ALL` ignores it, and `SPECIAL` holds 0 there.
    pub device_id: u16,
    /// Byte 3: the DTE setting (Table 106), with SysMgt in bits 5:4.
    pub setting: u8,
    /// Bytes 4 to 7 of an 8-byte entry: an alias's source DeviceID (bits 23:8), the extended DTE
    /// setting, or a special device's handle (7:0), source DeviceID (23:8), and variety (31:24);
    /// 0 for the other entries.
    pub extra: u32,
}

/// An iterator over the device entries of `table[pos..end]`.
#[derive(Debug)]
pub struct DeviceEntries<'a> {
    table: &'a [u8],
    pos: usize,
    end: usize,
}

impl<'a> DeviceEntries<'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.pos <= self.end <= self.table.len()
        &&& spec::valid(self.table@, self.pos as int, self.end as int)
    }

    /// The entries that the iterator has yet to yield.
    pub closed spec fn spec_items(self) -> Seq<DeviceEntry> {
        spec::entries(self.table@, self.pos as int, self.end as int)
    }

    /// Decreases with every entry the iterator yields.
    pub closed spec fn spec_measure(self) -> nat {
        (self.end - self.pos) as nat
    }

    pub closed spec fn spec_new(table: &'a [u8], start: int, end: int) -> Self {
        DeviceEntries { table, pos: start as usize, end: end as usize }
    }

    pub(crate) fn new(table: &'a [u8], start: usize, end: usize) -> (r: Self)
        requires
            start <= end <= table.len(),
            spec::valid(table@, start as int, end as int),
        ensures
            r == Self::spec_new(table, start as int, end as int),
            r.spec_items() == spec::entries(table@, start as int, end as int),
    {
        DeviceEntries { table, pos: start, end }
    }
}

/// The length of the entry at `t[pos]`, if hv knows its type's length and the entry ends by `end`.
fn entry_len(t: &[u8], pos: usize, end: usize) -> (r: Option<usize>)
    requires
        pos <= end <= t.len(),
    ensures
        r is Some <==> spec::has_entry(t@, pos as int, end as int),
        r matches Some(n) ==> n == spec::entry_len(t@, pos as int),
{
    if pos == end {
        return None;
    }
    let kind = t[pos];
    let len = if kind < 0x40 {
        4
    } else if kind < 0x80 {
        8
    } else if kind == ACPI_HID && end - pos >= 22 {
        22 + t[pos + 21] as usize
    } else {
        return None;
    };
    if len > end - pos {
        None
    } else {
        Some(len)
    }
}

/// Whether entries whose lengths hv knows exactly cover `t[start..end]`.
pub(crate) fn validate(t: &[u8], start: usize, end: usize) -> (r: bool)
    requires
        start <= end <= t.len(),
    ensures
        r == spec::valid(t@, start as int, end as int),
{
    let mut pos = start;
    while pos < end
        invariant
            start <= pos <= end <= t.len(),
            spec::valid(t@, start as int, end as int) == spec::valid(t@, pos as int, end as int),
        decreases end - pos,
    {
        match entry_len(t, pos, end) {
            Some(len) => pos += len,
            None => return false,
        }
    }
    true
}

impl<'a> Iterator for DeviceEntries<'a> {
    type Item = DeviceEntry;

    fn next(&mut self) -> (r: Option<DeviceEntry>) {
        proof { use_type_invariant(&*self) }
        let (t, pos) = (self.table, self.pos);
        let len = entry_len(t, pos, self.end)?;
        let extra = if 0x40 <= t[pos] && t[pos] < 0x80 {
            read_u32(t, pos + 4)
        } else {
            0
        };
        self.pos += len;
        Some(
            DeviceEntry {
                kind: t[pos],
                device_id: read_u16(t, pos + 1),
                setting: t[pos + 3],
                extra,
            },
        )
    }
}

} // verus!
