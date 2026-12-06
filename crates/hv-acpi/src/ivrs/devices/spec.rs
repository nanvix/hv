// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layout of IVHD device entries (AMD IOMMU specification 48882 rev 3.11, §5.2.2.1, Tables
//! 103 to 107 and 110).
use super::*;
use crate::bytes::spec::*;
use vstd::prelude::*;

verus! {

/// The length of the entry at `t[pos]`, by its type (Table 103), or for `ACPI_HID` by the length of
/// its UID (Table 110); 0 for the other variable-length types, whose length hv doesn't know.
pub open spec fn entry_len(t: Seq<u8>, pos: int) -> int {
    let kind = t[pos];
    if kind < 0x40 {
        4
    } else if kind < 0x80 {
        8
    } else if kind == ACPI_HID {
        22 + t[pos + 21]
    } else {
        0
    }
}

/// An entry whose length hv knows starts at `t[pos]` and ends by `end`.
pub open spec fn has_entry(t: Seq<u8>, pos: int, end: int) -> bool {
    &&& pos < end
    &&& t[pos] >= 0x80 ==> t[pos] == ACPI_HID && pos + 22 <= end
    &&& pos + entry_len(t, pos) <= end
}

/// Entries whose lengths hv knows exactly cover `t[pos..end]`.
pub open spec fn valid(t: Seq<u8>, pos: int, end: int) -> bool
    decreases end - pos,
{
    if pos >= end {
        pos == end
    } else if has_entry(t, pos, end) {
        valid(t, pos + entry_len(t, pos), end)
    } else {
        false
    }
}

/// The entry at `t[pos]`: an 8-byte entry's last four bytes are its `extra`.
pub open spec fn entry(t: Seq<u8>, pos: int) -> DeviceEntry {
    DeviceEntry {
        kind: t[pos],
        device_id: spec_u16(t, pos + 1),
        setting: t[pos + 3],
        extra: if 0x40 <= t[pos] < 0x80 {
            spec_u32(t, pos + 4)
        } else {
            0
        },
    }
}

/// The entries of `t[pos..end]`, up to the first one whose length hv doesn't know or that doesn't
/// end by `end`.
pub open spec fn entries(t: Seq<u8>, pos: int, end: int) -> Seq<DeviceEntry>
    decreases end - pos,
{
    if has_entry(t, pos, end) {
        seq![entry(t, pos)] + entries(t, pos + entry_len(t, pos), end)
    } else {
        seq![]
    }
}

impl<'a> vstd::std_specs::iter::IteratorSpecImpl for DeviceEntries<'a> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    open spec fn remaining(&self) -> Seq<DeviceEntry> {
        self.spec_items()
    }

    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(self.spec_items().len(), |i: int| true)
    }

    open spec fn decrease(&self) -> Option<nat> {
        Some(self.spec_measure())
    }

    open spec fn peek(&self, index: int) -> Option<DeviceEntry> {
        None
    }
}

} // verus!
