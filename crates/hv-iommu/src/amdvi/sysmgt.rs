// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each DeviceID's SysMgt (docs/architecture/boot.md, "AMD-Vi first"). The IVRS's device entries
//! give devices a DTE setting (Table 106), whose SysMgt (bits 5:4) hv's device table copies into
//! each device's entry (bits 105:104), or 00b where they give none. hv reads the entries of the
//! IVHD blocks that `ivrs::take` read, and covers DeviceIDs as Linux's parse does
//! (`init_iommu_from_acpi`):
//! - ALL covers every DeviceID; SELECT and EXTENDED_SELECT cover their own, and so does ACPI_HID,
//!   in a type-40h block, the only type that defines it (Linux skips it in the others);
//!   ALIAS_SELECT covers its own and the alias that its requests carry; SPECIAL covers the
//!   DeviceID that it names.
//! - A range's start (START_OF_RANGE, ALIAS_START_OF_RANGE, or EXTENDED_START_OF_RANGE) covers
//!   every DeviceID up to the END_OF_RANGE after it, and an alias's range also covers its alias.
//!   Entries between them apply as usual.
//! - Where entries cover a DeviceID more than once, their values combine bit by bit, as Linux sets
//!   the entry's bits.
//!
//! hv refuses a range that it can't read one way: an END_OF_RANGE with no start before it, an end
//! below its start, a start while another is open, or a start still open at the end of its block.
//!
//! Only the bound is verified: each value is 0 to 3, none of which lets a device reach memory but
//! through the domain (Table 7), so isolation doesn't depend on which DeviceIDs an entry covers.
//! The tests and the `amdvi-ivrs` fuzz target check the coverage.

use alloc::vec::Vec;

use hv_acpi::ivrs::devices::{
    ACPI_HID, ALIAS_SELECT, ALIAS_START_OF_RANGE, ALL, DeviceEntries, END_OF_RANGE,
    EXTENDED_SELECT, EXTENDED_START_OF_RANGE, SELECT, SPECIAL, START_OF_RANGE,
};
use hv_acpi::ivrs::{Block, IVHD_40H, Ivrs as Table};
use vstd::prelude::*;

use super::ivrs::Refusal;

verus! {

/// The DeviceIDs of PCI segment 0, one for each entry of the device table.
pub const DEVICE_IDS: usize = 0x1_0000;

/// Whether `s` holds a SysMgt, 0 to 3, for each DeviceID.
pub open spec fn values(s: Seq<u8>) -> bool {
    &&& s.len() == DEVICE_IDS
    &&& forall|d: int| 0 <= d < DEVICE_IDS ==> #[trigger] s[d] <= 3
}

/// A range that a start entry opened: its first DeviceID, its SysMgt, and the alias that its
/// requests carry, for an alias's range.
#[derive(Clone, Copy)]
struct Open {
    first: u16,
    value: u8,
    alias: Option<u16>,
}

/// Each DeviceID's SysMgt, from the device entries of the IVHD blocks of type `kind` in `table`,
/// the type that `ivrs::take` read. Fails on a range that hv can't read one way.
pub fn of(table: &Table, kind: u8) -> (r: Result<Vec<u8>, Refusal>)
    ensures
        r matches Ok(s) ==> values(s@),
{
    // hv's allocator never frees, so the vector takes its final size at once rather than grow.
    let mut s: Vec<u8> = Vec::with_capacity(DEVICE_IDS);
    while s.len() < DEVICE_IDS
        invariant
            s@.len() <= DEVICE_IDS,
            forall|d: int| 0 <= d < s@.len() ==> #[trigger] s@[d] <= 3,
        decreases DEVICE_IDS - s@.len(),
    {
        s.push(0);
    }
    for block in table.blocks()
        invariant
            values(s@),
    {
        match block {
            Block::Ivhd(ivhd) if ivhd.kind == kind => read(&mut s, ivhd.entries, kind == IVHD_40H)?,
            _ => {},
        }
    }
    Ok(s)
}

/// Combines into `s` the SysMgt that the device entries `entries` of one IVHD give each DeviceID,
/// reading ACPI_HID entries only if `acpi_hid`, in a type-40h block. Fails on a range that hv can't
/// read one way.
fn read(s: &mut Vec<u8>, entries: DeviceEntries<'_>, acpi_hid: bool) -> (r: Result<(), Refusal>)
    requires
        values(old(s)@),
    ensures
        values(final(s)@),
{
    let mut open: Option<Open> = None;
    for e in entries
        invariant
            values(s@),
            open matches Some(o) ==> o.value <= 3,
    {
        let setting = e.setting;
        let value = (setting >> 4u8) & 3u8;
        proof {
            assert(value <= 3) by (bit_vector)
                requires
                    value == (setting >> 4u8) & 3u8,
            ;
        }
        if e.kind == END_OF_RANGE {
            match open {
                Some(o) => {
                    if e.device_id < o.first {
                        return Err(Refusal::RangeBackwards { first: o.first, last: e.device_id });
                    }
                    cover(s, o.first, e.device_id, o.value);
                    if let Some(alias) = o.alias {
                        cover(s, alias, alias, o.value);
                    }
                    open = None;
                },
                None => return Err(Refusal::RangeUnopened { last: e.device_id }),
            }
        } else if e.kind == START_OF_RANGE || e.kind == EXTENDED_START_OF_RANGE || e.kind
            == ALIAS_START_OF_RANGE {
            if let Some(o) = open {
                return Err(Refusal::RangeNested { first: o.first, next: e.device_id });
            }
            let alias = if e.kind == ALIAS_START_OF_RANGE {
                Some(source(e.extra))
            } else {
                None
            };
            open = Some(Open { first: e.device_id, value, alias });
        } else if e.kind == ALL {
            cover(s, 0, 0xffff, value);
        } else if e.kind == SELECT || e.kind == EXTENDED_SELECT || (acpi_hid && e.kind
            == ACPI_HID) {
            cover(s, e.device_id, e.device_id, value);
        } else if e.kind == ALIAS_SELECT {
            cover(s, e.device_id, e.device_id, value);
            let alias = source(e.extra);
            cover(s, alias, alias, value);
        } else if e.kind == SPECIAL {
            let device = source(e.extra);
            cover(s, device, device, value);
        }
    }
    match open {
        Some(o) => Err(Refusal::RangeUnclosed { first: o.first }),
        None => Ok(()),
    }
}

/// The DeviceID in bits 23:8 of an 8-byte entry's `extra`: the alias that an alias's requests
/// carry, or the special device's own (Tables 107 and 109).
fn source(extra: u32) -> u16 {
    ((extra >> 8u32) & 0xffff) as u16
}

/// Combines `value` into the SysMgt of every DeviceID from `first` to `last`.
fn cover(s: &mut Vec<u8>, first: u16, last: u16, value: u8)
    requires
        values(old(s)@),
        first <= last,
        value <= 3,
    ensures
        values(final(s)@),
{
    let mut d = first as usize;
    while d <= last as usize
        invariant
            values(s@),
            first <= d <= last as usize + 1,
            value <= 3,
        decreases last as usize + 1 - d,
    {
        let old = s[d];
        let new = old | value;
        proof {
            assert(new <= 3) by (bit_vector)
                requires
                    new == old | value,
                    old <= 3,
                    value <= 3,
            ;
        }
        s.set(d, new);
        d += 1;
    }
}

} // verus!
