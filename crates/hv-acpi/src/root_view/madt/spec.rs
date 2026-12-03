// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the root's copy of the MADT holds.
use crate::bytes::spec::spec_u32;
use crate::entries::spec::{entry_len, has_entry};
use crate::madt::spec::{entry, valid_madt};
use crate::madt::{FIXED_LEN, MadtEntry};
use crate::sdt::spec::{spec_checksum, table_at};
use vstd::prelude::*;

verus! {

/// The table that `bytes` starts with, if it's a valid MADT.
pub open spec fn madt_at(bytes: Seq<u8>) -> Option<Seq<u8>> {
    match table_at(bytes) {
        Some(t) => if valid_madt(t) {
            Some(t)
        } else {
            None
        },
        None => None,
    }
}

/// Whether the root's copy keeps the structure `e`: it isn't a processor's local APIC or local
/// x2APIC, or `apic_ids` lists that processor's APIC ID.
pub open spec fn visible(e: MadtEntry, apic_ids: Seq<u32>) -> bool {
    match e {
        MadtEntry::LocalApic { apic_id, .. } => apic_ids.contains(apic_id as u32),
        MadtEntry::LocalX2Apic { x2apic_id, .. } => apic_ids.contains(x2apic_id),
        _ => true,
    }
}

pub open spec fn visible_to(apic_ids: Seq<u32>) -> spec_fn(MadtEntry) -> bool {
    |e: MadtEntry| visible(e, apic_ids)
}

/// The interrupt controller structures of `t[pos..end]`, decoded as `Madt::entries` decodes them:
/// `entries::spec::entries` over a byte sequence.
pub open spec fn structures(t: Seq<u8>, pos: int, end: int) -> Seq<MadtEntry>
    decreases end - pos,
{
    if has_entry(t, pos, end, false) {
        seq![entry(t, pos)] + structures(t, pos + entry_len(t, pos, false), end)
    } else {
        seq![]
    }
}

/// The bytes of the structures of `t[pos..end]` that the root's copy keeps.
pub open spec fn visible_bytes(t: Seq<u8>, pos: int, end: int, apic_ids: Seq<u32>) -> Seq<u8>
    decreases end - pos,
{
    if has_entry(t, pos, end, false) {
        let next = pos + entry_len(t, pos, false);
        let rest = visible_bytes(t, next, end, apic_ids);
        if visible(entry(t, pos), apic_ids) {
            t.subrange(pos, next) + rest
        } else {
            rest
        }
    } else {
        seq![]
    }
}

/// `c` is the root's copy of the MADT `t`: the header and fixed fields of `t`, with the copy's
/// length and a checksum that makes it sum to zero, followed by the structures of `t` that stay
/// visible to `apic_ids`, in their order.
pub open spec fn is_copy(t: Seq<u8>, apic_ids: Seq<u32>, c: Seq<u8>) -> bool {
    let structures = visible_bytes(t, FIXED_LEN as int, t.len() as int, apic_ids);
    &&& c.len() == FIXED_LEN + structures.len()
    &&& c.subrange(0, 4) == t.subrange(0, 4)
    &&& spec_u32(c, 4) == c.len()
    &&& c[8] == t[8]
    &&& c.subrange(10, FIXED_LEN as int) == t.subrange(10, FIXED_LEN as int)
    &&& spec_checksum(c) == 0
    &&& c.subrange(FIXED_LEN as int, c.len() as int) == structures
}

/// `c` is a valid MADT whose structures are those of `t` that stay visible to `apic_ids`, in their
/// order.
pub open spec fn filtered(t: Seq<u8>, apic_ids: Seq<u32>, c: Seq<u8>) -> bool {
    &&& valid_madt(c)
    &&& structures(c, FIXED_LEN as int, c.len() as int) == structures(
        t,
        FIXED_LEN as int,
        t.len() as int,
    ).filter(visible_to(apic_ids))
}

} // verus!
