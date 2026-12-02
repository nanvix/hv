// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's view of the ACPI tables.
use super::AcpiMemory;
use crate::bytes::spec::{spec_u32, spec_u64};
use crate::rsdp::Rsdp;
use crate::sdt::HEADER_LEN;
use crate::sdt::spec::{spec_checksum, table_at};
use crate::write::spec::{le32, le64};
use vstd::prelude::*;

verus! {

/// The table at `address`: one ACPI region holds its header and all of its `Length` bytes, and they
/// sum to zero.
pub open spec fn table<M: AcpiMemory>(mem: &M, address: u64) -> Option<Seq<u8>> {
    match mem.spec_bytes_at(address) {
        Some(b) => match table_at(b) {
            Some(t) => if spec_checksum(t) == 0 {
                Some(t)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// The signature of the table at `address`.
pub open spec fn signature<M: AcpiMemory>(mem: &M, address: u64) -> Seq<u8> {
    match table(mem, address) {
        Some(t) => t.subrange(0, 4),
        None => seq![],
    }
}

/// The root table at `address`: the XSDT if `wide`, and the RSDT otherwise.
pub open spec fn root_table<M: AcpiMemory>(mem: &M, address: u64, wide: bool) -> Option<Seq<u8>> {
    let expected = if wide {
        crate::xsdt::SIGNATURE@
    } else {
        crate::rsdt::SIGNATURE@
    };
    match table(mem, address) {
        Some(t) => if t.subrange(0, 4) == expected {
            Some(t)
        } else {
            None
        },
        None => None,
    }
}

/// Whether the root doesn't see the tables with this signature: hv owns the IOMMU that the DMAR
/// describes.
pub open spec fn hidden(signature: Seq<u8>) -> bool {
    signature == crate::dmar::SIGNATURE@
}

/// Every address in `addresses` holds a valid table.
pub open spec fn all_valid<M: AcpiMemory>(mem: &M, addresses: Seq<u64>) -> bool {
    forall|i: int| 0 <= i < addresses.len() ==> (#[trigger] table(mem, addresses[i])) is Some
}

/// The size of a root table entry: 8 bytes in the XSDT, 4 in the RSDT.
pub open spec fn width(wide: bool) -> int {
    if wide {
        8
    } else {
        4
    }
}

/// The address in the root table entry at `t[pos]`.
pub open spec fn entry_at(t: Seq<u8>, pos: int, wide: bool) -> u64 {
    if wide {
        spec_u64(t, pos)
    } else {
        spec_u32(t, pos) as u64
    }
}

/// The addresses in the entries of the root table `t` from `pos` on, ignoring a trailing partial
/// entry as the parsers do.
pub open spec fn listed(t: Seq<u8>, pos: int, wide: bool) -> Seq<u64>
    decreases t.len() - pos,
{
    if 0 <= pos && pos + width(wide) <= t.len() {
        seq![entry_at(t, pos, wide)] + listed(t, pos + width(wide), wide)
    } else {
        seq![]
    }
}

/// The bytes of a root table entry that holds `address`.
pub open spec fn encoded(address: u64, wide: bool) -> Seq<u8> {
    if wide {
        le64(address)
    } else {
        le32(address as u32)
    }
}

/// The entries that the root's copy of the root table `t` has for the entries of `t` from `pos` on:
/// none for a table that the root doesn't see, `madt` for the MADT, and the same entry for any
/// other table.
pub open spec fn kept<M: AcpiMemory>(mem: &M, madt: u64, t: Seq<u8>, pos: int, wide: bool) -> Seq<
    u8,
>
    decreases t.len() - pos,
{
    if 0 <= pos && pos + width(wide) <= t.len() {
        let signature = signature(mem, entry_at(t, pos, wide));
        let rest = kept(mem, madt, t, pos + width(wide), wide);
        if hidden(signature) {
            rest
        } else if signature == crate::madt::SIGNATURE@ {
            encoded(madt, wide) + rest
        } else {
            t.subrange(pos, pos + width(wide)) + rest
        }
    } else {
        seq![]
    }
}

/// `c` is the root's copy of the root table `t`: the header of `t`, with the copy's length and a
/// checksum that makes it sum to zero, followed by the entries that the root's copy keeps.
pub open spec fn is_root_copy<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    t: Seq<u8>,
    wide: bool,
    c: Seq<u8>,
) -> bool {
    let entries = kept(mem, madt, t, HEADER_LEN as int, wide);
    &&& c.len() == HEADER_LEN + entries.len()
    &&& c.subrange(0, 4) == t.subrange(0, 4)
    &&& spec_u32(c, 4) == c.len()
    &&& c[8] == t[8]
    &&& c.subrange(10, HEADER_LEN as int) == t.subrange(10, HEADER_LEN as int)
    &&& spec_checksum(c) == 0
    &&& c.subrange(HEADER_LEN as int, c.len() as int) == entries
}

/// The addresses that the root's copy of a root table lists for the addresses `es` that the
/// firmware's lists: none for a table that the root doesn't see, `madt` for the MADT, and the same
/// address for any other table.
pub open spec fn root_entries<M: AcpiMemory>(mem: &M, madt: u64, es: Seq<u64>) -> Seq<u64>
    decreases es.len(),
{
    if es.len() == 0 {
        seq![]
    } else {
        let signature = signature(mem, es[0]);
        let rest = root_entries(mem, madt, es.drop_first());
        if hidden(signature) {
            rest
        } else if signature == crate::madt::SIGNATURE@ {
            seq![madt] + rest
        } else {
            seq![es[0]] + rest
        }
    }
}

/// Every address in `addresses` is `madt`, or holds a valid table that the root sees and that isn't
/// a MADT.
pub open spec fn resolves<M: AcpiMemory>(mem: &M, madt: u64, addresses: Seq<u64>) -> bool {
    forall|i: int|
        0 <= i < addresses.len() ==> #[trigger] addresses[i] == madt || (table(
            mem,
            addresses[i],
        ) is Some && !hidden(signature(mem, addresses[i])) && signature(mem, addresses[i])
            != crate::madt::SIGNATURE@)
}

/// The root table `c` lists the root's entries for the addresses that the root table `t` lists,
/// and each of them resolves.
pub open spec fn lists<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    t: Seq<u8>,
    wide: bool,
    c: Seq<u8>,
) -> bool {
    let entries = listed(c, HEADER_LEN as int, wide);
    &&& entries == root_entries(mem, madt, listed(t, HEADER_LEN as int, wide))
    &&& resolves(mem, madt, entries)
}

/// The first of the tables at `addresses` that has `signature`, if every table before it is valid.
pub open spec fn find_in<M: AcpiMemory>(mem: &M, addresses: Seq<u64>, signature: Seq<u8>) -> Option<
    Seq<u8>,
>
    decreases addresses.len(),
{
    if addresses.len() == 0 {
        None
    } else {
        match table(mem, addresses[0]) {
            Some(t) => if t.subrange(0, 4) == signature {
                Some(t)
            } else {
                find_in(mem, addresses.drop_first(), signature)
            },
            None => None,
        }
    }
}

/// The XSDT's address if `rsdp` gives one, and 0 otherwise.
pub open spec fn xsdt_of(rsdp: Rsdp) -> u64 {
    match rsdp.xsdt_address {
        Some(address) => address,
        None => 0,
    }
}

/// The root table that hv looks tables up in: the XSDT if the RSDP gives one, as OSPM does, and
/// the RSDT otherwise.
pub open spec fn primary(rsdp: Rsdp) -> Option<(u64, bool)> {
    if xsdt_of(rsdp) != 0 {
        Some((xsdt_of(rsdp), true))
    } else if rsdp.rsdt_address != 0 {
        Some((rsdp.rsdt_address as u64, false))
    } else {
        None
    }
}

/// The first table with `signature` that the RSDP's primary root table lists.
pub open spec fn found<M: AcpiMemory>(mem: &M, rsdp: Rsdp, signature: Seq<u8>) -> Option<Seq<u8>> {
    match primary(rsdp) {
        Some((root, wide)) => match root_table(mem, root, wide) {
            Some(t) => find_in(mem, listed(t, HEADER_LEN as int, wide), signature),
            None => None,
        },
        None => None,
    }
}

} // verus!
