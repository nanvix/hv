// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's view of the ACPI tables.
use super::fadt::spec::targets;
use super::madt::spec::{filtered, is_copy};
use super::mcfg::FRESH;
use super::mcfg::spec::is_root_mcfg;
use super::ssdt::SSDT_LEN;
use super::ssdt::spec::is_ssdt;
use super::{APIC_ID_LIMIT, AcpiMemory, Added, COPIES, Device, Presented, RootView};
use crate::bytes::spec::{spec_u32, spec_u64};
use crate::mcfg::{ALLOCATION_LEN, FIXED_LEN};
use crate::rsdp::spec::{spec_rsdp, valid_rsdp};
use crate::rsdp::{Rsdp, V2_LEN};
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

/// Whether the root doesn't see the tables with this signature: hv owns the IOMMUs that the DMAR
/// and the IVRS describe.
pub open spec fn hidden(signature: Seq<u8>) -> bool {
    signature == crate::dmar::SIGNATURE@ || signature == crate::ivrs::SIGNATURE@
}

/// Whether the root's copy of a root table drops the entries of the tables with this signature:
/// those that the root doesn't see, and the firmware's MCFG if the view adds hv-ctl's tables, whose
/// MCFG takes its place.
pub open spec fn dropped(signature: Seq<u8>, added: Option<Added>) -> bool {
    hidden(signature) || (added is Some && signature == crate::mcfg::SIGNATURE@)
}

/// The addresses of the tables that the view adds for hv-ctl, if any: its MCFG, then its SSDT.
pub open spec fn added_addresses(added: Option<Added>) -> Seq<u64> {
    match added {
        Some(a) => seq![a.mcfg, a.ssdt],
        None => seq![],
    }
}

/// The root table entries that hold the addresses of the tables that the view adds for hv-ctl.
pub open spec fn added_entries(added: Option<Added>, wide: bool) -> Seq<u8> {
    match added {
        Some(a) => encoded(a.mcfg, wide) + encoded(a.ssdt, wide),
        None => seq![],
    }
}

/// How many bytes the root's copy of a root table `wide` may take beyond the firmware's: room for
/// the entries of the tables that the view adds for hv-ctl.
pub open spec fn extra(added: Option<Added>, wide: bool) -> int {
    if added is Some {
        2 * width(wide)
    } else {
        0
    }
}

/// An RSDT's 32-bit entries can hold the addresses of the tables that the view adds for hv-ctl.
pub open spec fn added_fit(added: Option<Added>, wide: bool) -> bool {
    !wide ==> (added matches Some(a) ==> a.mcfg <= u32::MAX && a.ssdt <= u32::MAX)
}

/// The table at `address` is valid, and so are the tables that it points at if it's an FADT.
pub open spec fn valid<M: AcpiMemory>(mem: &M, address: u64) -> bool {
    table(mem, address) matches Some(t) && (t.subrange(0, 4) == crate::fadt::SIGNATURE@ ==> targets(
        mem,
        t,
    ))
}

/// Every address in `addresses` holds a valid table.
pub open spec fn all_valid<M: AcpiMemory>(mem: &M, addresses: Seq<u64>) -> bool {
    forall|i: int| 0 <= i < addresses.len() ==> #[trigger] valid(mem, addresses[i])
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
/// none for a table that it drops, `madt` for the MADT, and the same entry for any other table;
/// then those of the tables that the view adds for hv-ctl. It's opaque, as `is_root_copy` and
/// `lists` are, so that the code that copies a root table only carries them: the proofs that need
/// their definitions reveal them.
#[verifier::opaque]
pub open spec fn kept<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    t: Seq<u8>,
    pos: int,
    wide: bool,
) -> Seq<u8>
    decreases t.len() - pos,
{
    if 0 <= pos && pos + width(wide) <= t.len() {
        let signature = signature(mem, entry_at(t, pos, wide));
        let rest = kept(mem, madt, added, t, pos + width(wide), wide);
        if dropped(signature, added) {
            rest
        } else if signature == crate::madt::SIGNATURE@ {
            encoded(madt, wide) + rest
        } else {
            t.subrange(pos, pos + width(wide)) + rest
        }
    } else {
        added_entries(added, wide)
    }
}

/// `c` is the root's copy of the root table `t`: the header of `t`, with the copy's length and a
/// checksum that makes it sum to zero, followed by the entries that the root's copy keeps.
#[verifier::opaque]
pub open spec fn is_root_copy<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    t: Seq<u8>,
    wide: bool,
    c: Seq<u8>,
) -> bool {
    let entries = kept(mem, madt, added, t, HEADER_LEN as int, wide);
    &&& c.len() == HEADER_LEN + entries.len()
    &&& c.subrange(0, 4) == t.subrange(0, 4)
    &&& spec_u32(c, 4) == c.len()
    &&& c[8] == t[8]
    &&& c.subrange(10, HEADER_LEN as int) == t.subrange(10, HEADER_LEN as int)
    &&& spec_checksum(c) == 0
    &&& c.subrange(HEADER_LEN as int, c.len() as int) == entries
}

/// The addresses that the root's copy of a root table lists for the addresses `es` that the
/// firmware's lists: none for a table that it drops, `madt` for the MADT, and the same address for
/// any other table; then those of the tables that the view adds for hv-ctl.
pub open spec fn root_entries<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    es: Seq<u64>,
) -> Seq<u64>
    decreases es.len(),
{
    if es.len() == 0 {
        added_addresses(added)
    } else {
        let signature = signature(mem, es[0]);
        let rest = root_entries(mem, madt, added, es.drop_first());
        if dropped(signature, added) {
            rest
        } else if signature == crate::madt::SIGNATURE@ {
            seq![madt] + rest
        } else {
            seq![es[0]] + rest
        }
    }
}

/// `out`, which lies at `base`, presents hv-ctl's device as `hvctl` says if there's one, `device`,
/// in its first `len` bytes, and doesn't present it if there's none.
pub open spec fn shows<M: AcpiMemory>(
    mem: &M,
    firmware: Rsdp,
    device: Option<Device>,
    out: Seq<u8>,
    base: u64,
    hvctl: Option<Presented>,
    len: int,
) -> bool {
    match device {
        Some(d) => presents(mem, firmware, d, out, base, hvctl, len),
        None => hvctl is None,
    }
}

/// Every address in `addresses` is `madt`, or that of a table that the view adds for hv-ctl, or
/// holds a valid table that the root's copy keeps and that isn't a MADT.
pub open spec fn resolves<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    addresses: Seq<u64>,
) -> bool {
    forall|i: int|
        0 <= i < addresses.len() ==> #[trigger] addresses[i] == madt || added_addresses(
            added,
        ).contains(addresses[i]) || (valid(mem, addresses[i]) && !dropped(
            signature(mem, addresses[i]),
            added,
        ) && signature(mem, addresses[i]) != crate::madt::SIGNATURE@)
}

/// The root table `c` lists the root's entries for the addresses that the root table `t` lists,
/// and each of them resolves.
#[verifier::opaque]
pub open spec fn lists<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    t: Seq<u8>,
    wide: bool,
    c: Seq<u8>,
) -> bool {
    let entries = listed(c, HEADER_LEN as int, wide);
    &&& entries == root_entries(mem, madt, added, listed(t, HEADER_LEN as int, wide))
    &&& resolves(mem, madt, added, entries)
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

/// The one of the tables at `addresses` that has `signature`, if each of them is valid and only one
/// has it.
pub open spec fn single_in<M: AcpiMemory>(
    mem: &M,
    addresses: Seq<u64>,
    signature: Seq<u8>,
) -> Option<Seq<u8>>
    decreases addresses.len(),
{
    if addresses.len() == 0 {
        None
    } else {
        let rest = addresses.drop_first();
        match table(mem, addresses[0]) {
            Some(t) if t.subrange(0, 4) == signature => if none_in(mem, rest, signature) {
                Some(t)
            } else {
                None
            },
            Some(_) => single_in(mem, rest, signature),
            None => None,
        }
    }
}

/// The table with `signature` that the RSDP's primary root table lists, if it lists only one, and
/// each table that it lists is valid.
pub open spec fn single<M: AcpiMemory>(mem: &M, rsdp: Rsdp, signature: Seq<u8>) -> Option<Seq<u8>> {
    match primary(rsdp) {
        Some((root, wide)) => match root_table(mem, root, wide) {
            Some(t) => single_in(mem, listed(t, HEADER_LEN as int, wide), signature),
            None => None,
        },
        None => None,
    }
}

/// Every one of the tables at `addresses` is valid, and none has `signature`.
pub open spec fn none_in<M: AcpiMemory>(mem: &M, addresses: Seq<u64>, signature: Seq<u8>) -> bool
    decreases addresses.len(),
{
    addresses.len() == 0 || (table(mem, addresses[0]) matches Some(t) && t.subrange(0, 4)
        != signature && none_in(mem, addresses.drop_first(), signature))
}

/// The firmware lists no table with `signature`: the RSDP's primary root table is valid, and so is
/// every table that it lists, and none has `signature`; or the RSDP gives no root table.
pub open spec fn unlisted<M: AcpiMemory>(mem: &M, rsdp: Rsdp, signature: Seq<u8>) -> bool {
    match primary(rsdp) {
        Some((root, wide)) => root_table(mem, root, wide) matches Some(t) && none_in(
            mem,
            listed(t, HEADER_LEN as int, wide),
            signature,
        ),
        None => true,
    }
}

/// The size of the table `t`, or 0 for none.
pub open spec fn size(t: Option<Seq<u8>>) -> int {
    match t {
        Some(t) => t.len() as int,
        None => 0,
    }
}

/// How much memory the root's view needs at most for the firmware's RSDP `firmware`: the RSDP's
/// slot, the MADT, and each root table that the firmware has, with up to 7 bytes of padding; and if
/// it presents hv-ctl's device, `device`, the root's MCFG and hv-ctl's SSDT, each with up to 7 bytes
/// of padding, and the root tables' entries for them.
pub open spec fn max_len<M: AcpiMemory>(mem: &M, firmware: Rsdp, device: bool) -> int {
    let xsdt = if xsdt_of(firmware) != 0 {
        7 + size(table(mem, xsdt_of(firmware)))
    } else {
        0
    };
    let rsdt = if firmware.rsdt_address != 0 {
        7 + size(table(mem, firmware.rsdt_address as u64))
    } else {
        0
    };
    let hvctl = if device {
        7 + source(mem, firmware).len() + ALLOCATION_LEN + 7 + SSDT_LEN + 16 + 8
    } else {
        0
    };
    COPIES + size(found(mem, firmware, crate::madt::SIGNATURE@)) + xsdt + rsdt + hvctl
}

/// The MCFG that the root's MCFG copies: the firmware's, or [`FRESH`] if the firmware lists none,
/// or one too short for an MCFG's fixed part.
pub open spec fn source<M: AcpiMemory>(mem: &M, firmware: Rsdp) -> Seq<u8> {
    let found = found(mem, firmware, crate::mcfg::SIGNATURE@);
    if found is Some && found.unwrap().len() >= FIXED_LEN {
        found.unwrap()
    } else {
        FRESH@
    }
}

/// The tables that the view adds for hv-ctl's device, if it presents it.
pub open spec fn added_of(hvctl: Option<Presented>) -> Option<Added> {
    match hvctl {
        Some(p) => Some(p.tables),
        None => None,
    }
}

/// `out`, which lies at `base`, presents hv-ctl's device `device` as `hvctl` says, in its first
/// `len` bytes: if it does, the root's MCFG, a copy of [`source`] with an allocation for
/// `hvctl`'s segment, the highest one that the source doesn't list, and hv-ctl's SSDT for that
/// segment; if it doesn't, the source lists every segment.
pub open spec fn presents<M: AcpiMemory>(
    mem: &M,
    firmware: Rsdp,
    device: Device,
    out: Seq<u8>,
    base: u64,
    hvctl: Option<Presented>,
    len: int,
) -> bool {
    let source = source(mem, firmware);
    match hvctl {
        Some(p) => {
            &&& super::mcfg::spec::free(source, p.segment)
            &&& placed(out, base, p.tables.mcfg, len)
            &&& is_root_mcfg(
                source,
                p.segment,
                device.ecam as u64,
                copy_at(out, base, p.tables.mcfg),
            )
            &&& placed(out, base, p.tables.ssdt, len)
            &&& is_ssdt(copy_at(out, base, p.tables.ssdt), p.segment, device.ecam, device.window)
        },
        None => forall|u: u16| super::mcfg::spec::listed(source, u),
    }
}

/// The table at the physical address `address` in `out`, which lies at `base`, by its own `Length`.
pub open spec fn copy_at(out: Seq<u8>, base: u64, address: u64) -> Seq<u8> {
    let off = address - base;
    out.subrange(off, off + spec_u32(out, off + 4))
}

/// The table at `address` lies in the first `len` bytes of `out`, which lies at `base`.
pub open spec fn placed(out: Seq<u8>, base: u64, address: u64, len: int) -> bool {
    let off = address - base;
    &&& base <= address
    &&& off + 8 <= len <= out.len()
    &&& off + spec_u32(out, off + 4) <= len
}

/// `out`, which lies at `base`, holds at `address` the root's copy of the root table at `root` (the
/// XSDT if `wide`), with `madt` as the MADT copy's address and the tables `added` for hv-ctl, in
/// its first `len` bytes.
pub open spec fn root_copied<M: AcpiMemory>(
    mem: &M,
    madt: u64,
    added: Option<Added>,
    root: u64,
    wide: bool,
    out: Seq<u8>,
    base: u64,
    address: u64,
    len: int,
) -> bool {
    let c = copy_at(out, base, address);
    &&& placed(out, base, address, len)
    &&& root_table(mem, root, wide) matches Some(t) && is_root_copy(mem, madt, added, t, wide, c)
        && lists(mem, madt, added, t, wide, c)
}

/// Device interrupts can reach every root vCPU in `apic_ids` without interrupt remapping.
pub open spec fn reachable(apic_ids: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < apic_ids.len() ==> apic_ids[i] < APIC_ID_LIMIT
}

/// `view` is the root's view of the ACPI tables that the firmware's RSDP at `rsdp` leads to, in the
/// first `view.len` bytes of `out`, which lies at `base`:
/// - the root's RSDP at `base`, with the firmware's OEM ID and revision, leading to the copies;
/// - the copy of the firmware's MADT that lists only the processors in `apic_ids`, which device
///   interrupts can all reach;
/// - with `device`, hv-ctl's device, the root's MCFG and hv-ctl's SSDT, unless the firmware's MCFG
///   lists every segment;
/// - a copy of each root table that the firmware has, without the tables that the root doesn't
///   see, with the MADT copy in place of the MADT, with the root's MCFG and hv-ctl's SSDT in place
///   of the firmware's MCFG if the view has them, and with every address in it resolving.
pub open spec fn is_view<M: AcpiMemory>(
    mem: &M,
    rsdp: u64,
    apic_ids: Seq<u32>,
    device: Option<Device>,
    base: u64,
    out: Seq<u8>,
    view: RootView,
) -> bool {
    match mem.spec_bytes_at(rsdp) {
        Some(bytes) => {
            let firmware = spec_rsdp(bytes);
            let root_rsdp = out.subrange(0, V2_LEN as int);
            let len = view.len as int;
            &&& valid_rsdp(bytes)
            &&& view.rsdp == base
            &&& V2_LEN <= view.len <= out.len()
            &&& valid_rsdp(root_rsdp)
            &&& spec_rsdp(root_rsdp) == (Rsdp {
                oem_id: firmware.oem_id,
                revision: firmware.revision,
                rsdt_address: view.rsdt as u32,
                xsdt_address: if firmware.revision >= 2 {
                    Some(view.xsdt)
                } else {
                    None
                },
            })
            &&& placed(out, base, view.madt, len)
            &&& reachable(apic_ids)
            &&& found(mem, firmware, crate::madt::SIGNATURE@) matches Some(madt) && is_copy(
                madt,
                apic_ids,
                copy_at(out, base, view.madt),
            ) && filtered(madt, apic_ids, copy_at(out, base, view.madt))
            &&& shows(mem, firmware, device, out, base, view.hvctl, len)
            &&& if xsdt_of(firmware) == 0 {
                view.xsdt == 0
            } else {
                root_copied(
                    mem,
                    view.madt,
                    added_of(view.hvctl),
                    xsdt_of(firmware),
                    true,
                    out,
                    base,
                    view.xsdt,
                    len,
                )
            }
            &&& if firmware.rsdt_address == 0 {
                view.rsdt == 0
            } else {
                root_copied(
                    mem,
                    view.madt,
                    added_of(view.hvctl),
                    firmware.rsdt_address as u64,
                    false,
                    out,
                    base,
                    view.rsdt,
                    len,
                )
            }
        },
        None => false,
    }
}

} // verus!
