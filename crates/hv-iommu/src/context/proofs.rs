// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: hv's entries are valid, and its tables send every requester to its context entry.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::proofs::lemma_address_masks;
use hv_hwspec::bits::*;
use hv_hwspec::vtd::{self, VtdCaps};
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

/// Entry `index` of a table of 16-byte entries at `table`, a 4-KByte-aligned address below
/// 2^52, and the entry's high half. The low bits of `table` select nothing.
proof fn lemma_entry16(table: u64, index: u64)
    requires
        table & 0xfff == 0,
        table < 0x10_0000_0000_0000,
        index < 256,
    ensures
        vtd::entry16_addr(table, index) == (table + 16 * index) as u64,
        vtd::entry16_addr(table | 1, index) == (table + 16 * index) as u64,
        (vtd::entry16_addr(table, index) + 8) as u64 == (table + 16 * index + 8) as u64,
{
    lemma_address_masks();
    assert((table & 0x000f_ffff_ffff_f000u64) | ((index & 0xff) << 4u64) == (table + 16
        * index) as u64) by (bit_vector)
        requires
            table & 0xfff == 0,
            table < 0x10_0000_0000_0000,
            index < 256,
    ;
    assert(((table | 1) & 0x000f_ffff_ffff_f000u64) | ((index & 0xff) << 4u64) == (table + 16
        * index) as u64) by (bit_vector)
        requires
            table & 0xfff == 0,
            table < 0x10_0000_0000_0000,
            index < 256,
    ;
}

/// An address that sets no bit at or above HAW is below 2^52.
proof fn lemma_below_haw(addr: u64, haw: u64)
    requires
        1 <= haw <= 52,
        addr >> haw == 0,
    ensures
        addr < 0x10_0000_0000_0000,
        (addr | 1) >> haw == 0,
{
    assert(addr < 0x10_0000_0000_0000 && (addr | 1) >> haw == 0) by (bit_vector)
        requires
            1 <= haw <= 52,
            addr >> haw == 0,
    ;
}

/// The root entry for a context table below 2^HAW is valid, and points to that table.
pub proof fn lemma_root_entry_valid(caps: VtdCaps, ct: u64)
    requires
        ct & 0xfff == 0,
        1 <= caps.haw <= 52,
        ct >> caps.haw == 0,
    ensures
        vtd::root_entry_valid(caps, spec_root_entry(ct).lo, spec_root_entry(ct).hi),
{
    lemma_below_haw(ct, caps.haw);
    assert(mask(11, 1) == (u64::MAX >> 52u64) & (u64::MAX << 1u64));
    assert((ct | 1) & ((u64::MAX >> 52u64) & (u64::MAX << 1u64)) == 0 && (ct | 1) & (1u64 << 0u64)
        != 0) by (bit_vector)
        requires
            ct & 0xfff == 0,
    ;
}

/// The context entry for a second-stage table below 2^HAW, in a domain whose ID fits every
/// unit, is valid for a unit with 4-level tables, and says what hv means.
pub proof fn lemma_context_entry_valid(caps: VtdCaps, slptp: u64, did: u64)
    requires
        slptp & 0xfff == 0,
        1 <= caps.haw <= 52,
        slptp >> caps.haw == 0,
        did < 16,
        bit(caps.sagaw, AW_4_LEVEL),
    ensures
        ({
            let ctx = as_context(spec_context_entry(slptp, did));
            &&& vtd::context_entry_valid(caps, ctx)
            &&& vtd::context_tt(ctx) == 0
            &&& vtd::context_aw(ctx) == AW_4_LEVEL
            &&& vtd::context_did(ctx) == did
        }),
{
    lemma_below_haw(slptp, caps.haw);
    assert(mask(11, 4) == (u64::MAX >> 52u64) & (u64::MAX << 4u64));
    assert(mask(3, 2) == (u64::MAX >> 60u64) & (u64::MAX << 2u64));
    assert(mask(2, 0) == (u64::MAX >> 61u64) & (u64::MAX << 0u64));
    assert(mask(23, 8) == (u64::MAX >> 40u64) & (u64::MAX << 8u64));
    assert(mask(63, 24) == (u64::MAX >> 0u64) & (u64::MAX << 24u64));
    assert({
        &&& (slptp | 1) & (1u64 << 0u64) != 0
        &&& (slptp | 1) & ((u64::MAX >> 52u64) & (u64::MAX << 4u64)) == 0
        &&& ((slptp | 1) & ((u64::MAX >> 60u64) & (u64::MAX << 2u64))) >> 2u64 == 0
    }) by (bit_vector)
        requires
            slptp & 0xfff == 0,
    ;
    let hi = (did << 8u64) | AW_4_LEVEL;
    assert({
        &&& (hi & ((u64::MAX >> 61u64) & (u64::MAX << 0u64))) >> 0u64 == 2
        &&& (hi & ((u64::MAX >> 40u64) & (u64::MAX << 8u64))) >> 8u64 == did
        &&& hi & ((u64::MAX >> 0u64) & (u64::MAX << 24u64)) == 0
        &&& hi & (1u64 << 7u64) == 0
    }) by (bit_vector)
        requires
            hi == (did << 8u64) | 2,
            did < 16,
    ;
    let width = 4 + 2 * caps.nd;
    if width < 16 {
        let lo = (8 + width) as u64;
        assert(mask(23, lo) == (u64::MAX >> 40u64) & (u64::MAX << lo));
        assert(hi & ((u64::MAX >> 40u64) & (u64::MAX << lo)) == 0) by (bit_vector)
            requires
                hi == (did << 8u64) | 2,
                did < 16,
                12 <= lo <= 23,
        ;
    }
}

/// Every requester that a unit translates with its root table at `rta` uses hv's context entry
/// for the second-stage table at `slptp` and domain `did`, when `mem` holds hv's tables: 256 root
/// entries for the context table at `ct`, and 256 copies of the context entry there.
pub proof fn lemma_every_requester(
    mem: PhysMem,
    caps: VtdCaps,
    rta: u64,
    ct: u64,
    slptp: u64,
    did: u64,
    source_id: u16,
)
    requires
        rta & 0xfff == 0,
        ct & 0xfff == 0,
        slptp & 0xfff == 0,
        1 <= caps.haw <= 52,
        rta >> caps.haw == 0,
        ct >> caps.haw == 0,
        slptp >> caps.haw == 0,
        did < 16,
        bit(caps.sagaw, AW_4_LEVEL),
        copies(mem, rta, spec_root_entry(ct)),
        copies(mem, ct, spec_context_entry(slptp, did)),
    ensures
        vtd::context_entry(mem, caps, rta, source_id) == Some(
            as_context(spec_context_entry(slptp, did)),
        ),
{
    lemma_below_haw(rta, caps.haw);
    lemma_below_haw(ct, caps.haw);
    lemma_root_entry_valid(caps, ct);
    lemma_context_entry_valid(caps, slptp, did);
    assert(source_id >> 8u16 < 256 && source_id & 0xff < 256) by (bit_vector);
    let bus = (source_id >> 8) as u64;
    let devfn = (source_id & 0xff) as u64;
    lemma_entry16(rta, bus);
    lemma_entry16(ct, devfn);
    assert(mem((rta + 16 * bus) as u64) == spec_root_entry(ct).lo);
    assert(mem((ct + 16 * devfn) as u64) == spec_context_entry(slptp, did).lo);
}

} // verus!
