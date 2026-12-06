// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the bits that `decode` tests, and the entries that `encode` writes, in `interp`'s and
//! `wf`'s terms.

use hv_hwspec::bits::proofs::lemma_address_masks;
use hv_hwspec::bits::*;
use hv_paging::format::{Entry, MAX_PHYS, page_size};
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

/// The masks of the fields that the format reads.
pub proof fn lemma_masks()
    ensures
        mask(11, 9) == 0xe00u64,
        mask(51, 12) == 0x000f_ffff_ffff_f000u64,
        mask(51, 21) == 0x000f_ffff_ffe0_0000u64,
        mask(51, 30) == 0x000f_ffff_c000_0000u64,
{
    lemma_address_masks();
    assert(mask(11, 9) == (u64::MAX >> 52u64) & (u64::MAX << 9u64));
    assert((u64::MAX >> 52u64) & (u64::MAX << 9u64) == 0xe00u64) by (bit_vector);
}

/// The bits that the format tests, as `decode` tests them.
pub proof fn lemma_entry_bits(entry: u64)
    ensures
        bit(entry, 0) == (entry & 1 != 0),
        (bits(entry, 11, 9) == 0) == (entry & 0xe00 == 0),
        bit(entry, 61) == (entry & IR != 0),
        bit(entry, 62) == (entry & IW != 0),
        mask(51, 12) == 0x000f_ffff_ffff_f000u64,
{
    lemma_masks();
    assert(entry & (1u64 << 0u64) != 0 <==> entry & 1 != 0) by (bit_vector);
    assert((entry & 0xe00u64) >> 9u64 == 0 <==> entry & 0xe00u64 == 0) by (bit_vector);
    assert(entry & (1u64 << 61u64) != 0 <==> entry & 0x2000_0000_0000_0000u64 != 0) by (bit_vector);
    assert(entry & (1u64 << 62u64) != 0 <==> entry & 0x4000_0000_0000_0000u64 != 0) by (bit_vector);
}

/// The absent entry, zero, at `level`.
pub proof fn lemma_encode_absent(level: nat)
    ensures
        interp(0, level) == Entry::<Rights>::Absent,
        wf(0, level),
{
    assert(0u64 & (1u64 << 0u64) == 0) by (bit_vector);
}

/// An entry at `level` that references the table at `addr`, a 4-KByte-aligned address below 2^52:
/// PR, Next Level `level - 1`, IR, and IW.
pub proof fn lemma_encode_table(addr: u64, level: u64)
    requires
        2 <= level <= 5,
        addr % 0x1000 == 0,
        addr < MAX_PHYS,
    ensures
        interp(addr | (((level - 1) as u64) << 9u64) | IR | IW | 1, level as nat) == (Entry::<
            Rights,
        >::Table { addr }),
        wf(addr | (((level - 1) as u64) << 9u64) | IR | IW | 1, level as nat),
{
    let n = (level - 1) as u64;
    let e = addr | (n << 9u64) | IR | IW | 1;
    lemma_masks();
    lemma_entry_bits(e);
    assert({
        &&& e & 1 != 0
        &&& (e & 0xe00u64) >> 9u64 == n
        &&& e & 0x000f_ffff_ffff_f000u64 == addr
        &&& e & !0x600f_ffff_ffff_fe01u64 == 0
        &&& e & 0x2000_0000_0000_0000u64 != 0
        &&& e & 0x4000_0000_0000_0000u64 != 0
    }) by (bit_vector)
        requires
            e == addr | (n << 9u64) | 0x2000_0000_0000_0000u64 | 0x4000_0000_0000_0000u64 | 1u64,
            addr % 0x1000 == 0,
            addr < 0x10_0000_0000_0000,
            1 <= n <= 4,
    ;
}

/// An entry at `level` that maps the page at `addr`, aligned to the page size and below 2^52, with
/// IR in `read` and IW in `write`, at least one of them set: PR and Next Level 0.
pub proof fn lemma_encode_page(addr: u64, level: u64, read: u64, write: u64)
    requires
        1 <= level <= 3,
        addr as nat % page_size(level as nat) == 0,
        addr < MAX_PHYS,
        read == 0 || read == IR,
        write == 0 || write == IW,
        read != 0 || write != 0,
    ensures
        ({
            let entry = addr | read | write | 1;
            &&& interp(entry, level as nat) == (Entry::Page {
                addr,
                attrs: Rights { read: read != 0, write: write != 0 },
            })
            &&& wf(entry, level as nat)
        }),
{
    let entry = addr | read | write | 1;
    lemma_masks();
    lemma_entry_bits(entry);
    let (ir, iw) = (0x2000_0000_0000_0000u64, 0x4000_0000_0000_0000u64);
    if level == 1 {
        assert({
            &&& entry & 1 != 0 && entry & 0xe00 == 0
            &&& (entry & ir != 0) == (read != 0) && (entry & iw != 0) == (write != 0)
            &&& entry & 0x000f_ffff_ffff_f000u64 == addr && entry & !0x600f_ffff_ffff_f001u64 == 0
        }) by (bit_vector)
            requires
                entry == addr | read | write | 1,
                addr % 0x1000 == 0,
                addr < 0x10_0000_0000_0000,
                ir == 0x2000_0000_0000_0000u64 && iw == 0x4000_0000_0000_0000u64,
                read == 0 || read == ir,
                write == 0 || write == iw,
        ;
    } else if level == 2 {
        assert({
            &&& entry & 1 != 0 && entry & 0xe00 == 0
            &&& (entry & ir != 0) == (read != 0) && (entry & iw != 0) == (write != 0)
            &&& entry & 0x000f_ffff_ffe0_0000u64 == addr && entry & !0x600f_ffff_ffe0_0001u64 == 0
        }) by (bit_vector)
            requires
                entry == addr | read | write | 1,
                addr % 0x20_0000 == 0,
                addr < 0x10_0000_0000_0000,
                ir == 0x2000_0000_0000_0000u64 && iw == 0x4000_0000_0000_0000u64,
                read == 0 || read == ir,
                write == 0 || write == iw,
        ;
    } else {
        assert({
            &&& entry & 1 != 0 && entry & 0xe00 == 0
            &&& (entry & ir != 0) == (read != 0) && (entry & iw != 0) == (write != 0)
            &&& entry & 0x000f_ffff_c000_0000u64 == addr && entry & !0x600f_ffff_c000_0001u64 == 0
        }) by (bit_vector)
            requires
                entry == addr | read | write | 1,
                addr % 0x4000_0000 == 0,
                addr < 0x10_0000_0000_0000,
                ir == 0x2000_0000_0000_0000u64 && iw == 0x4000_0000_0000_0000u64,
                read == 0 || read == ir,
                write == 0 || write == iw,
        ;
    }
}

} // verus!
