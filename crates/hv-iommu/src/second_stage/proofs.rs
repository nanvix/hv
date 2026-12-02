// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the format's encoding, and what the hardware makes of the entries hv writes.

use hv_hwspec::addr::Perms;
use hv_hwspec::bits::proofs::lemma_address_masks;
use hv_hwspec::bits::*;
use hv_hwspec::vtd::{VtdCaps, ss_entry_perms, ss_is_leaf, ss_present, ss_reserved_bit_set};
use hv_paging::format::{Entry, MAX_PHYS, page_size};
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

/// The bits that the format tests, as `decode` tests them.
pub proof fn lemma_entry_bits(entry: u64)
    ensures
        bit(entry, 0) == (entry & 1 != 0),
        bit(entry, 1) == (entry & 2 != 0),
        bit(entry, 7) == (entry & 0x80 != 0),
        mask(51, 12) == 0x000f_ffff_ffff_f000u64,
{
    lemma_address_masks();
    assert(entry & (1u64 << 0u64) != 0 <==> entry & 1 != 0) by (bit_vector);
    assert(entry & (1u64 << 1u64) != 0 <==> entry & 2 != 0) by (bit_vector);
    assert(entry & (1u64 << 7u64) != 0 <==> entry & 0x80 != 0) by (bit_vector);
}

/// An entry that references the table at `addr`, a 4-KByte-aligned address below 2^52.
pub proof fn lemma_encode_table(addr: u64, level: nat)
    requires
        2 <= level <= 5,
        addr % 0x1000 == 0,
        addr < MAX_PHYS,
    ensures
        interp(addr | 3, level) == (Entry::<Rights>::Table { addr }),
        wf(addr | 3, level),
{
    lemma_entry_bits(addr | 3);
    assert({
        &&& (addr | 3) & 3 == 3
        &&& (addr | 3) & 0x80 == 0
        &&& (addr | 3) & 0x000f_ffff_ffff_f000u64 == addr
        &&& (addr | 3) & !0x000f_ffff_ffff_f003u64 == 0
    }) by (bit_vector)
        requires
            addr % 0x1000 == 0,
            addr < 0x10_0000_0000_0000,
    ;
}

/// An entry at `level` that maps the page at `addr`, aligned to the page size and below 2^52,
/// with PS above level 1 and the rights in bits 0 (`read`) and 1 (`write`), at least one of
/// them set.
pub proof fn lemma_encode_page(addr: u64, level: nat, ps: u64, read: u64, write: u64)
    requires
        1 <= level <= 3,
        addr as nat % page_size(level) == 0,
        addr < MAX_PHYS,
        ps == if level == 1 {
            0u64
        } else {
            0x80u64
        },
        read == 0 || read == 1,
        write == 0 || write == 2,
        read != 0 || write != 0,
    ensures
        ({
            let entry = addr | ps | read | write;
            &&& interp(entry, level) == (Entry::Page {
                addr,
                attrs: Rights { read: read != 0, write: write != 0 },
            })
            &&& wf(entry, level)
        }),
{
    let entry = addr | ps | read | write;
    lemma_entry_bits(entry);
    lemma_address_masks();
    assert({
        &&& entry & 3 != 0
        &&& (entry & 1 != 0) == (read != 0)
        &&& (entry & 2 != 0) == (write != 0)
        &&& (entry & 0x80 != 0) == (ps != 0)
    }) by (bit_vector)
        requires
            entry == addr | ps | read | write,
            addr % 0x1000 == 0,
            ps == 0 || ps == 0x80,
            read == 0 || read == 1,
            write == 0 || write == 2,
            read != 0 || write != 0,
    ;
    if level == 1 {
        assert(entry & 0x000f_ffff_ffff_f000u64 == addr && entry & !0x000f_ffff_ffff_f003u64 == 0)
            by (bit_vector)
            requires
                entry == addr | ps | read | write,
                addr % 0x1000 == 0,
                addr < 0x10_0000_0000_0000,
                ps == 0,
                read == 0 || read == 1,
                write == 0 || write == 2,
        ;
    } else if level == 2 {
        assert(entry & 0x000f_ffff_ffe0_0000u64 == addr && entry & !0x000f_ffff_ffe0_0083u64 == 0)
            by (bit_vector)
            requires
                entry == addr | ps | read | write,
                addr % 0x20_0000 == 0,
                addr < 0x10_0000_0000_0000,
                ps == 0x80,
                read == 0 || read == 1,
                write == 0 || write == 2,
        ;
    } else {
        assert(entry & 0x000f_ffff_c000_0000u64 == addr && entry & !0x000f_ffff_c000_0083u64 == 0)
            by (bit_vector)
            requires
                entry == addr | ps | read | write,
                addr % 0x4000_0000 == 0,
                addr < 0x10_0000_0000_0000,
                ps == 0x80,
                read == 0 || read == 1,
                write == 0 || write == 2,
        ;
    }
}

/// What a unit makes of an entry that hv writes, whose address is below 2^HAW and whose page
/// size, if it maps a page, the unit supports: it sets no reserved bit, and it grants what
/// `interp` says, both rights for a table (§3.7, Tables 41 to 47).
pub proof fn lemma_hardware_reads(caps: VtdCaps, entry: u64, level: nat)
    requires
        1 <= level <= 4,
        wf(entry, level),
        ss_present(entry),
        12 <= caps.haw <= 52,
        entry >> caps.haw == 0,
        ss_is_leaf(entry, level) && level == 2 ==> caps.page_2m,
        ss_is_leaf(entry, level) && level == 3 ==> caps.page_1g,
    ensures
        !ss_reserved_bit_set(caps, entry, level),
        ss_entry_perms(entry) == match interp(entry, level) {
            Entry::Page { attrs, .. } => Perms {
                read: attrs.read,
                write: attrs.write,
                execute: false,
            },
            _ => Perms { read: true, write: true, execute: false },
        },
{
    let haw = caps.haw;
    lemma_entry_bits(entry);
    assert(mask(29, 12) == (u64::MAX >> 34u64) & (u64::MAX << 12u64));
    assert(mask(20, 12) == (u64::MAX >> 43u64) & (u64::MAX << 12u64));
    if haw < 52 {
        assert(mask(51, haw) == (u64::MAX >> 12u64) & (u64::MAX << haw));
        assert(entry & ((u64::MAX >> 12u64) & (u64::MAX << haw)) == 0) by (bit_vector)
            requires
                12 <= haw < 52,
                entry >> haw == 0,
        ;
    }
    let bits = if !ss_is_leaf(entry, level) {
        table_bits()
    } else {
        page_bits(level)
    };
    assert(entry & !bits == 0);
    assert(entry & (1u64 << 62u64) == 0 && entry & (1u64 << 11u64) == 0) by (bit_vector)
        requires
            entry & !bits == 0,
            bits == 0x000f_ffff_ffff_f003u64 || bits == 0x000f_ffff_ffe0_0083u64 || bits
                == 0x000f_ffff_c000_0083u64,
    ;
    if !ss_is_leaf(entry, level) {
        assert(entry & 0x80 == 0 && entry & 1 != 0 && entry & 2 != 0) by (bit_vector)
            requires
                entry & !0x000f_ffff_ffff_f003u64 == 0,
                entry & 3 == 3,
        ;
    } else if level == 3 {
        assert(entry & ((u64::MAX >> 34u64) & (u64::MAX << 12u64)) == 0) by (bit_vector)
            requires
                entry & !0x000f_ffff_c000_0083u64 == 0,
        ;
    } else if level == 2 {
        assert(entry & ((u64::MAX >> 43u64) & (u64::MAX << 12u64)) == 0) by (bit_vector)
            requires
                entry & !0x000f_ffff_ffe0_0083u64 == 0,
        ;
    }
}

} // verus!
