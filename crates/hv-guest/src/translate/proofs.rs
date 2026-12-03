// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about translation within a 4-KByte page.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::*;
use hv_hwspec::linear::{self, PagingKind};
use hv_hwspec::pae::{self, PaeMode};
use hv_hwspec::paging::{self, PagingMode, Rights};
use hv_hwspec::table::*;
use vstd::prelude::*;

verus! {

/// Addresses in the same 4-KByte page agree on their bits from bit 12 up.
proof fn lemma_high_bits(la: u64, la2: u64, s: u64)
    requires
        la >> 12 == la2 >> 12,
        12 <= s < 64,
    ensures
        la >> s == la2 >> s,
{
    assert(la >> s == la2 >> s) by (bit_vector)
        requires
            la >> 12 == la2 >> 12,
            12 <= s < 64,
    ;
}

/// Addresses in the same 4-KByte page select the same entry in a table at any level.
proof fn lemma_entry_addr(table: u64, la: u64, la2: u64, level: nat)
    requires
        la >> 12 == la2 >> 12,
        1 <= level <= 5,
    ensures
        entry_addr(table, la, level) == entry_addr(table, la2, level),
{
    lemma_high_bits(la, la2, level_shift(level));
}

/// Addresses in the same 4-KByte page translate alike through 4-level and 5-level tables.
proof fn lemma_walk_from(
    mem: PhysMem,
    mode: PagingMode,
    la: u64,
    la2: u64,
    level: nat,
    table: u64,
    rights: Rights,
)
    requires
        la >> 12 == la2 >> 12,
        level <= 5,
    ensures
        paging::walk_from(mem, mode, la, level, table, rights) == paging::walk_from(
            mem,
            mode,
            la2,
            level,
            table,
            rights,
        ),
    decreases level,
{
    if level > 0 {
        lemma_entry_addr(table, la, la2, level);
        let entry = mem(entry_addr(table, la, level));
        let rights = rights.and(paging::entry_rights(entry));
        lemma_walk_from(mem, mode, la, la2, (level - 1) as nat, entry & mask(51, 12), rights);
    }
}

/// Addresses in the same 4-KByte page translate alike through PAE tables.
proof fn lemma_pae_walk_from(
    mem: PhysMem,
    mode: PaeMode,
    la: u64,
    la2: u64,
    level: nat,
    table: u64,
    rights: Rights,
)
    requires
        la >> 12 == la2 >> 12,
        level <= 5,
    ensures
        pae::pae_walk_from(mem, mode, la, level, table, rights) == pae::pae_walk_from(
            mem,
            mode,
            la2,
            level,
            table,
            rights,
        ),
    decreases level,
{
    if level > 0 {
        lemma_entry_addr(table, la, la2, level);
        let entry = mem(entry_addr(table, la, level));
        let rights = rights.and(paging::entry_rights(entry));
        lemma_pae_walk_from(mem, mode, la, la2, (level - 1) as nat, entry & mask(51, 12), rights);
    }
}

/// With paging on, addresses in the same 4-KByte page translate alike.
pub(crate) proof fn lemma_same_page(
    mem: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    la: u64,
    la2: u64,
)
    requires
        la >> 12 == la2 >> 12,
        !(linear::paging_kind(regs) is Off),
    ensures
        linear::translate(mem, features, regs, la) == linear::translate(mem, features, regs, la2),
{
    lemma_high_bits(la, la2, 47);
    lemma_high_bits(la, la2, 56);
    assert(mask(31, 22) == (u64::MAX >> 32u64) & (u64::MAX << 22u64));
    assert(mask(21, 12) == (u64::MAX >> 42u64) & (u64::MAX << 12u64));
    assert(mask(31, 30) == (u64::MAX >> 32u64) & (u64::MAX << 30u64));
    assert(bits(la, 31, 22) == bits(la2, 31, 22) && bits(la, 21, 12) == bits(la2, 21, 12) && bits(
        la,
        31,
        30,
    ) == bits(la2, 31, 30)) by {
        assert((la & ((u64::MAX >> 32u64) & (u64::MAX << 22u64))) >> 22u64 == (la2 & ((u64::MAX
            >> 32u64) & (u64::MAX << 22u64))) >> 22u64 && (la & ((u64::MAX >> 42u64) & (u64::MAX
            << 12u64))) >> 12u64 == (la2 & ((u64::MAX >> 42u64) & (u64::MAX << 12u64))) >> 12u64
            && (la & ((u64::MAX >> 32u64) & (u64::MAX << 30u64))) >> 30u64 == (la2 & ((u64::MAX
            >> 32u64) & (u64::MAX << 30u64))) >> 30u64) by (bit_vector)
            requires
                la >> 12 == la2 >> 12,
        ;
    }
    let mode = linear::paging_mode(features, regs);
    match linear::paging_kind(regs) {
        PagingKind::Pae => {
            let pae_mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            let pdpte = regs.pdptes[bits(la, 31, 30) as int];
            let rights = Rights::unrestricted();
            lemma_pae_walk_from(mem, pae_mode, la, la2, 2, pdpte & mask(51, 12), rights);
        },
        PagingKind::Level4 | PagingKind::Level5 => {
            lemma_walk_from(
                mem,
                mode,
                la,
                la2,
                paging::levels(mode),
                regs.cr3,
                Rights::unrestricted(),
            );
        },
        _ => {},
    }
}

} // verus!
