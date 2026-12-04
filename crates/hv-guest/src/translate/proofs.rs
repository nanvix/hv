// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about translation within a 4-KByte page.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::*;
use hv_hwspec::linear::{self, PagingKind};
use hv_hwspec::pae::{self, PaeMode};
use hv_hwspec::paging::{self, PagingMode, Rights};
use hv_hwspec::paging32::{entry32, pde_addr, pte_addr};
use hv_hwspec::table::*;
use vstd::prelude::*;

use super::spec::linear_reads;
use crate::table::proofs::{
    lemma_reads_aligned, lemma_reads_grow, lemma_walk_from_set, walk_from_set,
};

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

/// The words that translating `la` reads: at most 5, one per level of the walk.
pub(crate) open spec fn linear_set(
    mem: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    la: u64,
) -> Set<u64> {
    match linear::paging_kind(regs) {
        PagingKind::Off => Set::empty(),
        PagingKind::Bits32 => {
            let pde = entry32(mem, pde_addr(regs.cr3, la));
            Set::empty().insert(pde_addr(regs.cr3, la) & !7u64).insert(pte_addr(pde, la) & !7u64)
        },
        PagingKind::Pae => {
            let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            let pdpte = regs.pdptes[bits(la, 31, 30) as int];
            walk_from_set(mem, pae::proofs::reserved(mode), la, 2, pdpte & mask(51, 12))
        },
        _ => {
            let mode = linear::paging_mode(features, regs);
            walk_from_set(mem, paging::proofs::reserved(mode), la, paging::levels(mode), regs.cr3)
        },
    }
}

/// Translating `la` reads at most 5 words: those of `linear_set`.
pub(crate) proof fn lemma_linear_set(
    mem: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    la: u64,
)
    ensures
        linear_set(mem, features, regs, la).len() <= 5,
        forall|gpa: u64| #[trigger]
            linear_reads(mem, features, regs, la, gpa) ==> linear_set(
                mem,
                features,
                regs,
                la,
            ).contains(gpa),
{
    broadcast use vstd::set::lemma_set_empty_len;

    match linear::paging_kind(regs) {
        PagingKind::Off => {},
        PagingKind::Bits32 => {
            let pde = entry32(mem, pde_addr(regs.cr3, la));
            let first = Set::<u64>::empty().insert(pde_addr(regs.cr3, la) & !7u64);
            vstd::set::lemma_set_insert_len(Set::<u64>::empty(), pde_addr(regs.cr3, la) & !7u64);
            vstd::set::lemma_set_insert_len(first, pte_addr(pde, la) & !7u64);
        },
        PagingKind::Pae => {
            let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            let pdpte = regs.pdptes[bits(la, 31, 30) as int];
            lemma_walk_from_set(mem, pae::proofs::reserved(mode), la, 2, pdpte & mask(51, 12));
        },
        _ => {
            let mode = linear::paging_mode(features, regs);
            lemma_walk_from_set(
                mem,
                paging::proofs::reserved(mode),
                la,
                paging::levels(mode),
                regs.cr3,
            );
        },
    }
}

/// Every word that translating `la` reads is 8-byte aligned.
pub(crate) proof fn lemma_linear_reads_aligned(
    mem: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    la: u64,
    gpa: u64,
)
    requires
        linear_reads(mem, features, regs, la, gpa),
    ensures
        gpa & 7 == 0,
{
    match linear::paging_kind(regs) {
        PagingKind::Off => {},
        PagingKind::Bits32 => {
            let pde = entry32(mem, pde_addr(regs.cr3, la));
            let (a, b) = (pde_addr(regs.cr3, la), pte_addr(pde, la));
            assert((a & !7u64) & 7 == 0) by (bit_vector);
            assert((b & !7u64) & 7 == 0) by (bit_vector);
        },
        PagingKind::Pae => {
            let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            let pdpte = regs.pdptes[bits(la, 31, 30) as int];
            lemma_reads_aligned(mem, pae::proofs::reserved(mode), la, 2, pdpte & mask(51, 12), gpa);
        },
        _ => {
            let mode = linear::paging_mode(features, regs);
            lemma_reads_aligned(
                mem,
                paging::proofs::reserved(mode),
                la,
                paging::levels(mode),
                regs.cr3,
                gpa,
            );
        },
    }
}

/// A walk that read the word at `x` as 0 stopped there. So where `x` then holds anything, and
/// every other word is as it was, translating `la` still reads every word that it read.
pub(crate) proof fn lemma_linear_reads_grow(
    m1: PhysMem,
    m2: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    la: u64,
    x: u64,
    gpa: u64,
)
    requires
        linear_reads(m1, features, regs, la, gpa),
        m1(x) == 0,
        forall|a: u64| a != x ==> #[trigger] m2(a) == m1(a),
    ensures
        linear_reads(m2, features, regs, la, gpa),
{
    match linear::paging_kind(regs) {
        PagingKind::Off => {},
        PagingKind::Bits32 => {
            let a = pde_addr(regs.cr3, la);
            let w = a & !7u64;
            if gpa != w {
                // The walk went on to the PTE, past a present PDE, so the PDE's word isn't 0.
                if w == x {
                    assert(0u64 >> 32u64 == 0u64) by (bit_vector);
                    assert(0u64 & 0xffff_ffffu64 == 0u64) by (bit_vector);
                    assert(0u64 & (1u64 << 0u64) == 0u64) by (bit_vector);
                }
                assert(m2(w) == m1(w));
                assert(entry32(m2, a) == entry32(m1, a));
            }
        },
        PagingKind::Pae => {
            let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            let pdpte = regs.pdptes[bits(la, 31, 30) as int];
            lemma_reads_grow(
                m1,
                m2,
                pae::proofs::reserved(mode),
                la,
                2,
                pdpte & mask(51, 12),
                x,
                gpa,
            );
        },
        _ => {
            let mode = linear::paging_mode(features, regs);
            lemma_reads_grow(
                m1,
                m2,
                paging::proofs::reserved(mode),
                la,
                paging::levels(mode),
                regs.cr3,
                x,
                gpa,
            );
        },
    }
}

} // verus!
