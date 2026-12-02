// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the x86-64 format, and its refinement: hardware's 4-level and 5-level paging walk
//! (hv-hwspec's `paging::walk`) through hv's tables finds what their view says.

use vstd::prelude::*;

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::{bit, mask};
use hv_hwspec::paging::{
    PagingMode, Rights, WalkResult, entry_rights, is_canonical, is_leaf, levels, reserved_bit_set,
    walk, walk_from,
};
use hv_hwspec::table::{entry_addr, table_index};

use super::spec::*;
use super::*;
use crate::format::{encodable, fits, page_size};
use crate::mem::TableMem;
use crate::table::PageTable;
use crate::table::spec::{agrees, walk_wf};

verus! {

/// Decoding hv's encoding of an entry gives the entry back.
pub(super) proof fn lemma_encoding(e: Entry<Attrs>, level: nat)
    requires
        fits(e, level),
        e matches Entry::Page { attrs, .. } ==> attrs.pat < 8,
    ensures
        interp(encoding(e, level), level) == e,
{
    match e {
        Entry::Absent => {
            assert(0u64 & 1 == 0) by (bit_vector);
        },
        Entry::Table { addr } => {
            let x = encoding(e, level);
            assert(x & 1 != 0 && x & 0x80 == 0 && x & 0x000f_ffff_ffff_f000 == addr) by (bit_vector)
                requires
                    x == addr | 0x27,
                    addr % 0x1000 == 0,
                    addr < 0x10_0000_0000_0000,
            ;
        },
        Entry::Page { addr, attrs } => {
            let pat = attrs.pat as u64;
            let w: u64 = if attrs.writable {
                0x2
            } else {
                0
            };
            let u: u64 = if attrs.user {
                0x4
            } else {
                0
            };
            let g: u64 = if attrs.global {
                0x100
            } else {
                0
            };
            let n: u64 = if attrs.no_execute {
                0x8000_0000_0000_0000
            } else {
                0
            };
            let x = encoding(e, level);
            assert(page_size(level) == 0x1000 || page_size(level) == 0x20_0000 || page_size(level)
                == 0x4000_0000);
            if level == 1 {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x000f_ffff_ffff_f000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x4 != 0) == (u == 0x4)
                    &&& (x & 0x100 != 0) == (g == 0x100)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 7) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x61 | w | u | ((pat & 3) << 3) | ((pat & 4) << 5) | g | n),
                        addr % 0x1000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        u == 0x4 || u == 0,
                        g == 0x100 || g == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            } else if level == 2 {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x80 != 0
                    &&& x & 0x000f_ffff_ffe0_0000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x4 != 0) == (u == 0x4)
                    &&& (x & 0x100 != 0) == (g == 0x100)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 12) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x61 | w | u | ((pat & 3) << 3) | (0x80 | ((pat & 4) << 10))
                            | g | n),
                        addr % 0x20_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        u == 0x4 || u == 0,
                        g == 0x100 || g == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            } else {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x80 != 0
                    &&& x & 0x000f_ffff_c000_0000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x4 != 0) == (u == 0x4)
                    &&& (x & 0x100 != 0) == (g == 0x100)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 12) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x61 | w | u | ((pat & 3) << 3) | (0x80 | ((pat & 4) << 10))
                            | g | n),
                        addr % 0x4000_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        u == 0x4 || u == 0,
                        g == 0x100 || g == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            }
        },
    }
}

/// hwspec's bit notation, evaluated where hv's entries need it.
proof fn lemma_hw_bits(e: u64)
    ensures
        bit(e, 0) == (e & 1 != 0),
        bit(e, 1) == (e & 0x2 != 0),
        bit(e, 2) == (e & 0x4 != 0),
        bit(e, 7) == (e & 0x80 != 0),
        bit(e, 63) == (e >> 63 != 0),
        mask(29, 13) == 0x3fff_e000u64,
        mask(20, 13) == 0x1f_e000u64,
{
    assert(e & (1u64 << 0u64) != 0 <==> e & 1 != 0) by (bit_vector);
    assert(e & (1u64 << 1u64) != 0 <==> e & 0x2 != 0) by (bit_vector);
    assert(e & (1u64 << 2u64) != 0 <==> e & 0x4 != 0) by (bit_vector);
    assert(e & (1u64 << 7u64) != 0 <==> e & 0x80 != 0) by (bit_vector);
    assert(e & (1u64 << 63u64) != 0 <==> e >> 63 != 0) by (bit_vector);
    assert((u64::MAX >> 34u64) & (u64::MAX << 13u64) == 0x3fff_e000u64) by (bit_vector);
    assert((u64::MAX >> 43u64) & (u64::MAX << 13u64) == 0x1f_e000u64) by (bit_vector);
}

/// hv's page flags are in bits 8:0, 12, and 63.
proof fn lemma_page_flags(attrs: Attrs, level: nat)
    requires
        attrs.pat < 8,
    ensures
        spec::page_flags(attrs, level) & !0x8000_0000_0000_11ffu64 == 0,
{
    let pat = attrs.pat as u64;
    let w: u64 = if attrs.writable {
        0x2
    } else {
        0
    };
    let u: u64 = if attrs.user {
        0x4
    } else {
        0
    };
    let g: u64 = if attrs.global {
        0x100
    } else {
        0
    };
    let n: u64 = if attrs.no_execute {
        0x8000_0000_0000_0000
    } else {
        0
    };
    let s: u64 = if level == 1 {
        (pat & 4) << 5
    } else {
        0x80 | ((pat & 4) << 10)
    };
    assert((0x61 | w | u | ((pat & 3) << 3) | s | g | n) & !0x8000_0000_0000_11ffu64 == 0)
        by (bit_vector)
        requires
            pat < 8,
            w == 0x2 || w == 0,
            u == 0x4 || u == 0,
            g == 0x100 || g == 0,
            n == 0x8000_0000_0000_0000 || n == 0,
            s == (pat & 4) << 5 || s == 0x80 | ((pat & 4) << 10),
    ;
}

/// An entry with an address below 2^`m`, aligned to `align` + 1, and flags in bits 8:0, 12, and
/// 63 sets none of bits 51:`m`, nor any of `align`'s bits above bit 12.
#[verifier::bit_vector]
proof fn lemma_no_reserved(addr: u64, flags: u64, m: u64, align: u64)
    requires
        flags & !0x8000_0000_0000_11ffu64 == 0,
        align == 0xfff || align == 0x1f_ffff || align == 0x3fff_ffff,
        addr & align == 0,
        addr < 1u64 << m,
        13 <= m <= 52,
    ensures
        (addr | flags) & ((u64::MAX >> 12u64) & (u64::MAX << m)) == 0,
        align == 0x1f_ffff ==> (addr | flags) & 0x1f_e000 == 0,
        align == 0x3fff_ffff ==> (addr | flags) & 0x3fff_e000 == 0,
{
}

/// Hardware reads entry `i` of the table at `table` at `table + 8 * i`.
proof fn lemma_entry_addr(table: u64, la: u64, level: nat)
    requires
        table % 0x1000 == 0,
        table < 0x10_0000_0000_0000,
    ensures
        entry_addr(table, la, level) == table | (table_index(la, level) << 3),
{
    hv_hwspec::bits::proofs::lemma_address_masks();
    assert(table & 0x000f_ffff_ffff_f000 == table) by (bit_vector)
        requires
            table % 0x1000 == 0,
            table < 0x10_0000_0000_0000,
    ;
}

/// What hardware reads in an entry of hv's at `level` (SDM Vol. 3A §5.5.4): the entry is present
/// unless it's absent, sets no reserved bit, maps a page exactly where the view does, and grants
/// the page's rights there, or every right where it references a table.
proof fn lemma_hw_entry(e: u64, level: nat, mode: PagingMode, max_leaf: nat, max_phys: u64)
    requires
        X64::wf(e, level),
        encodable::<X64>(interp(e, level), level),
        mode.nxe,
        13 <= mode.maxphyaddr <= 52,
        max_phys <= 1u64 << mode.maxphyaddr,
        max_leaf <= 2 || mode.page_1g,
        match interp(e, level) {
            Entry::Absent => true,
            Entry::Table { addr } => addr < max_phys,
            Entry::Page { addr, .. } => level <= max_leaf && addr + page_size(level) <= max_phys,
        },
    ensures
        bit(e, 0) == !(interp(e, level) is Absent),
        !(interp(e, level) is Absent) ==> !reserved_bit_set(mode, e, level) && is_leaf(e, level)
            == (interp(e, level) is Page),
        interp(e, level) matches Entry::Table { addr } ==> entry_rights(e) == Rights::unrestricted()
            && e & mask(51, 12) == addr,
        interp(e, level) matches Entry::Page { attrs, .. } ==> entry_rights(e) == rights(attrs),
{
    let m = mode.maxphyaddr;
    lemma_hw_bits(e);
    assert(mask(51, m) == (u64::MAX >> 12u64) & (u64::MAX << m));
    hv_hwspec::bits::proofs::lemma_address_masks();
    match interp(e, level) {
        Entry::Absent => {},
        Entry::Table { addr } => {
            assert(0x27u64 & !0x8000_0000_0000_11ffu64 == 0) by (bit_vector);
            assert(addr & 0xfff == 0) by (bit_vector)
                requires
                    addr % 0x1000 == 0,
            ;
            lemma_no_reserved(addr, 0x27, m, 0xfff);
            assert(e & 0x80 == 0 && e & 0x2 != 0 && e & 0x4 != 0 && e >> 63 == 0) by (bit_vector)
                requires
                    e == addr | 0x27,
                    addr % 0x1000 == 0,
                    addr < 0x10_0000_0000_0000,
            ;
        },
        Entry::Page { addr, attrs } => {
            lemma_page_flags(attrs, level);
            let align: u64 = if level == 1 {
                0xfff
            } else if level == 2 {
                0x1f_ffff
            } else {
                0x3fff_ffff
            };
            assert(addr & align == 0) by (bit_vector)
                requires
                    (align == 0xfff && addr % 0x1000 == 0) || (align == 0x1f_ffff && addr
                        % 0x20_0000 == 0) || (align == 0x3fff_ffff && addr % 0x4000_0000 == 0),
            ;
            lemma_no_reserved(addr, spec::page_flags(attrs, level), m, align);
        },
    }
}

/// Hardware's walk of `la` from a table of hv's at `level`, whose walk reads only well-formed
/// entries, finds what the view's walk finds.
pub proof fn lemma_walk_from(
    pm: PhysMem,
    mode: PagingMode,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    la: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<X64>(mem, table, level, la, max_leaf, max_phys),
        agrees(pm, mem),
        level <= 5,
        mode.nxe,
        13 <= mode.maxphyaddr <= 52,
        max_phys <= 1u64 << mode.maxphyaddr,
        max_leaf <= 2 || mode.page_1g,
    ensures
        walk_from(pm, mode, la, level, table, Rights::unrestricted()) == walk_result(
            crate::table::spec::walk::<X64>(mem, table, level, la),
        ),
    decreases level,
{
    let i = table_index(la, level);
    let e = mem[table][i as int];
    let m = mode.maxphyaddr;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    crate::table::proofs::lemma_index(la, level);
    lemma_entry_addr(table, la, level);
    assert(pm(entry_addr(table, la, level)) == e);
    if let Entry::Table { addr } = interp(e, level) {
        assert(walk_wf::<X64>(mem, addr, (level - 1) as nat, la, max_leaf, max_phys));
        assert(addr < max_phys);
        lemma_walk_from(pm, mode, mem, addr, (level - 1) as nat, la, max_leaf, max_phys);
    }
    lemma_hw_entry(e, level, mode, max_leaf, max_phys);
}

/// Hardware translates every address through hv's tables of format `X64` as their view says (SDM
/// Vol. 3A §5.5): it finds the page that the view maps at a canonical address, with its rights,
/// memory type, and global flag.
pub proof fn lemma_walk<M: TableMem>(t: &PageTable<X64, M>, pm: PhysMem, mode: PagingMode, la: u64)
    requires
        t.wf(),
        agrees(pm, t.contents()),
        t.spec_levels() as nat == levels(mode),
        mode.nxe,
        13 <= mode.maxphyaddr <= 52,
        t.spec_max_phys() <= 1u64 << mode.maxphyaddr,
        t.spec_max_leaf() <= 2 || mode.page_1g,
    ensures
        walk(pm, mode, t.spec_root(), la) == if is_canonical(mode, la) {
            walk_result(t@(la))
        } else {
            WalkResult::NonCanonical
        },
{
    t.lemma_walk_wf(la);
    lemma_walk_from(
        pm,
        mode,
        t.contents(),
        t.spec_root(),
        t.spec_levels() as nat,
        la,
        t.spec_max_leaf() as nat,
        t.spec_max_phys(),
    );
}

} // verus!
