// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the EPT format, and its refinement: hardware's 4-level EPT walk (hv-hwspec's
//! `ept::ept_walk`) through hv's tables finds what their view says. The last lemmas say the same of
//! any memory of hv's tables whose walks read only well-formed entries, as each memory that a
//! change goes through is, and of the walks that reach the mappings that a processor caches.

use vstd::prelude::*;

use hv_hwspec::addr::{PageSize, Perms, PhysAddr, PhysMem};
use hv_hwspec::bits::{bit, bits, mask};
use hv_hwspec::ept::{
    EptCaps, EptResult, EptTranslation, ept_entry_perms, ept_is_leaf, ept_levels,
    ept_misconfigured, ept_phys_addr, ept_present, ept_walk, ept_walk_from, eptrta,
};
use hv_hwspec::table::{entry_addr, level_shift, table_index};
use hv_hwspec::tlb::proofs::{lemma_prefix_above, lemma_reaches};
use hv_hwspec::tlb::{GuestPhysCached, ept_walk_reaches};

use super::cache::translated;
use super::spec::*;
use super::*;
use crate::format::{MAX_PHYS, encodable, fits, page_size};
use crate::mem::TableMem;
use crate::table::proofs::lemma_walk_leaf;
use crate::table::spec::{agrees, page_ok, translates, visits, walk, walk_wf};
use crate::table::{Leaf, PageTable};

verus! {

/// Decoding hv's encoding of an entry gives the entry back.
pub(super) proof fn lemma_encoding(e: Entry<Attrs>, level: nat)
    requires
        fits(e, level),
        e matches Entry::Page { attrs, .. } ==> attrs_ok(attrs),
    ensures
        interp(encoding(e, level), level) == e,
{
    match e {
        Entry::Absent => {
            assert(0u64 & 7 == 0) by (bit_vector);
        },
        Entry::Table { addr } => {
            let x = encoding(e, level);
            assert(x & 7 != 0 && x & 0x80 == 0 && x & 0x000f_ffff_ffff_f000 == addr) by (bit_vector)
                requires
                    x == addr | 0x7,
                    addr % 0x1000 == 0,
                    addr < 0x10_0000_0000_0000,
            ;
        },
        Entry::Page { addr, attrs } => {
            let t = attrs.memtype as u64;
            let w: u64 = if attrs.write {
                0x2
            } else {
                0
            };
            let x: u64 = if attrs.execute {
                0x4
            } else {
                0
            };
            let i: u64 = if attrs.ipat {
                0x40
            } else {
                0
            };
            let s: u64 = if level == 1 {
                0
            } else {
                0x80
            };
            let k: u64 = if attrs.mark {
                0x800
            } else {
                0
            };
            let entry = encoding(e, level);
            assert(page_size(level) == 0x1000 || page_size(level) == 0x20_0000 || page_size(level)
                == 0x4000_0000);
            assert({
                &&& entry & 7 != 0
                &&& entry & 0x1 != 0
                &&& (entry & 0x2 != 0) == (w == 0x2)
                &&& (entry & 0x4 != 0) == (x == 0x4)
                &&& (entry >> 3) & 7 == t
                &&& (entry & 0x40 != 0) == (i == 0x40)
                &&& (entry & 0x80 != 0) == (s == 0x80)
                &&& (entry & 0x800 != 0) == (k == 0x800)
            }) by (bit_vector)
                requires
                    entry == addr | (0x1 | w | x | (t << 3) | i | s | k),
                    addr % 0x1000 == 0,
                    t < 8,
                    w == 0x2 || w == 0,
                    x == 0x4 || x == 0,
                    i == 0x40 || i == 0,
                    s == 0x80 || s == 0,
                    k == 0x800 || k == 0,
            ;
            if level == 1 {
                assert(entry & 0x000f_ffff_ffff_f000 == addr) by (bit_vector)
                    requires
                        entry == addr | (0x1 | w | x | (t << 3) | i | s | k),
                        addr % 0x1000 == 0,
                        addr < 0x10_0000_0000_0000,
                        t < 8,
                        w == 0x2 || w == 0,
                        x == 0x4 || x == 0,
                        i == 0x40 || i == 0,
                        s == 0x80 || s == 0,
                        k == 0x800 || k == 0,
                ;
            } else if level == 2 {
                assert(entry & 0x000f_ffff_ffe0_0000 == addr) by (bit_vector)
                    requires
                        entry == addr | (0x1 | w | x | (t << 3) | i | s | k),
                        addr % 0x20_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        t < 8,
                        w == 0x2 || w == 0,
                        x == 0x4 || x == 0,
                        i == 0x40 || i == 0,
                        s == 0x80 || s == 0,
                        k == 0x800 || k == 0,
                ;
            } else {
                assert(entry & 0x000f_ffff_c000_0000 == addr) by (bit_vector)
                    requires
                        entry == addr | (0x1 | w | x | (t << 3) | i | s | k),
                        addr % 0x4000_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        t < 8,
                        w == 0x2 || w == 0,
                        x == 0x4 || x == 0,
                        i == 0x40 || i == 0,
                        s == 0x80 || s == 0,
                        k == 0x800 || k == 0,
                ;
            }
        },
    }
}

/// hwspec's bit notation, evaluated where hv's EPT entries need it.
proof fn lemma_hw_bits(e: u64)
    ensures
        bit(e, 0) == (e & 0x1 != 0),
        bit(e, 1) == (e & 0x2 != 0),
        bit(e, 2) == (e & 0x4 != 0),
        bit(e, 6) == (e & 0x40 != 0),
        bit(e, 7) == (e & 0x80 != 0),
        bits(e, 5, 3) == (e >> 3) & 7,
        (e >> 3) & 7 < 8,
        mask(7, 3) == 0xf8u64,
        mask(29, 12) == 0x3fff_f000u64,
        mask(20, 12) == 0x1f_f000u64,
{
    assert(e & (1u64 << 0u64) != 0 <==> e & 0x1 != 0) by (bit_vector);
    assert(e & (1u64 << 1u64) != 0 <==> e & 0x2 != 0) by (bit_vector);
    assert(e & (1u64 << 2u64) != 0 <==> e & 0x4 != 0) by (bit_vector);
    assert(e & (1u64 << 6u64) != 0 <==> e & 0x40 != 0) by (bit_vector);
    assert(e & (1u64 << 7u64) != 0 <==> e & 0x80 != 0) by (bit_vector);
    assert(mask(5, 3) == (u64::MAX >> 58u64) & (u64::MAX << 3u64));
    assert((e & ((u64::MAX >> 58u64) & (u64::MAX << 3u64))) >> 3u64 == (e >> 3u64) & 7)
        by (bit_vector);
    assert((e >> 3u64) & 7 < 8) by (bit_vector);
    assert(mask(7, 3) == (u64::MAX >> 56u64) & (u64::MAX << 3u64));
    assert((u64::MAX >> 56u64) & (u64::MAX << 3u64) == 0xf8u64) by (bit_vector);
    assert(mask(29, 12) == (u64::MAX >> 34u64) & (u64::MAX << 12u64));
    assert((u64::MAX >> 34u64) & (u64::MAX << 12u64) == 0x3fff_f000u64) by (bit_vector);
    assert(mask(20, 12) == (u64::MAX >> 43u64) & (u64::MAX << 12u64));
    assert((u64::MAX >> 43u64) & (u64::MAX << 12u64) == 0x1f_f000u64) by (bit_vector);
}

/// hv's EPT page flags are in bits 11:0, below every address bit.
proof fn lemma_page_flags(attrs: Attrs, level: nat)
    requires
        attrs.memtype < 8,
    ensures
        spec::page_flags(attrs, level) & !0xfffu64 == 0,
{
    let t = attrs.memtype as u64;
    let r: u64 = if attrs.read {
        0x1
    } else {
        0
    };
    let w: u64 = if attrs.write {
        0x2
    } else {
        0
    };
    let x: u64 = if attrs.execute {
        0x4
    } else {
        0
    };
    let i: u64 = if attrs.ipat {
        0x40
    } else {
        0
    };
    let s: u64 = if level == 1 {
        0
    } else {
        0x80
    };
    let k: u64 = if attrs.mark {
        0x800
    } else {
        0
    };
    assert((r | w | x | (t << 3) | i | s | k) & !0xfffu64 == 0) by (bit_vector)
        requires
            t < 8,
            r == 0x1 || r == 0,
            w == 0x2 || w == 0,
            x == 0x4 || x == 0,
            i == 0x40 || i == 0,
            s == 0x80 || s == 0,
            k == 0x800 || k == 0,
    ;
}

/// An entry with an address below 2^`m`, aligned to `align` + 1, and flags in bits 11:0 sets
/// none of bits 51:`m`, nor any of `align`'s bits from bit 12 up.
#[verifier::bit_vector]
proof fn lemma_no_reserved(addr: u64, flags: u64, m: u64, align: u64)
    requires
        flags & !0xfffu64 == 0,
        align == 0xfff || align == 0x1f_ffff || align == 0x3fff_ffff,
        addr & align == 0,
        addr < 1u64 << m,
        13 <= m <= 52,
    ensures
        (addr | flags) & ((u64::MAX >> 12u64) & (u64::MAX << m)) == 0,
        align == 0x1f_ffff ==> (addr | flags) & 0x1f_f000 == 0,
        align == 0x3fff_ffff ==> (addr | flags) & 0x3fff_f000 == 0,
{
}

/// What hardware reads in an EPT entry of hv's at `level` (SDM Vol. 3C §31.3.2, §31.3.3.1): the
/// entry is present unless it's absent, it's never misconfigured, it maps a page exactly where the
/// view does, and it permits the page's accesses there, or every access where it references a
/// table.
proof fn lemma_hw_entry(e: u64, level: nat, caps: EptCaps, max_leaf: nat, max_phys: u64)
    requires
        Ept::wf(e, level),
        encodable::<Ept>(interp(e, level), level),
        13 <= caps.maxphyaddr <= 52,
        max_phys <= 1u64 << caps.maxphyaddr,
        max_leaf <= 1 || caps.page_2m,
        max_leaf <= 2 || caps.page_1g,
        match interp(e, level) {
            Entry::Absent => true,
            Entry::Table { addr } => addr < max_phys,
            Entry::Page { addr, .. } => level <= max_leaf && addr + page_size(level) <= max_phys,
        },
    ensures
        ept_present(e) == !(interp(e, level) is Absent),
        !(interp(e, level) is Absent) ==> !ept_misconfigured(caps, e, level) && ept_is_leaf(
            e,
            level,
        ) == (interp(e, level) is Page),
        interp(e, level) matches Entry::Table { addr } ==> ept_entry_perms(e) == Perms::all() && e
            & mask(51, 12) == addr,
        interp(e, level) matches Entry::Page { attrs, .. } ==> ept_entry_perms(e) == perms(attrs),
{
    let m = caps.maxphyaddr;
    lemma_hw_bits(e);
    assert(mask(51, m) == (u64::MAX >> 12u64) & (u64::MAX << m));
    hv_hwspec::bits::proofs::lemma_address_masks();
    match interp(e, level) {
        Entry::Absent => {},
        Entry::Table { addr } => {
            assert(0x7u64 & !0xfffu64 == 0) by (bit_vector);
            assert(addr & 0xfff == 0) by (bit_vector)
                requires
                    addr % 0x1000 == 0,
            ;
            lemma_no_reserved(addr, 0x7, m, 0xfff);
            assert(e & 0x80 == 0 && e & 0xf8 == 0 && e & 0x1 != 0 && e & 0x2 != 0 && e & 0x4 != 0)
                by (bit_vector)
                requires
                    e == addr | 0x7,
                    addr % 0x1000 == 0,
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

/// Hardware's EPT walk of `gpa` from a table of hv's at `level`, whose walk reads only
/// well-formed entries, finds what the view's walk finds.
pub proof fn lemma_walk_from(
    pm: PhysMem,
    caps: EptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Ept>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        level <= 5,
        13 <= caps.maxphyaddr <= 52,
        max_phys <= 1u64 << caps.maxphyaddr,
        max_leaf <= 1 || caps.page_2m,
        max_leaf <= 2 || caps.page_1g,
    ensures
        ept_walk_from(pm, caps, gpa, level, table, Perms::all()) == walk_result(
            crate::table::spec::walk::<Ept>(mem, table, level, gpa),
        ),
    decreases level,
{
    let i = table_index(gpa, level);
    let e = mem[table][i as int];
    let m = caps.maxphyaddr;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    crate::table::proofs::lemma_index(gpa, level);
    crate::x64::proofs::lemma_entry_addr(table, gpa, level);
    assert(pm(entry_addr(table, gpa, level)) == e);
    if let Entry::Table { addr } = interp(e, level) {
        assert(walk_wf::<Ept>(mem, addr, (level - 1) as nat, gpa, max_leaf, max_phys));
        assert(addr < max_phys);
        lemma_walk_from(pm, caps, mem, addr, (level - 1) as nat, gpa, max_leaf, max_phys);
    }
    lemma_hw_entry(e, level, caps, max_leaf, max_phys);
}

/// Hardware translates every guest-physical address through hv's 4-level EPT tables as their
/// view says (SDM Vol. 3C §31.3), under an EPT pointer to their root: it finds the page that the
/// view maps, with its permissions, memory type, and IPAT, and an EPT violation where the view
/// maps nothing or the address is wider than 48 bits.
pub proof fn lemma_walk<M: TableMem>(
    t: &PageTable<Ept, M>,
    pm: PhysMem,
    caps: EptCaps,
    eptp: u64,
    gpa: u64,
)
    requires
        t.wf(),
        agrees(pm, t.contents()),
        t.spec_levels() == 4,
        ept_levels(eptp) == 4,
        eptrta(eptp) == t.spec_root(),
        13 <= caps.maxphyaddr <= 52,
        t.spec_max_phys() <= 1u64 << caps.maxphyaddr,
        t.spec_max_leaf() <= 1 || caps.page_2m,
        t.spec_max_leaf() <= 2 || caps.page_1g,
    ensures
        ept_walk(pm, caps, eptp, gpa) == if gpa & mask(51, 48) != 0 {
            EptResult::Violation
        } else {
            walk_result(t@(gpa))
        },
{
    let root = t.spec_root();
    t.lemma_walk_wf(gpa);
    lemma_walk_from(
        pm,
        caps,
        t.contents(),
        root,
        4,
        gpa,
        t.spec_max_leaf() as nat,
        t.spec_max_phys(),
    );
    hv_hwspec::bits::proofs::lemma_address_masks();
    let m = caps.maxphyaddr;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    assert(root & 0x000f_ffff_ffff_f000 == root) by (bit_vector)
        requires
            root % 0x1000 == 0,
            root < 0x10_0000_0000_0000,
    ;
    assert(entry_addr(eptp, gpa, 4) == entry_addr(root, gpa, 4));
}

/// What a processor caches for hv's entry for a page that a table can hold: the page's address
/// and size, its permissions, its memory type, and IPAT.
pub proof fn lemma_translation(leaf: Leaf<Attrs>)
    requires
        page_ok::<Ept>(leaf, 3, MAX_PHYS),
    ensures
        translation(leaf) == (EptTranslation {
            page: leaf.addr,
            size: PageSize::from_level(leaf.level as nat),
            perms: perms(leaf.attrs),
            memory_type: leaf.attrs.memtype as u64,
            ignore_pat: leaf.attrs.ipat,
        }),
{
    let e = encoding(Entry::Page { addr: leaf.addr, attrs: leaf.attrs }, leaf.level as nat);
    lemma_encoding(Entry::Page { addr: leaf.addr, attrs: leaf.attrs }, leaf.level as nat);
    lemma_hw_bits(e);
    hv_hwspec::bits::proofs::lemma_address_masks();
}

/// What a processor translates `gpa` to through memory `m` of hv's tables, `t` (`translated`), is
/// what hv's walk of `gpa` finds: the address at `gpa`'s offset in the walk's page, with the
/// page's permissions. That's EPT's step from the processor's walk to the format's, for a walk
/// that reads only well-formed entries, of a guest-physical address below 2^52, as they
/// architecturally are.
pub proof fn lemma_translated_walk(
    m: Map<u64, Seq<u64>>,
    eptp: u64,
    gpa: u64,
    t: EptTranslation,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        translated(m, eptp, gpa, t),
        walk_wf::<Ept>(m, eptrta(eptp), 4, gpa, max_leaf, max_phys),
        max_leaf <= 3,
        max_phys <= MAX_PHYS,
        gpa < 0x10_0000_0000_0000,
    ensures
        gpa < 0x1_0000_0000_0000,
        walk::<Ept>(m, eptrta(eptp), 4, gpa) matches Some(leaf) && translates(
            Some(leaf),
            gpa,
            ept_phys_addr(t, gpa) as int,
            leaf.attrs,
        ) && perms(leaf.attrs) == t.perms,
{
    let leaf = walk::<Ept>(m, eptrta(eptp), 4, gpa)->0;
    assert(mask(51, 48) == (u64::MAX >> 12u64) & (u64::MAX << 48u64));
    assert(gpa < 0x1_0000_0000_0000) by (bit_vector)
        requires
            gpa & ((u64::MAX >> 12u64) & (u64::MAX << 48u64)) == 0,
            gpa < 0x10_0000_0000_0000,
    ;
    lemma_walk_leaf::<Ept>(m, eptrta(eptp), 4, gpa, max_leaf, max_phys);
    lemma_translation(leaf);
    let (a, s) = (leaf.addr, t.size.offset(gpa));
    assert(ept_phys_addr(t, gpa) == a | s);
    if leaf.level == 1 {
        assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 52u64) & (u64::MAX << 0u64))) == a + gpa % 0x1000)
            by (bit_vector)
            requires
                a % 0x1000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    } else if leaf.level == 2 {
        assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 43u64) & (u64::MAX << 0u64))) == a + gpa % 0x20_0000)
            by (bit_vector)
            requires
                a % 0x20_0000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    } else {
        assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 34u64) & (u64::MAX << 0u64))) == a + gpa % 0x4000_0000)
            by (bit_vector)
            requires
                a % 0x4000_0000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    }
}

/// Hardware's EPT walk of `gpa` through the 4-level tables of `mem`, under `eptp`, finds what hv's
/// walk of `mem` finds, if that walk reads only well-formed entries: `lemma_walk` for a memory
/// that a change goes through.
pub proof fn lemma_walk_mem(
    pm: PhysMem,
    caps: EptCaps,
    eptp: u64,
    mem: Map<u64, Seq<u64>>,
    gpa: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        ept_levels(eptp) == 4,
        13 <= caps.maxphyaddr <= 52,
        max_phys <= 1u64 << caps.maxphyaddr,
        max_leaf <= 1 || caps.page_2m,
        max_leaf <= 2 || caps.page_1g,
        walk_wf::<Ept>(mem, eptrta(eptp), 4, gpa, max_leaf, max_phys),
        agrees(pm, mem),
    ensures
        ept_walk(pm, caps, eptp, gpa) == if gpa & mask(51, 48) != 0 {
            EptResult::Violation
        } else {
            walk_result(walk::<Ept>(mem, eptrta(eptp), 4, gpa))
        },
{
    let root = eptrta(eptp);
    lemma_walk_from(pm, caps, mem, root, 4, gpa, max_leaf, max_phys);
    hv_hwspec::bits::proofs::lemma_address_masks();
    let m = caps.maxphyaddr;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    assert(root & 0x000f_ffff_ffff_f000 == root) by (bit_vector)
        requires
            root % 0x1000 == 0,
            root < 0x10_0000_0000_0000,
    ;
    assert(entry_addr(eptp, gpa, 4) == entry_addr(root, gpa, 4));
}

/// The entry of `mem` that hardware reads at `level` on the walk of `gpa` from `table`, in any
/// physical memory that holds `mem`'s tables, and what it means there.
pub(crate) proof fn lemma_read(
    pm: PhysMem,
    caps: EptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Ept>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        13 <= caps.maxphyaddr <= 52,
        max_phys <= 1u64 << caps.maxphyaddr,
        max_leaf <= 1 || caps.page_2m,
        max_leaf <= 2 || caps.page_1g,
    ensures
        pm(entry_addr(table, gpa, level)) == mem[table][table_index(gpa, level) as int],
        ({
            let e = mem[table][table_index(gpa, level) as int];
            &&& ept_present(e) == !(interp(e, level) is Absent)
            &&& ept_present(e) ==> !ept_misconfigured(caps, e, level) && ept_is_leaf(e, level) == (
            interp(e, level) is Page)
            &&& interp(e, level) matches Entry::Table { addr } ==> ept_entry_perms(e)
                == Perms::all() && e & mask(51, 12) == addr && walk_wf::<Ept>(
                mem,
                addr,
                (level - 1) as nat,
                gpa,
                max_leaf,
                max_phys,
            )
        }),
{
    let i = table_index(gpa, level);
    let e = mem[table][i as int];
    let m = caps.maxphyaddr;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    crate::table::proofs::lemma_index(gpa, level);
    crate::x64::proofs::lemma_entry_addr(table, gpa, level);
    if let Entry::Table { addr } = interp(e, level) {
        assert(walk_wf::<Ept>(mem, addr, (level - 1) as nat, gpa, max_leaf, max_phys));
        assert(addr < max_phys);
    }
    lemma_hw_entry(e, level, caps, max_leaf, max_phys);
}

/// Hardware's walk of `gpa` from a table of `mem`, whose walk reads only well-formed entries,
/// ends the same in any two physical memories that hold `mem`'s tables.
pub proof fn lemma_walk_from_agree(
    pm: PhysMem,
    pm2: PhysMem,
    caps: EptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    perms: Perms,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Ept>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        agrees(pm2, mem),
        13 <= caps.maxphyaddr <= 52,
        max_phys <= 1u64 << caps.maxphyaddr,
        max_leaf <= 1 || caps.page_2m,
        max_leaf <= 2 || caps.page_1g,
    ensures
        ept_walk_from(pm, caps, gpa, level, table, perms) == ept_walk_from(
            pm2,
            caps,
            gpa,
            level,
            table,
            perms,
        ),
    decreases level,
{
    lemma_read(pm, caps, mem, table, level, gpa, max_leaf, max_phys);
    lemma_read(pm2, caps, mem, table, level, gpa, max_leaf, max_phys);
    let e = mem[table][table_index(gpa, level) as int];
    if let Entry::Table { addr } = interp(e, level) {
        lemma_walk_from_agree(
            pm,
            pm2,
            caps,
            mem,
            addr,
            (level - 1) as nat,
            gpa,
            perms.and(ept_entry_perms(e)),
            max_leaf,
            max_phys,
        );
    }
}

/// A walk of `gpa` from a table of `mem` that reaches cached mapping `c` in one physical memory
/// that holds `mem`'s tables reaches it in any other.
pub proof fn lemma_reaches_agree(
    pm: PhysMem,
    pm2: PhysMem,
    caps: EptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    perms: Perms,
    c: GuestPhysCached,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Ept>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        agrees(pm2, mem),
        13 <= caps.maxphyaddr <= 52,
        max_phys <= 1u64 << caps.maxphyaddr,
        max_leaf <= 1 || caps.page_2m,
        max_leaf <= 2 || caps.page_1g,
        ept_walk_reaches(pm, caps, gpa, level, table, perms, c),
    ensures
        ept_walk_reaches(pm2, caps, gpa, level, table, perms, c),
    decreases level,
{
    lemma_read(pm, caps, mem, table, level, gpa, max_leaf, max_phys);
    lemma_read(pm2, caps, mem, table, level, gpa, max_leaf, max_phys);
    let e = mem[table][table_index(gpa, level) as int];
    if level > c.level {
        if let Entry::Table { addr } = interp(e, level) {
            lemma_reaches_agree(
                pm,
                pm2,
                caps,
                mem,
                addr,
                (level - 1) as nat,
                gpa,
                perms.and(ept_entry_perms(e)),
                c,
                max_leaf,
                max_phys,
            );
        }
    }
}

/// A walk that reaches cached mapping `c` for one address reaches it for every address that `c`
/// covers, as they select the same entries down to `c`'s.
pub proof fn lemma_reaches_covered(
    pm: PhysMem,
    caps: EptCaps,
    seen: u64,
    gpa: u64,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: GuestPhysCached,
)
    requires
        ept_walk_reaches(pm, caps, seen, level, table, perms, c),
        level <= 5,
        c.prefix == gpa >> level_shift(c.level),
    ensures
        ept_walk_reaches(pm, caps, gpa, level, table, perms, c),
    decreases level,
{
    lemma_reaches(pm, caps, seen, level, table, perms, c);
    lemma_prefix_above(seen, gpa, c.level, level);
    assert(entry_addr(table, gpa, level) == entry_addr(table, seen, level));
    if level > c.level {
        let entry = pm(entry_addr(table, seen, level));
        lemma_reaches_covered(
            pm,
            caps,
            seen,
            gpa,
            (level - 1) as nat,
            entry & mask(51, 12),
            perms.and(ept_entry_perms(entry)),
            c,
        );
    }
}

/// A walk of `gpa` through `mem`'s tables that reaches cached paging-structure entry `c` goes on,
/// in `mem`, through the table that `c` references: hv's walk visits it, finds there what it finds
/// from the start, and reads only well-formed entries below it.
pub proof fn lemma_reaches_table(
    pm: PhysMem,
    caps: EptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    perms: Perms,
    c: GuestPhysCached,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Ept>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        13 <= caps.maxphyaddr <= 52,
        max_phys <= 1u64 << caps.maxphyaddr,
        max_leaf <= 1 || caps.page_2m,
        max_leaf <= 2 || caps.page_1g,
        ept_walk_reaches(pm, caps, gpa, level, table, perms, c),
        !ept_is_leaf(c.entry, c.level),
    ensures
        2 <= c.level <= level,
        interp(c.entry, c.level) == (Entry::Table::<Attrs> { addr: c.entry & mask(51, 12) }),
        walk_wf::<Ept>(mem, c.entry & mask(51, 12), (c.level - 1) as nat, gpa, max_leaf, max_phys),
        visits::<Ept>(mem, table, level, gpa, c.entry & mask(51, 12)),
        walk::<Ept>(mem, table, level, gpa) == walk::<Ept>(
            mem,
            c.entry & mask(51, 12),
            (c.level - 1) as nat,
            gpa,
        ),
    decreases level,
{
    lemma_reaches(pm, caps, gpa, level, table, perms, c);
    lemma_read(pm, caps, mem, table, level, gpa, max_leaf, max_phys);
    let e = mem[table][table_index(gpa, level) as int];
    if let Entry::Table { addr } = interp(e, level) {
        if level > c.level {
            lemma_reaches_table(
                pm,
                caps,
                mem,
                addr,
                (level - 1) as nat,
                gpa,
                perms.and(ept_entry_perms(e)),
                c,
                max_leaf,
                max_phys,
            );
        } else {
            assert(visits::<Ept>(mem, addr, (level - 1) as nat, gpa, c.entry & mask(51, 12)));
        }
    }
}

} // verus!
