// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the NPT format: its refinement, in which hardware's nested walk (hv-hwspec's
//! `svm::npt::npt_walk`) through hv's 4-level NPT tables finds what their view says, and writes
//! nothing to them; and the memory types of its leaves in hv-hwspec's model of nested paging
//! (`svm::memtype`).

use vstd::prelude::*;

use hv_hwspec::addr::{PageSize, Perms, PhysMem};
use hv_hwspec::bits::{bit, bits, mask};
use hv_hwspec::svm::memtype::proofs::lemma_bare_metal;
use hv_hwspec::svm::memtype::{NestedMemType, nested_memory_type, pat_index_type};
use hv_hwspec::svm::npt::{
    NptCaps, NptTranslation, npt_entry_perms, npt_is_leaf, npt_levels, npt_present, npt_reserved,
    npt_walk, npt_walk_from, npt_walk_reads, npt_walk_writes,
};
use hv_hwspec::table::{entry_addr, table_index};

use super::spec::page_flags;
use super::spec::*;
use super::*;
use crate::format::{MAX_PHYS, encodable, fits, page_size};
use crate::hv::PAT;
use crate::mem::TableMem;
use crate::table::spec::{agrees, page_ok, walk, walk_wf};
use crate::table::{Leaf, PageTable};

// What a nested walk reads and reaches in memories of hv's tables, for T4's cache model, in a
// module of its own, so that its lemmas don't widen the solver context of this module's.
pub mod reach;

verus! {

/// The host type that an NPT leaf made for `m` selects, the type of its entry of hv's PAT, which
/// every CPU runs with (§15.25.9), is `m`: a nested translation's host type is the one that hv's
/// NPT asked for.
pub proof fn lemma_host_type(m: MemType)
    ensures
        pat_of(m) < 8,
        pat_index_type(PAT, pat_of(m) as u64) == Some(nested_type(m)),
{
    assert(pat_index_type(PAT, 0) == Some(NestedMemType::Wb)) by (compute);
    assert(pat_index_type(PAT, 1) == Some(NestedMemType::Wt)) by (compute);
    assert(pat_index_type(PAT, 3) == Some(NestedMemType::Uc)) by (compute);
    assert(pat_index_type(PAT, 4) == Some(NestedMemType::Wc)) by (compute);
    assert(pat_index_type(PAT, 5) == Some(NestedMemType::Wp)) by (compute);
}

/// A guest access through a WB mapping of the guest's, under an NPT leaf whose type is `m`, the
/// MTRRs' type of the address, gets `m`, as it would without nested paging. Through the guest's
/// other types the result is bare metal's too, but for WC over WP, WT, or WB memory, which gives
/// WC+ where bare metal gives WC (hv-hwspec's `svm::memtype::proofs::lemma_bare_metal`). Like
/// hv-hwspec's model, this covers accesses with the guest's paging on and caching enabled.
///
/// The root's leaves take the types that hv-ept's MTRR map gives its frames from the root's MTRRs,
/// with SYSCFG and TOP_MEM2, as hv-hwspec's `svm::mtrr` gives the MTRRs' type of an address, with
/// AMD's TOP_MEM2 default. Under SVM the root has no MTRRs of its own (§15.25.9): the ones that it
/// reads and writes are hv's shadow, which starts out as the bootstrap processor's at boot, and hv
/// never writes the physical MTRRs. So the leaves take the boot-time types, and `m` is the MTRRs'
/// type wherever the root's MTRRs still give an address its boot-time type; a root MTRR write that
/// changes the type retypes the leaves, and `svm::memtype::proofs`'s `lemma_cacheable_needs_all`
/// and `lemma_wb_needs_all` bound the type after it.
pub proof fn lemma_mtrr_typed(m: MemType)
    ensures
        nested_memory_type(NestedMemType::Wb, nested_type(m), nested_type(m)) == nested_type(m),
{
    lemma_bare_metal(NestedMemType::Wb, nested_type(m));
}

/// The entry of hv's PAT that `pat_of` picks for `m` is one of its eight, and holds `m`.
pub(super) proof fn lemma_pat_of(m: MemType)
    ensures
        pat_of(m) < 8,
        MemType::of_code(pat_code(pat_of(m))) == Some(m),
{
    let p = PAT;
    assert({
        &&& (p >> 0u64) & 0xff == 6
        &&& (p >> 8u64) & 0xff == 4
        &&& (p >> 24u64) & 0xff == 0
        &&& (p >> 32u64) & 0xff == 1
        &&& (p >> 40u64) & 0xff == 5
    }) by (bit_vector)
        requires
            p == 0x0007_0501_0007_0406u64,
    ;
}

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
                    x == addr | 0x67,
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
            let m: u64 = if attrs.mark {
                0x800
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
                    &&& (x & 0x800 != 0) == (m == 0x800)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 7) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x65 | w | ((pat & 3) << 3) | ((pat & 4) << 5) | m | n),
                        addr % 0x1000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        m == 0x800 || m == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            } else if level == 2 {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x80 != 0
                    &&& x & 0x000f_ffff_ffe0_0000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x800 != 0) == (m == 0x800)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 12) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x65 | w | ((pat & 3) << 3) | (0x80 | ((pat & 4) << 10)) | m
                            | n),
                        addr % 0x20_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        m == 0x800 || m == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            } else {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x80 != 0
                    &&& x & 0x000f_ffff_c000_0000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x800 != 0) == (m == 0x800)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 12) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x65 | w | ((pat & 3) << 3) | (0x80 | ((pat & 4) << 10)) | m
                            | n),
                        addr % 0x4000_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        m == 0x800 || m == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            }
        },
    }
}

/// hwspec's bit notation, evaluated where hv's NPT entries need it.
pub(super) proof fn lemma_hw_bits(e: u64)
    ensures
        bit(e, 0) == (e & 0x1 != 0),
        bit(e, 1) == (e & 0x2 != 0),
        bit(e, 2) == (e & 0x4 != 0),
        bit(e, 7) == (e & 0x80 != 0),
        bit(e, 63) == (e >> 63 != 0),
        bits(e, 4, 3) == (e >> 3) & 3,
        bits(e, 7, 7) == (e >> 7) & 1,
        bits(e, 12, 12) == (e >> 12) & 1,
        mask(8, 7) == 0x180u64,
        mask(20, 13) == 0x1f_e000u64,
        mask(29, 13) == 0x3fff_e000u64,
{
    assert(e & (1u64 << 0u64) != 0 <==> e & 0x1 != 0) by (bit_vector);
    assert(e & (1u64 << 1u64) != 0 <==> e & 0x2 != 0) by (bit_vector);
    assert(e & (1u64 << 2u64) != 0 <==> e & 0x4 != 0) by (bit_vector);
    assert(e & (1u64 << 7u64) != 0 <==> e & 0x80 != 0) by (bit_vector);
    assert(e & (1u64 << 63u64) != 0 <==> e >> 63 != 0) by (bit_vector);
    assert(mask(4, 3) == (u64::MAX >> 59u64) & (u64::MAX << 3u64));
    assert((e & ((u64::MAX >> 59u64) & (u64::MAX << 3u64))) >> 3u64 == (e >> 3u64) & 3)
        by (bit_vector);
    assert(mask(7, 7) == (u64::MAX >> 56u64) & (u64::MAX << 7u64));
    assert((e & ((u64::MAX >> 56u64) & (u64::MAX << 7u64))) >> 7u64 == (e >> 7u64) & 1)
        by (bit_vector);
    assert(mask(12, 12) == (u64::MAX >> 51u64) & (u64::MAX << 12u64));
    assert((e & ((u64::MAX >> 51u64) & (u64::MAX << 12u64))) >> 12u64 == (e >> 12u64) & 1)
        by (bit_vector);
    assert(mask(8, 7) == (u64::MAX >> 55u64) & (u64::MAX << 7u64));
    assert((u64::MAX >> 55u64) & (u64::MAX << 7u64) == 0x180u64) by (bit_vector);
    assert(mask(20, 13) == (u64::MAX >> 43u64) & (u64::MAX << 13u64));
    assert((u64::MAX >> 43u64) & (u64::MAX << 13u64) == 0x1f_e000u64) by (bit_vector);
    assert(mask(29, 13) == (u64::MAX >> 34u64) & (u64::MAX << 13u64));
    assert((u64::MAX >> 34u64) & (u64::MAX << 13u64) == 0x3fff_e000u64) by (bit_vector);
}

/// hv's NPT page flags set U/S, the accessed and dirty bits, and lie in bits 12:0 and 63, outside
/// every address bit.
proof fn lemma_page_flags(attrs: Attrs, level: nat)
    requires
        attrs.pat < 8,
    ensures
        page_flags(attrs, level) & 0x7fff_ffff_ffff_e000 == 0,
        page_flags(attrs, level) & 0x4 != 0,
        page_flags(attrs, level) & 0x60 == 0x60,
{
    let pat = attrs.pat as u64;
    let w: u64 = if attrs.writable {
        0x2
    } else {
        0
    };
    let m: u64 = if attrs.mark {
        0x800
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
    assert({
        let f = 0x65 | w | ((pat & 3) << 3) | s | m | n;
        f & 0x7fff_ffff_ffff_e000 == 0 && f & 0x4 != 0 && f & 0x60 == 0x60
    }) by (bit_vector)
        requires
            pat < 8,
            w == 0x2 || w == 0,
            m == 0x800 || m == 0,
            n == 0x8000_0000_0000_0000 || n == 0,
            s == (pat & 4) << 5 || s == 0x80 | ((pat & 4) << 10),
    ;
}

/// An entry with an address below 2^`m`, aligned to `align` + 1, and flags in bits 12:0 and 63
/// sets none of bits 51:`m`, nor any of `align`'s bits from bit 13 up.
#[verifier::bit_vector]
proof fn lemma_no_reserved(addr: u64, flags: u64, m: u64, align: u64)
    requires
        flags & 0x7fff_ffff_ffff_e000 == 0,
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

/// What hardware reads in an NPT entry of hv's at `level` (APM Vol. 2 §5.4.1, §15.25.5): the
/// entry is present unless it's absent, it never sets a reserved bit, it maps a page exactly where
/// the view does, and it permits the page's accesses there, or every access where it references a
/// table. A present entry already sets the accessed bit, and one that maps a page the dirty bit.
proof fn lemma_hw_entry(e: u64, level: nat, caps: NptCaps, max_leaf: nat, max_phys: u64)
    requires
        Npt::wf(e, level),
        encodable::<Npt>(interp(e, level), level),
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
        match interp(e, level) {
            Entry::Absent => true,
            Entry::Table { addr } => addr < max_phys,
            Entry::Page { addr, .. } => level <= max_leaf && addr + page_size(level) <= max_phys,
        },
    ensures
        npt_present(e) == !(interp(e, level) is Absent),
        !(interp(e, level) is Absent) ==> !npt_reserved(caps, e, level) && npt_is_leaf(e, level)
            == (interp(e, level) is Page),
        interp(e, level) matches Entry::Table { addr } ==> npt_entry_perms(caps, e) == Perms::all()
            && e & mask(51, 12) == addr,
        interp(e, level) matches Entry::Page { attrs, .. } ==> npt_entry_perms(caps, e) == perms(
            attrs,
        ),
        npt_present(e) ==> e & 0x20 != 0 && (npt_is_leaf(e, level) ==> e & 0x40 != 0),
{
    let m = caps.phys_width;
    lemma_hw_bits(e);
    assert(mask(51, m) == (u64::MAX >> 12u64) & (u64::MAX << m));
    hv_hwspec::bits::proofs::lemma_address_masks();
    match interp(e, level) {
        Entry::Absent => {},
        Entry::Table { addr } => {
            assert(0x67u64 & 0x7fff_ffff_ffff_e000 == 0) by (bit_vector);
            assert(addr & 0xfff == 0) by (bit_vector)
                requires
                    addr % 0x1000 == 0,
            ;
            lemma_no_reserved(addr, 0x67, m, 0xfff);
            assert({
                &&& e & 0x1 != 0
                &&& e & 0x2 != 0
                &&& e & 0x4 != 0
                &&& e & 0x20 != 0
                &&& e & 0x80 == 0
                &&& e & 0x180 == 0
                &&& e >> 63 == 0
                &&& e & 0x000f_ffff_ffff_f000 == addr
            }) by (bit_vector)
                requires
                    e == addr | 0x67,
                    addr % 0x1000 == 0,
                    addr < 0x10_0000_0000_0000,
            ;
        },
        Entry::Page { addr, attrs } => {
            let f = page_flags(attrs, level);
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
            lemma_no_reserved(addr, f, m, align);
            assert(e & 0x4 != 0 && e & 0x20 != 0 && e & 0x40 != 0) by (bit_vector)
                requires
                    e == addr | f,
                    f & 0x4 != 0,
                    f & 0x60 == 0x60,
            ;
        },
    }
}

/// Hardware's nested walk of `gpa` from a table of hv's at `level`, whose walk reads only
/// well-formed entries, finds what the view's walk finds.
pub proof fn lemma_walk_from(
    pm: PhysMem,
    caps: NptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Npt>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        level <= 4,
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
    ensures
        npt_walk_from(pm, caps, gpa, level, table, Perms::all()) == walk_result(
            walk::<Npt>(mem, table, level, gpa),
        ),
    decreases level,
{
    let i = table_index(gpa, level);
    let e = mem[table][i as int];
    let m = caps.phys_width;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    crate::table::proofs::lemma_index(gpa, level);
    crate::x64::proofs::lemma_entry_addr(table, gpa, level);
    assert(pm(entry_addr(table, gpa, level)) == e);
    if let Entry::Table { addr } = interp(e, level) {
        assert(walk_wf::<Npt>(mem, addr, (level - 1) as nat, gpa, max_leaf, max_phys));
        assert(addr < max_phys);
        lemma_walk_from(pm, caps, mem, addr, (level - 1) as nat, gpa, max_leaf, max_phys);
    }
    lemma_hw_entry(e, level, caps, max_leaf, max_phys);
}

/// Every entry that hardware's nested walk of `gpa` reads in hv's tables from `table` at `level`,
/// if it's present, already sets the accessed bit, and if it maps a page, the dirty bit: the
/// bits that the walk would set (APM Vol. 2 §15.25.5).
pub proof fn lemma_preset_from(
    pm: PhysMem,
    caps: NptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Npt>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        level <= 4,
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
    ensures
        forall|a: u64, at: nat| #[trigger]
            npt_walk_reads(pm, caps, gpa, level, table, a, at) && npt_present(pm(a)) ==> pm(a)
                & 0x20 != 0 && (npt_is_leaf(pm(a), at) ==> pm(a) & 0x40 != 0),
    decreases level,
{
    if level > 0 {
        let i = table_index(gpa, level);
        let e = mem[table][i as int];
        let m = caps.phys_width;
        assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
            requires
                m <= 52,
        ;
        crate::table::proofs::lemma_index(gpa, level);
        crate::x64::proofs::lemma_entry_addr(table, gpa, level);
        assert(pm(entry_addr(table, gpa, level)) == e);
        if let Entry::Table { addr } = interp(e, level) {
            assert(walk_wf::<Npt>(mem, addr, (level - 1) as nat, gpa, max_leaf, max_phys));
            assert(addr < max_phys);
            lemma_preset_from(pm, caps, mem, addr, (level - 1) as nat, gpa, max_leaf, max_phys);
        }
        lemma_hw_entry(e, level, caps, max_leaf, max_phys);
        assert forall|a: u64, at: nat| #[trigger]
            npt_walk_reads(pm, caps, gpa, level, table, a, at) && npt_present(pm(a)) implies pm(a)
            & 0x20 != 0 && (npt_is_leaf(pm(a), at) ==> pm(a) & 0x40 != 0) by {
            if a != entry_addr(table, gpa, level) || at != level {
                assert(npt_walk_reads(pm, caps, gpa, (level - 1) as nat, e & mask(51, 12), a, at));
            }
        }
    }
}

/// Hardware translates every guest-physical address within a 4-level nested walk's reach through
/// hv's NPT tables as their view says (APM Vol. 2 §15.25), under an N_CR3 that is their root: it
/// finds the page that the view maps, with its permissions and PAT index, and a nested page fault
/// on a missing entry where the view maps nothing.
pub proof fn lemma_walk<M: TableMem>(
    t: &PageTable<Npt, M>,
    pm: PhysMem,
    caps: NptCaps,
    ncr3: u64,
    gpa: u64,
)
    requires
        t.wf(),
        agrees(pm, t.contents()),
        t.spec_levels() == 4,
        !caps.la57,
        ncr3 == t.spec_root(),
        13 <= caps.phys_width <= 52,
        t.spec_max_phys() <= 1u64 << caps.phys_width,
        t.spec_max_leaf() <= 2 || caps.page_1g,
        caps.nxe,
        gpa >> 48 == 0,
    ensures
        npt_walk(pm, caps, ncr3, gpa) == walk_result(t@(gpa)),
{
    t.lemma_walk_wf(gpa);
    lemma_walk_from(
        pm,
        caps,
        t.contents(),
        ncr3,
        4,
        gpa,
        t.spec_max_leaf() as nat,
        t.spec_max_phys(),
    );
    assert(npt_levels(caps) == 4);
}

/// Hardware's nested walks through hv's NPT tables write nothing to them (APM Vol. 2 §15.25.5):
/// every entry that a walk reads already sets the accessed and dirty bits that it would set. So
/// what a walk finds is what hv wrote, as the view's history records it.
pub proof fn lemma_walks_write_nothing<M: TableMem>(
    t: &PageTable<Npt, M>,
    before: PhysMem,
    after: PhysMem,
    caps: NptCaps,
    ncr3: u64,
    gpa: u64,
)
    requires
        t.wf(),
        agrees(before, t.contents()),
        t.spec_levels() == 4,
        !caps.la57,
        ncr3 == t.spec_root(),
        13 <= caps.phys_width <= 52,
        t.spec_max_phys() <= 1u64 << caps.phys_width,
        t.spec_max_leaf() <= 2 || caps.page_1g,
        caps.nxe,
        gpa >> 48 == 0,
        npt_walk_writes(before, after, caps, ncr3, gpa),
    ensures
        forall|a: u64| #![trigger after(a)] after(a) == before(a),
{
    t.lemma_walk_wf(gpa);
    lemma_preset_from(
        before,
        caps,
        t.contents(),
        ncr3,
        4,
        gpa,
        t.spec_max_leaf() as nat,
        t.spec_max_phys(),
    );
    assert(npt_levels(caps) == 4);
    hv_hwspec::svm::npt::proofs::lemma_npt_preset_unwritten(before, after, caps, ncr3, gpa);
}

/// What a processor caches for hv's entry for a page that a table can hold: the page's address
/// and size, its permissions, and its PAT index.
pub proof fn lemma_translation(leaf: Leaf<Attrs>)
    requires
        page_ok::<Npt>(leaf, 3, MAX_PHYS),
    ensures
        translation(leaf) == (NptTranslation {
            page: leaf.addr,
            size: PageSize::from_level(leaf.level as nat),
            perms: perms(leaf.attrs),
            pat_index: leaf.attrs.pat as u64,
        }),
{
    let e = encoding(Entry::Page { addr: leaf.addr, attrs: leaf.attrs }, leaf.level as nat);
    lemma_encoding(Entry::Page { addr: leaf.addr, attrs: leaf.attrs }, leaf.level as nat);
    lemma_hw_bits(e);
    hv_hwspec::bits::proofs::lemma_address_masks();
    assert(((e >> 3) & 3) | (((e >> 7) & 1) << 2) < 8 && ((e >> 3) & 3) | (((e >> 12) & 1) << 2)
        < 8) by (bit_vector);
}

} // verus!
