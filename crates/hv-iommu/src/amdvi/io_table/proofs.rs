// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the bits that `decode` tests, and the entries that `encode` writes, in `interp`'s and
//! `wf`'s terms; what the IOMMU makes of those entries; and its walk through hv's tables, which
//! finds what their view says, through well-formed, inert entries, and keeps reaching the page
//! directory entries that it reached, while the tables keep them.

use hv_hwspec::addr::{PageSize, Perms, PhysMem};
use hv_hwspec::amdvi::cache::proofs::{
    nonpresent_inert, tables_well_formed, walk_inert, walk_well_formed,
};
use hv_hwspec::amdvi::cache::{PdeCached, walk_reaches};
use hv_hwspec::amdvi::{
    AmdViRegs, Dte, IoWalk, dte_mode, dte_perms, io_entry_perms, io_walk, io_walk_from,
};
use hv_hwspec::bits::proofs::lemma_address_masks;
use hv_hwspec::bits::*;
use hv_hwspec::table::{entry_addr, table_index};
use hv_paging::format::{Entry, MAX_PHYS, page_size};
use hv_paging::mem::TableMem;
use hv_paging::table::PageTable;
use hv_paging::table::proofs::lemma_index;
use hv_paging::table::spec::{agrees, keeps_tables, walk, walk_wf};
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

/// The masks of the further fields that the IOMMU's walk tests: the reserved bits of a table
/// reference and of a page, bits 58:57, and the bits of a large page's address below its size.
proof fn lemma_walk_masks()
    ensures
        mask(60, 52) == 0x1ff0_0000_0000_0000u64,
        mask(58, 57) == 0x0600_0000_0000_0000u64,
        mask(56, 52) == 0x01f0_0000_0000_0000u64,
        mask(20, 12) == 0x1f_f000u64,
        mask(29, 12) == 0x3fff_f000u64,
{
    assert(mask(60, 52) == (u64::MAX >> 3u64) & (u64::MAX << 52u64));
    assert(mask(58, 57) == (u64::MAX >> 5u64) & (u64::MAX << 57u64));
    assert(mask(56, 52) == (u64::MAX >> 7u64) & (u64::MAX << 52u64));
    assert(mask(20, 12) == (u64::MAX >> 43u64) & (u64::MAX << 12u64));
    assert(mask(29, 12) == (u64::MAX >> 34u64) & (u64::MAX << 12u64));
    assert((u64::MAX >> 3u64) & (u64::MAX << 52u64) == 0x1ff0_0000_0000_0000u64) by (bit_vector);
    assert((u64::MAX >> 5u64) & (u64::MAX << 57u64) == 0x0600_0000_0000_0000u64) by (bit_vector);
    assert((u64::MAX >> 7u64) & (u64::MAX << 52u64) == 0x01f0_0000_0000_0000u64) by (bit_vector);
    assert((u64::MAX >> 43u64) & (u64::MAX << 12u64) == 0x1f_f000u64) by (bit_vector);
    assert((u64::MAX >> 34u64) & (u64::MAX << 12u64) == 0x3fff_f000u64) by (bit_vector);
}

/// What the IOMMU's walk tests of a present entry that hv writes at `level`: a page sets no
/// reserved bit and no bit of 58:57, its address is aligned to its size, and it grants its own
/// rights; a table reference sets no reserved bit, names the level just below, and grants both
/// rights (§2.2.3).
proof fn lemma_walk_entry(entry: u64, level: nat)
    requires
        1 <= level <= 4,
        wf(entry, level),
        bit(entry, 0),
    ensures
        match interp(entry, level) {
            Entry::Page { addr, attrs } => {
                &&& bits(entry, 11, 9) == 0 && level <= 3
                &&& entry & mask(58, 57) == 0 && entry & mask(56, 52) == 0
                &&& level > 1 ==> entry & mask((PageSize::from_level(level).shift() - 1) as u64, 12)
                    == 0
                &&& io_entry_perms(entry) == (Perms {
                    read: attrs.read,
                    write: attrs.write,
                    execute: false,
                })
            },
            Entry::Table { addr } => {
                &&& 2 <= level && bits(entry, 11, 9) == level - 1
                &&& entry & mask(60, 52) == 0
                &&& io_entry_perms(entry) == (Perms { read: true, write: true, execute: false })
                &&& addr % 0x1000 == 0 && addr < MAX_PHYS
            },
            Entry::Absent => false,
        },
{
    lemma_entry_bits(entry);
    lemma_masks();
    lemma_walk_masks();
    if bits(entry, 11, 9) == 0 && level <= 3 {
        let bits = page_bits(level);
        assert(entry & 0x07f0_0000_0000_0000u64 == 0) by (bit_vector)
            requires
                entry & !bits == 0,
                bits == 0x600f_ffff_ffff_f001u64 || bits == 0x600f_ffff_ffe0_0001u64 || bits
                    == 0x600f_ffff_c000_0001u64,
        ;
        assert(entry & 0x0600_0000_0000_0000u64 == 0 && entry & 0x01f0_0000_0000_0000u64 == 0)
            by (bit_vector)
            requires
                entry & 0x07f0_0000_0000_0000u64 == 0,
        ;
        if level == 2 {
            assert(entry & 0x1f_f000u64 == 0) by (bit_vector)
                requires
                    entry & !0x600f_ffff_ffe0_0001u64 == 0,
            ;
        } else if level == 3 {
            assert(entry & 0x3fff_f000u64 == 0) by (bit_vector)
                requires
                    entry & !0x600f_ffff_c000_0001u64 == 0,
            ;
        }
    } else {
        assert(entry & 0x1ff0_0000_0000_0000u64 == 0 && (entry & 0x000f_ffff_ffff_f000u64) % 0x1000
            == 0 && entry & 0x000f_ffff_ffff_f000u64 < 0x10_0000_0000_0000u64) by (bit_vector)
            requires
                entry & !0x600f_ffff_ffff_fe01u64 == 0,
        ;
    }
}

/// Entry `i` of a walk through the table at `table`, 4-KByte-aligned and below 2^52, lies at
/// `table` plus 8 * i.
proof fn lemma_entry_addr(table: u64, addr: u64, level: nat)
    requires
        table % 0x1000 == 0,
        table < MAX_PHYS,
        1 <= level <= 4,
    ensures
        entry_addr(table, addr, level) == table | (table_index(addr, level) << 3),
{
    lemma_address_masks();
    assert(table & 0x000f_ffff_ffff_f000u64 == table) by (bit_vector)
        requires
            table % 0x1000 == 0,
            table < 0x10_0000_0000_0000,
    ;
}

/// The IOMMU's walk of `addr` from a table of hv's at `level`, after entries that granted
/// `perms`, finds what the view's walk finds, and reads only well-formed, inert entries (§2.2.3,
/// `amdvi`'s `walk_well_formed` and `walk_inert`). The view's walk must read only well-formed
/// entries, of tables at most 4 levels deep, and the IOMMU must support 4 levels (HATS).
pub proof fn lemma_walk_from(
    pm: PhysMem,
    regs: AmdViRegs,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    addr: u64,
    perms: Perms,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<AmdIo>(mem, table, level, addr, max_leaf, max_phys),
        agrees(pm, mem),
        level <= 4,
        max_phys <= MAX_PHYS,
        4 <= regs.hats_levels,
    ensures
        io_walk_from(pm, regs, addr, level, table, perms) == translation(
            walk::<AmdIo>(mem, table, level, addr),
            perms,
        ),
        walk_well_formed(pm, regs, addr, level, table),
        walk_inert(pm, regs, addr, level, table),
    decreases level,
{
    let i = table_index(addr, level);
    let e = mem[table][i as int];
    lemma_index(addr, level);
    lemma_entry_addr(table, addr, level);
    assert(pm(entry_addr(table, addr, level)) == e);
    lemma_entry_bits(e);
    match interp(e, level) {
        Entry::Absent => {
            assert(e == 0);
            assert(0u64 & 0x2000_0000_0000_0000u64 == 0 && 0u64 & 0x4000_0000_0000_0000u64 == 0
                && 0u64 & 0xe00u64 == 0) by (bit_vector);
        },
        Entry::Table { addr: next } => {
            lemma_walk_entry(e, level);
            let up = perms.and(io_entry_perms(e));
            lemma_walk_from(pm, regs, mem, next, (level - 1) as nat, addr, up, max_leaf, max_phys);
            if let Some(l) = walk::<AmdIo>(mem, next, (level - 1) as nat, addr) {
                let p = Perms { read: l.attrs.read, write: l.attrs.write, execute: false };
                assert(up.and(p) == perms.and(p));
            }
        },
        Entry::Page { .. } => {
            lemma_walk_entry(e, level);
        },
    }
}

/// The IOMMU translates every address through hv's 4-level I/O page tables `t` as their view says,
/// from a device table entry with Mode 4 and `t`'s root, and faults at every address from 2^48
/// up; every walk reads only well-formed, inert entries.
pub proof fn lemma_walk<M: TableMem>(
    t: &PageTable<AmdIo, M>,
    pm: PhysMem,
    regs: AmdViRegs,
    d: Dte,
    addr: u64,
)
    requires
        t.wf(),
        agrees(pm, t.contents()),
        t.spec_levels() == 4,
        t.spec_max_phys() <= MAX_PHYS,
        4 <= regs.hats_levels,
        dte_mode(d) == 4,
        d.lo & mask(51, 12) == t.spec_root(),
    ensures
        io_walk(pm, regs, d, addr) == if addr >> 48u64 != 0 {
            IoWalk::Fault
        } else {
            translation(t@(addr), dte_perms(d))
        },
        walk_well_formed(pm, regs, addr, 4, t.spec_root()),
        walk_inert(pm, regs, addr, 4, t.spec_root()),
{
    t.lemma_walk_wf(addr);
    let root = t.spec_root();
    lemma_walk_from(
        pm,
        regs,
        t.contents(),
        root,
        4,
        addr,
        dte_perms(d),
        t.spec_max_leaf() as nat,
        t.spec_max_phys(),
    );
}

/// The device table entry `d`, with Mode 4 and the root of hv's I/O page tables `t`, has
/// well-formed tables whose absent entries are inert (`amdvi`'s `tables_well_formed` and
/// `nonpresent_inert`), as `domain_tables_ok` asks of each entry of the domain. Its third
/// conjunct, `walks`, comes from the entry itself (`dte::proofs::lemma_entry`) and from HATS of 4
/// levels or more, which the IOMMUs' bring-up is to require.
pub proof fn lemma_tables_ok<M: TableMem>(
    t: &PageTable<AmdIo, M>,
    pm: PhysMem,
    regs: AmdViRegs,
    d: Dte,
)
    requires
        t.wf(),
        agrees(pm, t.contents()),
        t.spec_levels() == 4,
        t.spec_max_phys() <= MAX_PHYS,
        4 <= regs.hats_levels,
        dte_mode(d) == 4,
        d.lo & mask(51, 12) == t.spec_root(),
    ensures
        tables_well_formed(pm, regs, d),
        nonpresent_inert(pm, regs, d),
{
    assert forall|addr: u64| #[trigger]
        walk_well_formed(pm, regs, addr, dte_mode(d) as nat, d.lo & mask(51, 12)) by {
        lemma_walk(t, pm, regs, d, addr);
    }
    assert forall|addr: u64| #[trigger]
        walk_inert(pm, regs, addr, dte_mode(d) as nat, d.lo & mask(51, 12)) by {
        lemma_walk(t, pm, regs, d, addr);
    }
}

/// The IOMMU's walk of `addr` from a table of hv's at `level`, after entries that granted
/// `perms`, reaches in memory `pn` every page directory entry `c` that it reaches in memory `pm`
/// (`amdvi::cache`'s `walk_reaches`). Here `pm` holds the tables `old`, `pn` holds the tables
/// `new`, and `new` keeps the entries of `old` that reference tables on the walk, so the walk
/// reads the same entries in both memories down to `c`.
pub proof fn lemma_reaches_kept(
    pm: PhysMem,
    pn: PhysMem,
    regs: AmdViRegs,
    old: Map<u64, Seq<u64>>,
    new: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    addr: u64,
    perms: Perms,
    c: PdeCached,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<AmdIo>(old, table, level, addr, max_leaf, max_phys),
        keeps_tables::<AmdIo>(old, new, table, level, addr),
        agrees(pm, old),
        agrees(pn, new),
        level <= 4,
        max_phys <= MAX_PHYS,
        walk_reaches(pm, regs, addr, level, table, perms, c),
    ensures
        walk_reaches(pn, regs, addr, level, table, perms, c),
    decreases level,
{
    let i = table_index(addr, level);
    let e = old[table][i as int];
    lemma_index(addr, level);
    lemma_entry_addr(table, addr, level);
    assert(pm(entry_addr(table, addr, level)) == e);
    lemma_entry_bits(e);
    assert(interp(e, level) is Table);
    assert(pn(entry_addr(table, addr, level)) == e);
    if level != c.level {
        lemma_reaches_kept(
            pm,
            pn,
            regs,
            old,
            new,
            e & mask(51, 12),
            (level - 1) as nat,
            addr,
            perms.and(io_entry_perms(e)),
            c,
            max_leaf,
            max_phys,
        );
    }
}

/// The IOMMU's walk of `addr` through hv's 4-level I/O page tables `t`, from a device table
/// entry's root, reaches in memory `pn` every page directory entry `c` that it reaches in memory
/// `pm`, which holds `t`'s tables. `pn` holds the tables `new`, which keep the entries of `t` that
/// reference tables on the walk.
pub proof fn lemma_reaches<M: TableMem>(
    t: &PageTable<AmdIo, M>,
    new: Map<u64, Seq<u64>>,
    pm: PhysMem,
    pn: PhysMem,
    regs: AmdViRegs,
    addr: u64,
    c: PdeCached,
)
    requires
        t.wf(),
        t.spec_levels() == 4,
        t.spec_max_phys() <= MAX_PHYS,
        keeps_tables::<AmdIo>(t.contents(), new, t.spec_root(), 4, addr),
        agrees(pm, t.contents()),
        agrees(pn, new),
        walk_reaches(pm, regs, addr, 4, t.spec_root(), Perms::all(), c),
    ensures
        walk_reaches(pn, regs, addr, 4, t.spec_root(), Perms::all(), c),
{
    t.lemma_walk_wf(addr);
    lemma_reaches_kept(
        pm,
        pn,
        regs,
        t.contents(),
        new,
        t.spec_root(),
        4,
        addr,
        Perms::all(),
        c,
        t.spec_max_leaf() as nat,
        t.spec_max_phys(),
    );
}

} // verus!
