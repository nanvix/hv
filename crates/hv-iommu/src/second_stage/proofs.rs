// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the format's encoding, what the hardware makes of the entries hv writes, and its
//! second-stage walk through hv's tables, which finds what their view says.

use hv_hwspec::addr::{Perms, PhysMem};
use hv_hwspec::bits::proofs::lemma_address_masks;
use hv_hwspec::bits::*;
use hv_hwspec::iotlb::{SsCached, ss_walk_reaches};
use hv_hwspec::table::{entry_addr, table_index};
use hv_hwspec::vtd::{
    VtdCaps, ss_entry_perms, ss_is_leaf, ss_present, ss_reserved_bit_set, ss_walk_from,
};
use hv_paging::format::{Entry, MAX_PHYS, page_size};
use hv_paging::mem::TableMem;
use hv_paging::table::PageTable;
use hv_paging::table::proofs::lemma_index;
use hv_paging::table::spec::{agrees, keeps_tables, walk, walk_wf};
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

/// Entry `i` of a walk through the table at `table`, 4-KByte-aligned and below 2^52, lies at
/// `table` plus 8 * i, and the low bits of a pointer to the table don't move it.
proof fn lemma_entry_addr(table: u64, addr: u64, level: nat)
    requires
        table % 0x1000 == 0,
        table < MAX_PHYS,
        1 <= level <= 4,
    ensures
        entry_addr(table, addr, level) == table | (table_index(addr, level) << 3),
        entry_addr(table | 1, addr, level) == entry_addr(table, addr, level),
{
    lemma_address_masks();
    assert(table & 0x000f_ffff_ffff_f000u64 == table && (table | 1) & 0x000f_ffff_ffff_f000u64
        == table) by (bit_vector)
        requires
            table % 0x1000 == 0,
            table < 0x10_0000_0000_0000,
    ;
}

/// A well-formed present entry that references a table or a page below 2^HAW sets no bit at or
/// above HAW.
proof fn lemma_entry_below(entry: u64, level: nat, haw: u64)
    requires
        1 <= level <= 4,
        wf(entry, level),
        ss_present(entry),
        12 <= haw <= 52,
        match interp(entry, level) {
            Entry::Page { addr, .. } => addr < 1u64 << haw,
            Entry::Table { addr } => addr < 1u64 << haw,
            Entry::Absent => true,
        },
    ensures
        entry >> haw == 0,
{
    lemma_entry_bits(entry);
    lemma_address_masks();
    let a = entry & 0x000f_ffff_ffff_f000u64;
    if !ss_is_leaf(entry, level) || level == 1 {
        assert(entry & !0x000f_ffff_ffff_f083u64 == 0) by (bit_vector)
            requires
                entry & !0x000f_ffff_ffff_f003u64 == 0,
        ;
    } else if level == 2 {
        assert(entry & !0x000f_ffff_ffff_f083u64 == 0 && entry & 0x000f_ffff_ffe0_0000u64 == a)
            by (bit_vector)
            requires
                entry & !0x000f_ffff_ffe0_0083u64 == 0,
                a == entry & 0x000f_ffff_ffff_f000u64,
        ;
    } else {
        assert(entry & !0x000f_ffff_ffff_f083u64 == 0 && entry & 0x000f_ffff_c000_0000u64 == a)
            by (bit_vector)
            requires
                entry & !0x000f_ffff_c000_0083u64 == 0,
                a == entry & 0x000f_ffff_ffff_f000u64,
        ;
    }
    assert(entry >> haw == 0) by (bit_vector)
        requires
            entry & !0x000f_ffff_ffff_f083u64 == 0,
            entry & 0x000f_ffff_ffff_f000u64 < 1u64 << haw,
            12 <= haw <= 52,
    ;
}

/// Hardware's second-stage walk of `addr` from a table of hv's at `level`, after entries that
/// granted `perms`, finds what the view's walk finds (§3.7). The view's walk must read only
/// well-formed entries, which reference tables and pages below 2^HAW, of sizes that the unit
/// supports.
pub proof fn lemma_walk_from(
    pm: PhysMem,
    caps: VtdCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    addr: u64,
    perms: Perms,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<SecondStage>(mem, table, level, addr, max_leaf, max_phys),
        agrees(pm, mem),
        level <= 4,
        12 <= caps.haw <= 52,
        max_phys <= 1u64 << caps.haw,
        max_leaf >= 2 ==> caps.page_2m,
        max_leaf >= 3 ==> caps.page_1g,
    ensures
        ss_walk_from(pm, caps, addr, level, table, perms) == translation(
            walk::<SecondStage>(mem, table, level, addr),
            perms,
        ),
    decreases level,
{
    let i = table_index(addr, level);
    let e = mem[table][i as int];
    let haw = caps.haw;
    assert(1u64 << haw <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            haw <= 52,
    ;
    lemma_index(addr, level);
    lemma_entry_addr(table, addr, level);
    assert(pm(entry_addr(table, addr, level)) == e);
    match interp(e, level) {
        Entry::Absent => {},
        Entry::Table { addr: next } => {
            assert(walk_wf::<SecondStage>(mem, next, (level - 1) as nat, addr, max_leaf, max_phys));
            assert(next < max_phys);
            lemma_entry_below(e, level, caps.haw);
            lemma_hardware_reads(caps, e, level);
            let up = perms.and(ss_entry_perms(e));
            lemma_walk_from(pm, caps, mem, next, (level - 1) as nat, addr, up, max_leaf, max_phys);
            if let Some(l) = walk::<SecondStage>(mem, next, (level - 1) as nat, addr) {
                let p = Perms { read: l.attrs.read, write: l.attrs.write, execute: false };
                assert(up.and(p) == perms.and(p));
            }
        },
        Entry::Page { .. } => {
            lemma_entry_below(e, level, caps.haw);
            lemma_hardware_reads(caps, e, level);
        },
    }
}

/// A unit translates every address through hv's 4-level second-stage tables as their view says,
/// from the pointer that a context entry holds: the root with its low bits set as the entry sets
/// them.
pub proof fn lemma_walk<M: TableMem>(
    t: &PageTable<SecondStage, M>,
    pm: PhysMem,
    caps: VtdCaps,
    addr: u64,
)
    requires
        t.wf(),
        agrees(pm, t.contents()),
        t.spec_levels() == 4,
        12 <= caps.haw <= 52,
        t.spec_max_phys() <= 1u64 << caps.haw,
        t.spec_max_leaf() >= 2 ==> caps.page_2m,
        t.spec_max_leaf() >= 3 ==> caps.page_1g,
    ensures
        ss_walk_from(pm, caps, addr, 4, t.spec_root() | 1, Perms::all()) == translation(
            t@(addr),
            Perms::all(),
        ),
{
    t.lemma_walk_wf(addr);
    let root = t.spec_root();
    let max_leaf = t.spec_max_leaf() as nat;
    let max_phys = t.spec_max_phys();
    let haw = caps.haw;
    assert(1u64 << haw <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            haw <= 52,
    ;
    lemma_walk_from(pm, caps, t.contents(), root, 4, addr, Perms::all(), max_leaf, max_phys);
    lemma_entry_addr(root, addr, 4);
    assert(ss_walk_from(pm, caps, addr, 4, root | 1, Perms::all()) == ss_walk_from(
        pm,
        caps,
        addr,
        4,
        root,
        Perms::all(),
    ));
}

/// Hardware's walk of `addr` from a table of hv's at `level`, after entries that granted
/// `perms`, reaches in memory `pn` every paging-structure entry `c` that it reaches in memory
/// `pm`. Here `pm` holds the tables `old`, `pn` holds the tables `new`, and `new` keeps the
/// entries of `old` that reference tables on the walk, so the walk reads the same entries in
/// both memories down to `c`.
pub proof fn lemma_reaches_kept(
    pm: PhysMem,
    pn: PhysMem,
    caps: VtdCaps,
    old: Map<u64, Seq<u64>>,
    new: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    addr: u64,
    perms: Perms,
    c: SsCached,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<SecondStage>(old, table, level, addr, max_leaf, max_phys),
        keeps_tables::<SecondStage>(old, new, table, level, addr),
        agrees(pm, old),
        agrees(pn, new),
        level <= 4,
        max_phys <= MAX_PHYS,
        ss_walk_reaches(pm, caps, addr, level, table, perms, c),
    ensures
        ss_walk_reaches(pn, caps, addr, level, table, perms, c),
    decreases level,
{
    let i = table_index(addr, level);
    let e = old[table][i as int];
    lemma_index(addr, level);
    lemma_entry_addr(table, addr, level);
    assert(pm(entry_addr(table, addr, level)) == e);
    assert(pn(entry_addr(table, addr, level)) == e);
    if level != c.level {
        lemma_reaches_kept(
            pm,
            pn,
            caps,
            old,
            new,
            e & mask(51, 12),
            (level - 1) as nat,
            addr,
            perms.and(ss_entry_perms(e)),
            c,
            max_leaf,
            max_phys,
        );
    }
}

/// A unit's walk of `addr` through hv's 4-level tables `t`, from the pointer that a context
/// entry holds, reaches in memory `pn` every paging-structure entry `c` that it reaches in
/// memory `pm`, which holds `t`'s tables. `pn` holds the tables `new`, which keep the entries of
/// `t` that reference tables on the walk.
pub proof fn lemma_reaches<M: TableMem>(
    t: &PageTable<SecondStage, M>,
    new: Map<u64, Seq<u64>>,
    pm: PhysMem,
    pn: PhysMem,
    caps: VtdCaps,
    addr: u64,
    c: SsCached,
)
    requires
        t.wf(),
        t.spec_levels() == 4,
        t.spec_max_phys() <= MAX_PHYS,
        keeps_tables::<SecondStage>(t.contents(), new, t.spec_root(), 4, addr),
        agrees(pm, t.contents()),
        agrees(pn, new),
        ss_walk_reaches(pm, caps, addr, 4, t.spec_root() | 1, Perms::all(), c),
    ensures
        ss_walk_reaches(pn, caps, addr, 4, t.spec_root() | 1, Perms::all(), c),
{
    t.lemma_walk_wf(addr);
    let root = t.spec_root();
    lemma_entry_addr(root, addr, 4);
    assert(ss_walk_reaches(pm, caps, addr, 4, root | 1, Perms::all(), c) == ss_walk_reaches(
        pm,
        caps,
        addr,
        4,
        root,
        Perms::all(),
        c,
    ));
    lemma_reaches_kept(
        pm,
        pn,
        caps,
        t.contents(),
        new,
        root,
        4,
        addr,
        Perms::all(),
        c,
        t.spec_max_leaf() as nat,
        t.spec_max_phys(),
    );
    assert(ss_walk_reaches(pn, caps, addr, 4, root | 1, Perms::all(), c) == ss_walk_reaches(
        pn,
        caps,
        addr,
        4,
        root,
        Perms::all(),
        c,
    ));
}

} // verus!
