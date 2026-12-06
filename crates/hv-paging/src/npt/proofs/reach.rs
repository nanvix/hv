// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hardware's nested walk reads and reaches in physical memory that holds a memory of hv's
//! NPT tables, for T4's cache model, as `ept::proofs` says of EPT's walk: the entry at each level
//! (`lemma_read`); the walk from N_CR3 (`lemma_walk_mem`); walks in two physical memories that hold
//! the same tables (`lemma_walk_from_agree`, `lemma_reaches_agree`); every address that a nested
//! mapping covers (`lemma_reaches_covered`); and the table that a cached link references
//! (`lemma_reaches_table`).

use vstd::prelude::*;

use hv_hwspec::addr::{Perms, PhysAddr, PhysMem};
use hv_hwspec::bits::mask;
use hv_hwspec::svm::npt::{
    NptCaps, npt_entry_perms, npt_is_leaf, npt_levels, npt_present, npt_reserved, npt_walk,
    npt_walk_from,
};
use hv_hwspec::svm::tlb::proofs::lemma_npt_reaches;
use hv_hwspec::svm::tlb::{NestedCached, npt_walk_reaches};
use hv_hwspec::table::{entry_addr, level_shift, table_index};
use hv_hwspec::tlb::proofs::lemma_prefix_above;

use super::super::spec::{interp, walk_result};
use super::super::{Attrs, Npt};
use super::{lemma_hw_entry, lemma_walk_from};
use crate::format::Entry;
use crate::table::spec::{agrees, visits, walk, walk_wf};

verus! {

/// The entry of `mem` that hardware reads at `level` on the nested walk of `gpa` from `table`, in
/// any physical memory that holds `mem`'s tables, and what it means there.
pub(crate) proof fn lemma_read(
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
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
    ensures
        pm(entry_addr(table, gpa, level)) == mem[table][table_index(gpa, level) as int],
        ({
            let e = mem[table][table_index(gpa, level) as int];
            &&& npt_present(e) == !(interp(e, level) is Absent)
            &&& npt_present(e) ==> !npt_reserved(caps, e, level) && npt_is_leaf(e, level) == (
            interp(e, level) is Page)
            &&& interp(e, level) matches Entry::Table { addr } ==> npt_entry_perms(caps, e)
                == Perms::all() && e & mask(51, 12) == addr && walk_wf::<Npt>(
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
    let m = caps.phys_width;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    crate::table::proofs::lemma_index(gpa, level);
    crate::x64::proofs::lemma_entry_addr(table, gpa, level);
    if let Entry::Table { addr } = interp(e, level) {
        assert(walk_wf::<Npt>(mem, addr, (level - 1) as nat, gpa, max_leaf, max_phys));
        assert(addr < max_phys);
    }
    lemma_hw_entry(e, level, caps, max_leaf, max_phys);
}

/// Hardware's 4-level nested walk of `gpa` under N_CR3 `ncr3`, in physical memory that holds
/// `mem`'s tables, finds what hv's walk of `mem` from the root that `ncr3` names finds, if that
/// walk reads only well-formed entries: `lemma_walk_from` for any memory of hv's tables, such as
/// one that a change passes through.
pub proof fn lemma_walk_mem(
    pm: PhysMem,
    caps: NptCaps,
    ncr3: u64,
    mem: Map<u64, Seq<u64>>,
    gpa: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        npt_levels(caps) == 4,
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
        walk_wf::<Npt>(mem, ncr3 & mask(51, 12), 4, gpa, max_leaf, max_phys),
        agrees(pm, mem),
    ensures
        npt_walk(pm, caps, ncr3, gpa) == walk_result(walk::<Npt>(mem, ncr3 & mask(51, 12), 4, gpa)),
{
    let root = ncr3 & mask(51, 12);
    lemma_walk_from(pm, caps, mem, root, 4, gpa, max_leaf, max_phys);
    hv_hwspec::bits::proofs::lemma_address_masks();
    assert(root & 0x000f_ffff_ffff_f000 == ncr3 & 0x000f_ffff_ffff_f000) by (bit_vector)
        requires
            root == ncr3 & 0x000f_ffff_ffff_f000,
    ;
    assert(entry_addr(ncr3, gpa, 4) == entry_addr(root, gpa, 4));
    assert(npt_walk_from(pm, caps, gpa, 4, ncr3, Perms::all()) == npt_walk_from(
        pm,
        caps,
        gpa,
        4,
        root,
        Perms::all(),
    ));
}

/// Hardware's nested walk of `gpa` from a table of `mem`, whose walk reads only well-formed
/// entries, ends the same in any two physical memories that hold `mem`'s tables.
pub proof fn lemma_walk_from_agree(
    pm: PhysMem,
    pm2: PhysMem,
    caps: NptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    perms: Perms,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Npt>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        agrees(pm2, mem),
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
    ensures
        npt_walk_from(pm, caps, gpa, level, table, perms) == npt_walk_from(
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
            perms.and(npt_entry_perms(caps, e)),
            max_leaf,
            max_phys,
        );
    }
}

/// A nested walk of `gpa` from a table of `mem` that reaches nested mapping `c` in one physical
/// memory that holds `mem`'s tables reaches it in any other.
pub proof fn lemma_reaches_agree(
    pm: PhysMem,
    pm2: PhysMem,
    caps: NptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    perms: Perms,
    c: NestedCached,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Npt>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        agrees(pm2, mem),
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
        npt_walk_reaches(pm, caps, gpa, level, table, perms, c),
    ensures
        npt_walk_reaches(pm2, caps, gpa, level, table, perms, c),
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
                perms.and(npt_entry_perms(caps, e)),
                c,
                max_leaf,
                max_phys,
            );
        }
    }
}

/// A nested walk that reaches nested mapping `c` for one address reaches it for every address
/// that `c` covers, as they select the same entries down to `c`'s.
pub proof fn lemma_reaches_covered(
    pm: PhysMem,
    caps: NptCaps,
    seen: u64,
    gpa: u64,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: NestedCached,
)
    requires
        npt_walk_reaches(pm, caps, seen, level, table, perms, c),
        level <= 5,
        c.prefix == gpa >> level_shift(c.level),
    ensures
        npt_walk_reaches(pm, caps, gpa, level, table, perms, c),
    decreases level,
{
    lemma_npt_reaches(pm, caps, seen, level, table, perms, c);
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
            perms.and(npt_entry_perms(caps, entry)),
            c,
        );
    }
}

/// A nested walk of `gpa` through `mem`'s tables that reaches cached link `c` goes on, in `mem`,
/// through the table that `c` references: hv's walk visits it, finds there what it finds from the
/// start, and reads only well-formed entries below it.
pub proof fn lemma_reaches_table(
    pm: PhysMem,
    caps: NptCaps,
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    gpa: u64,
    perms: Perms,
    c: NestedCached,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Npt>(mem, table, level, gpa, max_leaf, max_phys),
        agrees(pm, mem),
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
        npt_walk_reaches(pm, caps, gpa, level, table, perms, c),
        !npt_is_leaf(c.entry, c.level),
    ensures
        2 <= c.level <= level,
        interp(c.entry, c.level) == (Entry::Table::<Attrs> { addr: c.entry & mask(51, 12) }),
        walk_wf::<Npt>(mem, c.entry & mask(51, 12), (c.level - 1) as nat, gpa, max_leaf, max_phys),
        visits::<Npt>(mem, table, level, gpa, c.entry & mask(51, 12)),
        walk::<Npt>(mem, table, level, gpa) == walk::<Npt>(
            mem,
            c.entry & mask(51, 12),
            (c.level - 1) as nat,
            gpa,
        ),
    decreases level,
{
    lemma_npt_reaches(pm, caps, gpa, level, table, perms, c);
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
                perms.and(npt_entry_perms(caps, e)),
                c,
                max_leaf,
                max_phys,
            );
        } else {
            assert(visits::<Npt>(mem, addr, (level - 1) as nat, gpa, c.entry & mask(51, 12)));
        }
    }
}

} // verus!
