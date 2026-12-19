// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The identity domain on AMD-Vi (M8; docs/architecture/boot.md, "AMD-Vi first"), in hv-hwspec's
//! `amdvi` terms: what an IOMMU finds through a device table entry with the domain's root, that
//! the tables are well formed with inert absent entries, and that a walk keeps reaching the page
//! directory entries that it reached while the tables keep them.

use hv_hwspec::addr::{Perms, PhysMem};
use hv_hwspec::amdvi::cache::proofs::{nonpresent_inert, tables_well_formed};
use hv_hwspec::amdvi::cache::{PdeCached, walk_reaches};
use hv_hwspec::amdvi::{AmdViRegs, Dte, IoWalk, dte_mode, dte_perms, io_walk};
use hv_hwspec::bits::mask;
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::proofs::lemma_walk_leaf;
use hv_paging::table::spec::{agrees, low};
use vstd::prelude::*;

use super::{Domain, proofs, spec};
use crate::amdvi::io_table::AmdIo;
use crate::amdvi::io_table::proofs::{lemma_reaches, lemma_tables_ok, lemma_walk};

verus! {

impl<M: TableMem, A: FrameAlloc> Domain<AmdIo, M, A> {
    /// An IOMMU that reads the tables from physical memory `pm`, through a device table entry `d`
    /// with Mode 4, the domain's root, and IR and IW set, translates each address below 2^48 to
    /// itself, with read and write permission, if the domain maps its frame, and faults otherwise,
    /// as at every address from 2^48 up (§2.2.3). The IOMMU walks 4 levels (HATS).
    pub proof fn lemma_hardware(&self, pm: PhysMem, regs: AmdViRegs, d: Dte, addr: u64)
        requires
            self.wf(),
            agrees(pm, self.contents()),
            4 <= regs.hats_levels,
            dte_mode(d) == 4,
            d.lo & mask(51, 12) == self.spec_root(),
            dte_perms(d) == (Perms { read: true, write: true, execute: false }),
        ensures
            match io_walk(pm, regs, d, addr) {
                IoWalk::Translated(t) => {
                    &&& addr < 0x1_0000_0000_0000
                    &&& self.mapped().contains(addr as nat / 0x1000)
                    &&& t.perms == (Perms { read: true, write: true, execute: false })
                    &&& t.page | t.size.offset(addr) == addr
                },
                IoWalk::Fault => addr >= 0x1_0000_0000_0000 || !self.mapped().contains(
                    addr as nat / 0x1000,
                ),
                IoWalk::Open => false,
            },
    {
        lemma_walk(&self.table, pm, regs, d, addr);
        if addr < 0x1_0000_0000_0000 {
            assert(addr >> 48u64 == 0) by (bit_vector)
                requires
                    addr < 0x1_0000_0000_0000u64,
            ;
            proofs::lemma_frame_of(addr);
            let f = low(addr) / 0x1000;
            assert(low(addr) == addr) by (bit_vector)
                requires
                    addr < 0x1_0000_0000_0000u64,
            ;
            proofs::lemma_walk_page::<AmdIo>(
                self.table.contents(),
                self.table.spec_root(),
                4,
                addr,
                spec::frame_addr(f),
                1,
            );
            if let Some(leaf) = self.table@(addr) {
                assert(spec::identity(self.table@(addr), addr));
                self.table.lemma_walk_wf(addr);
                lemma_walk_leaf::<AmdIo>(
                    self.table.contents(),
                    self.table.spec_root(),
                    4,
                    addr,
                    self.table.spec_max_leaf() as nat,
                    self.table.spec_max_phys(),
                );
                proofs::lemma_page_offset(leaf.addr, addr, leaf.level as nat);
            }
        } else {
            assert(addr >> 48u64 != 0) by (bit_vector)
                requires
                    addr >= 0x1_0000_0000_0000u64,
            ;
        }
    }

    /// The tables that a device table entry `d` with Mode 4 and the domain's root walks are well
    /// formed, and their absent entries inert (`amdvi`'s `tables_well_formed` and
    /// `nonpresent_inert`), in physical memory `pm` that holds them.
    pub proof fn lemma_tables_ok(&self, pm: PhysMem, regs: AmdViRegs, d: Dte)
        requires
            self.wf(),
            agrees(pm, self.contents()),
            4 <= regs.hats_levels,
            dte_mode(d) == 4,
            d.lo & mask(51, 12) == self.spec_root(),
        ensures
            tables_well_formed(pm, regs, d),
            nonpresent_inert(pm, regs, d),
    {
        lemma_tables_ok(&self.table, pm, regs, d);
    }

    /// An IOMMU's walk of `addr` from the domain's root reaches in memory `pn`, which holds the
    /// tables of `new`, every page directory entry `c` that it reaches in memory `pm`, which holds
    /// the domain's tables, if `new` keeps them (`amdvi::cache`'s `walk_reaches`).
    pub proof fn lemma_reaches(
        &self,
        new: &Self,
        pm: PhysMem,
        pn: PhysMem,
        regs: AmdViRegs,
        addr: u64,
        c: PdeCached,
    )
        requires
            self.wf(),
            self.kept_by(new),
            agrees(pm, self.contents()),
            agrees(pn, new.contents()),
            walk_reaches(pm, regs, addr, 4, self.spec_root(), Perms::all(), c),
        ensures
            walk_reaches(pn, regs, addr, 4, self.spec_root(), Perms::all(), c),
    {
        lemma_reaches(&self.table, new.contents(), pm, pn, regs, addr, c);
    }
}

} // verus!
