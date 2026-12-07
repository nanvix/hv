// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the entry that hv writes is the root identity domain's, as `amdvi` reads it, and an
//! IOMMU that reads hv's device table finds that entry for every DeviceID.

use hv_hwspec::addr::{Perms, PhysMem};
use hv_hwspec::amdvi::*;
use hv_hwspec::bits::*;
use hv_paging::mem::TableMem;
use hv_paging::table::spec::agrees;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::prelude::*;

use super::spec::*;
use super::{DOMAIN, DevTab, FRAMES};
use crate::amdvi::regs::spec::{dev_tab, lemma_dev_tab};

verus! {

/// The masks of the entry's fields that `amdvi` reads.
proof fn lemma_masks()
    ensures
        mask(11, 9) == 0xe00u64,
        mask(15, 0) == 0xffffu64,
        mask(36, 35) == 0x18_0000_0000u64,
        mask(41, 40) == 0x300_0000_0000u64,
        mask(8, 2) == 0x1fcu64,
        mask(60, 52) == 0x1ff0_0000_0000_0000u64,
        mask(63, 63) == 0x8000_0000_0000_0000u64,
        mask(31, 16) == 0xffff_0000u64,
        mask(63, 42) == 0xffff_fc00_0000_0000u64,
{
    assert(mask(11, 9) == (u64::MAX >> 52u64) & (u64::MAX << 9u64));
    assert(mask(15, 0) == (u64::MAX >> 48u64) & (u64::MAX << 0u64));
    assert(mask(36, 35) == (u64::MAX >> 27u64) & (u64::MAX << 35u64));
    assert(mask(41, 40) == (u64::MAX >> 22u64) & (u64::MAX << 40u64));
    assert(mask(8, 2) == (u64::MAX >> 55u64) & (u64::MAX << 2u64));
    assert(mask(60, 52) == (u64::MAX >> 3u64) & (u64::MAX << 52u64));
    assert(mask(63, 63) == (u64::MAX >> 0u64) & (u64::MAX << 63u64));
    assert(mask(31, 16) == (u64::MAX >> 32u64) & (u64::MAX << 16u64));
    assert(mask(63, 42) == (u64::MAX >> 0u64) & (u64::MAX << 42u64));
    assert((u64::MAX >> 52u64) & (u64::MAX << 9u64) == 0xe00u64) by (bit_vector);
    assert((u64::MAX >> 48u64) & (u64::MAX << 0u64) == 0xffffu64) by (bit_vector);
    assert((u64::MAX >> 27u64) & (u64::MAX << 35u64) == 0x18_0000_0000u64) by (bit_vector);
    assert((u64::MAX >> 22u64) & (u64::MAX << 40u64) == 0x300_0000_0000u64) by (bit_vector);
    assert((u64::MAX >> 55u64) & (u64::MAX << 2u64) == 0x1fcu64) by (bit_vector);
    assert((u64::MAX >> 3u64) & (u64::MAX << 52u64) == 0x1ff0_0000_0000_0000u64) by (bit_vector);
    assert((u64::MAX >> 0u64) & (u64::MAX << 63u64) == 0x8000_0000_0000_0000u64) by (bit_vector);
    assert((u64::MAX >> 32u64) & (u64::MAX << 16u64) == 0xffff_0000u64) by (bit_vector);
    assert((u64::MAX >> 0u64) & (u64::MAX << 42u64) == 0xffff_fc00_0000_0000u64) by (bit_vector);
}

/// The entry sends its device to the root identity domain, through I/O page tables whose root is
/// at `root`: V and TV set, Mode 4, IR and IW set, DomainID `DOMAIN`, I and EX clear, IoCtl 00b,
/// SysMgt `sysmgt`, SD clear, and no field that the model leaves open.
pub proof fn lemma_entry(root: u64, sysmgt: u64)
    requires
        root & 0xfff == 0,
        root < 0x10_0000_0000_0000,
        sysmgt <= 3,
    ensures
        ({
            let d = entry(root, sysmgt);
            &&& dte_v(d) && dte_tv(d) && dte_mode(d) == 4
            &&& d.lo & mask(51, 12) == root
            &&& dte_perms(d) == (Perms { read: true, write: true, execute: false })
            &&& dte_domain(d) == DOMAIN as u64 && !dte_iotlb(d) && dte_ioctl(d) == 0 && !dte_ex(d)
            &&& dte_sysmgt(d) == sysmgt && !dte_sd(d) && !dte_unmodeled(d)
        }),
{
    lemma_masks();
    hv_hwspec::bits::proofs::lemma_address_masks();
    let l = root | 0x6000_0000_0000_0803u64;
    let h = (sysmgt << 40u64) | 1u64;
    assert(hi(sysmgt) == h);
    assert(l & (1u64 << 0u64) != 0 && l & (1u64 << 1u64) != 0 && (l & 0xe00u64) >> 9u64 == 4u64 && l
        & 0x000f_ffff_ffff_f000u64 == root && l & (1u64 << 61u64) != 0 && l & (1u64 << 62u64) != 0
        && l & (0x1fcu64 | 0x1ff0_0000_0000_0000u64 | 0x8000_0000_0000_0000u64) == 0)
        by (bit_vector)
        requires
            l == root | 0x6000_0000_0000_0803u64,
            root & 0xfff == 0,
            root < 0x10_0000_0000_0000,
    ;
    assert((h & 0xffffu64) >> 0u64 == 1u64 && h & (1u64 << 32u64) == 0 && (h & 0x18_0000_0000u64)
        >> 35u64 == 0 && h & (1u64 << 39u64) == 0 && (h & 0x300_0000_0000u64) >> 40u64 == sysmgt
        && h & (1u64 << 38u64) == 0 && h & (0xffff_0000u64 | 0xffff_fc00_0000_0000u64) == 0)
        by (bit_vector)
        requires
            h == (sysmgt << 40u64) | 1u64,
            sysmgt <= 3,
    ;
}

impl<M: TableMem> DevTab<M> {
    /// The table's base is 4-KByte aligned, its frames lie below 2^52, and its memory holds them
    /// and no other frame.
    pub proof fn lemma_frames(&self, root: u64, sysmgt: Seq<u8>)
        requires
            self.holds(root, sysmgt),
        ensures
            self.spec_base() & 0xfff == 0,
            self.spec_base() <= 0x10_0000_0000_0000 - FRAMES * 0x1000,
            forall|t: u64| #[trigger]
                self.contents().contains_key(t) ==> among(self.spec_base(), FRAMES as int, t),
    {
    }

    /// An IOMMU that reads the device table from physical memory `pm`, which holds it, through
    /// registers `regs` whose device table base register describes it (`regs::dev_tab`), finds for
    /// every DeviceID `i` the entry that sends it to the root identity domain at `root`, with
    /// SysMgt `sysmgt[i]` (§2.2.2): the table's `FRAMES` frames hold all 64K entries.
    pub proof fn lemma_dte(&self, pm: PhysMem, regs: AmdViRegs, root: u64, sysmgt: Seq<u8>)
        requires
            self.holds(root, sysmgt),
            agrees(pm, self.contents()),
            regs.dev_tab == dev_tab(self.spec_base()),
        ensures
            forall|i: u16| #[trigger]
                dte(pm, regs, i) == Some(entry(root, sysmgt[i as int] as u64)),
    {
        let r = regs.dev_tab;
        lemma_dev_tab(self.base);
        hv_hwspec::bits::proofs::lemma_address_masks();
        assert(mask(8, 0) == (u64::MAX >> 55u64) & (u64::MAX << 0u64));
        assert((r & ((u64::MAX >> 55u64) & (u64::MAX << 0u64))) >> 0u64 == r & 0x1ff)
            by (bit_vector);
        assert forall|i: u16| #[trigger]
            dte(pm, regs, i) == Some(entry(root, sysmgt[i as int] as u64)) by {
            self.lemma_dte_at(pm, regs, root, sysmgt, i);
        }
    }

    /// DeviceID `i`'s entry is entry `i % 128` of the table's frame `i / 128`, the 32 bytes at
    /// `base + 32 * i`, whose first two words hold its bits 127:0.
    proof fn lemma_dte_at(&self, pm: PhysMem, regs: AmdViRegs, root: u64, sysmgt: Seq<u8>, i: u16)
        requires
            self.holds(root, sysmgt),
            agrees(pm, self.contents()),
            regs.dev_tab & mask(51, 12) == self.base,
            dev_tab_entries(regs) == 0x1_0000,
        ensures
            dte(pm, regs, i) == Some(entry(root, sysmgt[i as int] as u64)),
    {
        let base = self.base;
        let (k, j) = (i as int / 128, i as int % 128);
        lemma_fundamental_div_mod(i as int, 128);
        assert(holds_slot(self.mem.contents(), base, k, j, root, sysmgt[k * 128 + j] as u64));
        let t = frame(base, k);
        let (ku, ju) = (k as u64, j as u64);
        let (w0, w1) = ((4 * j) as u64, (4 * j + 1) as u64);
        assert(t == base + ku * 0x1000);
        assert(t | (w0 << 3u64) == (t + 32 * ju) as u64 && t | (w1 << 3u64) == (t + 32 * ju
            + 8) as u64) by (bit_vector)
            requires
                t == base + ku * 0x1000,
                base & 0xfff == 0,
                base <= 0x10_0000_0000_0000 - 0x20_0000,
                ku < 512,
                ju < 128,
                w0 == 4 * ju,
                w1 == 4 * ju + 1,
        ;
        assert(self.contents()[t][w0 as int] == lo(root));
        assert(self.contents()[t][w1 as int] == hi(sysmgt[i as int] as u64));
    }
}

} // verus!
