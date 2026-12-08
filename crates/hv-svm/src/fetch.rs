// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instruction at a guest's CS:RIP, which the backend fetches for the exits whose instruction
//! it decodes (docs/architecture/svm-events-and-paging.md, "Instruction lengths and operands
//! without next-RIP"). hv-guest's verified fetch does it, as the guest's own instruction fetch
//! could: through the segmentation and paging that the block's view holds, at the view's CPL, over
//! the guest-physical memory that a memory port reads at the block's nested root. Under nested
//! paging, the processor reads a PAE guest's four PDPTEs from memory as part of each walk, not when
//! CR3 is written (APM Vol. 2 §15.25.11), so the fetch reads them at CR3 too. hv-guest's walker
//! checks Intel's reserved bits, which ignore bit 8 of a PML4E or PML5E, where AMD reserves it, so
//! the fetch reads through such an entry. svm-events-and-paging.md's "Reserved bits" says why no
//! exit's handling rests on that.
//!
//! A port that reads through hv's write-back direct map reads a page only where its nested leaf's
//! memory type keeps that read coherent with the guest's own accesses (`readable_type`).

#[cfg(verus_keep_ghost)]
use hv_guest::fetch::MAX_INSTRUCTION_LEN;
use hv_guest::fetch::{CodeSegment, Fetched};
use hv_guest::memory::GpaReader;
use hv_guest::regs::{Features, Regs};
use hv_hwspec::addr::GuestPhysAddr;
#[cfg(verus_keep_ghost)]
use hv_hwspec::addr::PhysMem;
use hv_paging::nested::MemType;
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

use crate::bits::bit;
use crate::block::Block;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Read-only access to the guest-physical memory of the partitions whose VPs run under SVM, by the
/// root of each partition's nested tables, as hv's wiring gives it.
pub trait Port {
    /// The guest-physical memory of the partition whose nested root is `root`, by 8-byte word.
    spec fn mem(&self, root: u64) -> PhysMem;

    /// Whether the 8 bytes at the 8-byte-aligned guest-physical address `gpa` of the partition
    /// whose nested root is `root` can be read.
    spec fn readable(&self, root: u64, gpa: GuestPhysAddr) -> bool;

    /// Reads the 8 bytes at `gpa`, which is 8-byte aligned, of the partition whose nested root is
    /// `root`.
    fn read_u64(&self, root: u64, gpa: GuestPhysAddr) -> (v: Option<u64>)
        requires
            gpa & 7 == 0,
        ensures
            v is Some <==> self.readable(root, gpa),
            v matches Some(x) ==> x == self.mem(root)(gpa),
    ;
}

/// Whether a port that reads a partition's memory through hv's write-back direct map reads a page
/// whose nested leaf has type `memtype` (`Nested::memtype_of`): any type but write-combining,
/// uncacheable included, which every leaf of the root's NPT has while the root's MTRRs are off.
/// Under those leaves, the guest's accesses are of a cacheable type or CD, but for those through
/// its own WC type (`proofs::lemma_readable_type`): the caches keep cacheable accesses coherent
/// with hv's read, and CD and WC+ accesses probe every cache. Under a write-combining leaf, the
/// guest's write-back accesses would be WC, which doesn't probe the caches.
pub fn readable_type(memtype: Option<MemType>) -> (r: bool)
    ensures
        r == spec::readable_type(memtype),
{
    match memtype {
        Some(MemType::WriteCombining) | None => false,
        Some(_) => true,
    }
}

/// hv-guest's reader of one partition's guest-physical memory: `port` at nested root `root`.
pub struct Partition<'a, P: Port> {
    pub port: &'a P,
    pub root: u64,
}

impl<'a, P: Port> GpaReader for Partition<'a, P> {
    open spec fn mem(&self) -> PhysMem {
        self.port.mem(self.root)
    }

    open spec fn readable(&self, gpa: GuestPhysAddr) -> bool {
        self.port.readable(self.root, gpa)
    }

    fn read_u64(&self, gpa: GuestPhysAddr) -> (value: Option<u64>) {
        self.port.read_u64(self.root, gpa)
    }
}

/// The bytes of the instruction at the guest's CS:RIP in `block`'s view, as hv-guest fetches them
/// on a processor with `features`: for an instruction fetch at the view's CPL, through the guest's
/// segmentation and paging, over `port` at the block's nested root. They stop at the first byte
/// that hv can't fetch, as hv-guest's do.
pub fn fetch<P: Port>(block: &Block, port: &P, features: &Features) -> (r: Fetched)
    requires
        features.wf(),
    ensures
        r.len <= MAX_INSTRUCTION_LEN,
        forall|i: int|
            0 <= i < r.len ==> #[trigger] spec::byte(port, features@, block.guest(), i) == Some(
                r.bytes@[i],
            ),
        forall|i: int| r.len <= i < MAX_INSTRUCTION_LEN ==> r.bytes@[i] == 0,
        r.len < MAX_INSTRUCTION_LEN ==> spec::byte(
            port,
            features@,
            block.guest(),
            r.len as int,
        ) is None || spec::blocked(port, features@, block.guest(), r.len as int),
{
    let mem = Partition { port, root: block.nested_root() };
    let regs = regs(block, &mem);
    let cs = code_segment(block);
    let cpl = ((block.reg(Reg::Attributes(Segment::Ss)) >> 5) & 3) as u8;
    let rip = block.reg(Reg::Rip);
    proof {
        assert(mem == spec::reader(port, block.guest()));
    }
    hv_guest::fetch::fetch(&mem, features, &regs, &cs, rip, cpl == 3)
}

/// The registers through which the guest in `block`'s view translates its instruction fetches:
/// CR0, CR3, CR4, and EFER, and while it uses PAE paging, the four PDPTEs at CR3, as `mem` reads
/// them. Protection keys don't apply to instruction fetches, so PKRU and IA32_PKRS are 0.
fn regs<M: GpaReader>(block: &Block, mem: &M) -> (regs: Regs)
    ensures
        regs@ == spec::regs(mem, block.guest()),
{
    let cr0 = block.reg(Reg::Cr0);
    let cr3 = block.reg(Reg::Cr3);
    let cr4 = block.reg(Reg::Cr4);
    let efer = block.reg(Reg::Efer);
    let pdptes = if bit(cr0, 31) && bit(cr4, 5) && !bit(efer, 8) {
        pdptes(mem, cr3)
    } else {
        let zeros = [0u64;4];
        assert(zeros@ =~= Seq::new(4, |j: int| 0u64));
        zeros
    };
    Regs { cr0, cr3, cr4, efer, pdptes, pkru: 0, pkrs: 0 }
}

/// The four PDPTEs of the PDPT at CR3[31:5], as `mem` reads them, with 0, which isn't present, for
/// one that it can't read: a walk through it stops there, as the processor's stops at the nested
/// page fault that its read would raise.
fn pdptes<M: GpaReader>(mem: &M, cr3: u64) -> (p: [u64; 4])
    ensures
        p@ == spec::pdptes(mem, cr3),
{
    let mut p = [0u64;4];
    p[0] = entry(mem, pdpte_addr(cr3, 0));
    p[1] = entry(mem, pdpte_addr(cr3, 1));
    p[2] = entry(mem, pdpte_addr(cr3, 2));
    p[3] = entry(mem, pdpte_addr(cr3, 3));
    assert(p@ =~= spec::pdptes(mem, cr3));
    p
}

/// The guest-physical address of PDPTE `k` of the PDPT at CR3[31:5], which is 32-byte aligned.
fn pdpte_addr(cr3: u64, k: u64) -> (gpa: GuestPhysAddr)
    requires
        k < 4,
    ensures
        gpa == spec::pdpte_addr(cr3, k as int),
        gpa & 7 == 0,
{
    assert(((cr3 & 0xffff_ffe0) | (k << 3)) & 7 == 0) by (bit_vector)
        requires
            k < 4,
    ;
    (cr3 & 0xffff_ffe0) | (k << 3)
}

/// The 8-byte word at `gpa`, which is 8-byte aligned, as `mem` reads it, or 0 if it can't.
fn entry<M: GpaReader>(mem: &M, gpa: GuestPhysAddr) -> (v: u64)
    requires
        gpa & 7 == 0,
    ensures
        v == spec::entry(mem, gpa),
{
    mem.read_u64(gpa).unwrap_or(0)
}

/// The code segment of the guest in `block`'s view: its base and limit, and its L and D/B bits,
/// bits 13 and 14 of hv-virt's attributes.
fn code_segment(block: &Block) -> (cs: CodeSegment)
    ensures
        cs@ == spec::code_segment(block.guest()),
{
    let attributes = block.reg(Reg::Attributes(Segment::Cs));
    CodeSegment {
        base: block.reg(Reg::Base(Segment::Cs)),
        limit: block.reg(Reg::Limit(Segment::Cs)) as u32,
        long: bit(attributes, 13),
        default_big: bit(attributes, 14),
    }
}

} // verus!
