// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instruction at a guest's CS:RIP, which the backend fetches for the exits whose instruction
//! it decodes (docs/architecture/svm-events-and-paging.md, "Instruction lengths and operands
//! without next-RIP"). hv-guest's verified fetch does it, as the guest's own instruction fetch
//! could: through the segmentation and paging that the block's view holds, at the view's CPL, over
//! the guest-physical memory that a memory port reads at the block's nested root, through a memo
//! (hv-guest's `memo::fetch`), which reads each word once, so that the bytes are the model's for
//! one memory, the memo's, whatever another processor writes or unmaps meanwhile. Under nested
//! paging, the processor reads a PAE guest's four PDPTEs from memory as part of each walk, not when
//! CR3 is written (APM Vol. 2 §15.25.11), so the fetch reads them at CR3 too. The walker checks
//! AMD's reserved bits, bit 8 of a PML4E or PML5E among them, with the processor's features
//! (`cpu::Paging`).
//!
//! A port that reads through hv's write-back direct map reads a page only where its nested leaf's
//! memory type keeps that read coherent with the guest's own accesses (`readable_type`).

#[cfg(verus_keep_ghost)]
use hv_guest::fetch::MAX_INSTRUCTION_LEN;
use hv_guest::fetch::{CodeSegment, Fetched};
#[cfg(verus_keep_ghost)]
use hv_guest::memo::MEMO_WORDS;
use hv_guest::memo::{Memo, RawReader};
use hv_guest::regs::{Features, Regs};
use hv_hwspec::addr::GuestPhysAddr;
use hv_paging::nested::MemType;
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

use crate::bits::bit;
use crate::block::Block;
use crate::cpu::Cpu;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Read-only access to the guest-physical memory of the partitions whose VPs run under SVM, by the
/// root of each partition's nested tables, as hv's wiring gives it: hv-guest's `RawReader` for
/// each partition, which promises nothing about the words that it reads, since another processor
/// may write a word, or unmap its page, between two reads of it.
pub trait Port {
    /// Whether the 8 bytes at the 8-byte-aligned guest-physical address `gpa` of the partition
    /// whose nested root is `root` can be read, for a stable port.
    spec fn readable(&self, root: u64, gpa: GuestPhysAddr) -> bool;

    /// Whether a word's readability holds still while hv reads (`RawReader::stable`).
    spec fn stable(&self) -> bool;

    /// Whether a port of this type may have returned `value` for the word at `gpa` of the partition
    /// whose nested root is `root`, to a read on processor `cpu` (`Cpu::id`), which had made `runs`
    /// runs of guests by then: only the type's own name for what its ports returned
    /// (`RawReader::word`). By it, `Processor::enter` says which bytes hv-svm decoded, and since when
    /// it had them (`spec::fetched_at`).
    spec fn word(root: u64, gpa: GuestPhysAddr, cpu: nat, runs: nat, value: u64) -> bool;

    /// Reads the 8 bytes at `gpa`, which is 8-byte aligned, of the partition whose nested root is
    /// `root`, on processor `cpu`. The port has no use for `cpu`: it's there for its index, and for its
    /// count of runs (`Cpu::spec_runs`), which only a run moves, so that no read passes for a later
    /// one, or for another processor's.
    fn read_u64(&self, root: u64, gpa: GuestPhysAddr, cpu: &Cpu) -> (v: Option<u64>)
        requires
            gpa & 7 == 0,
        ensures
            self.stable() ==> (v is Some <==> self.readable(root, gpa)),
            v matches Some(x) ==> Self::word(root, gpa, cpu.id(), cpu.spec_runs().len(), x),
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

/// hv-guest's raw reader of one partition's guest-physical memory: `port` at nested root `root`, on
/// processor `cpu`.
pub struct Partition<'a, P: Port> {
    pub port: &'a P,
    pub root: u64,
    pub cpu: &'a Cpu,
}

impl<'a, P: Port> RawReader for Partition<'a, P> {
    open spec fn readable(&self, gpa: u64) -> bool {
        self.port.readable(self.root, gpa)
    }

    open spec fn stable(&self) -> bool {
        self.port.stable()
    }

    open spec fn word(&self, gpa: u64, value: u64) -> bool {
        P::word(self.root, gpa, self.cpu.id(), self.cpu.spec_runs().len(), value)
    }

    fn read(&self, gpa: u64) -> (value: Option<u64>) {
        self.port.read_u64(self.root, gpa, self.cpu)
    }
}

/// The bytes of the instruction at the guest's CS:RIP in `block`'s view, as hv-guest fetches them
/// on processor `cpu`, which has `features`: for an instruction fetch at the view's CPL, through
/// the guest's segmentation and paging, over `port` at the block's nested root. They stop at the
/// first byte that hv can't fetch, as hv-guest's do. A new memo reads each word once, the PDPTEs
/// too, so the bytes are those of one memory, the memo's, which has what the port returned since the
/// last run of a guest that `cpu` made (`spec::fetched_at`).
pub fn fetch<P: Port>(block: &Block, port: &P, features: &Features, cpu: &Cpu) -> (r: Fetched)
    requires
        features.wf(),
    ensures
        r.len <= MAX_INSTRUCTION_LEN,
        spec::fetched_at::<P>(
            features@,
            cpu.id(),
            cpu.spec_runs().len(),
            block.guest(),
            r.bytes@.subrange(0, r.len as int),
        ),
{
    let partition = Partition { port, root: block.nested_root(), cpu };
    let mut memo = Memo::new();
    let regs = regs(block, &partition, &mut memo);
    let cs = code_segment(block);
    let cpl = ((block.reg(Reg::Attributes(Segment::Ss)) >> 5) & 3) as u8;
    let rip = block.reg(Reg::Rip);
    let ghost loaded = memo;
    let r = hv_guest::memo::fetch(&partition, &mut memo, features, &regs, &cs, rip, cpl == 3);
    proof {
        lemma_regs_kept(loaded, memo, block.guest());
        assert(spec::instruction(&memo, features@, block.guest(), r));
        reveal(spec::fetched_at);
    }
    r
}

/// The registers through which the guest in view `g` translates its instruction fetches are the
/// same over `new` as over `old`, which `new` extends, where `old` holds the PDPTEs that they read.
proof fn lemma_regs_kept(old: Memo, new: Memo, g: Guest)
    requires
        new.extends(&old),
        spec::pae(g) ==> forall|j: int|
            0 <= j < 4 ==> #[trigger] old.entry(spec::pdpte_addr(g.reg(Reg::Cr3), j)) is Some,
    ensures
        spec::regs(&new, g) == spec::regs(&old, g),
{
    if spec::pae(g) {
        let cr3 = g.reg(Reg::Cr3);
        assert forall|j: int| 0 <= j < 4 implies #[trigger] spec::entry(
            &new,
            spec::pdpte_addr(cr3, j),
        ) == spec::entry(&old, spec::pdpte_addr(cr3, j)) by {
            assert(old.entry(spec::pdpte_addr(cr3, j)) is Some);
        }
        assert(spec::pdptes(&new, cr3) =~= spec::pdptes(&old, cr3));
    }
}

/// The registers through which the guest in `block`'s view translates its instruction fetches:
/// CR0, CR3, CR4, and EFER, and while it uses PAE paging, the four PDPTEs at CR3, which it loads
/// into `memo`, a new one, through `raw`. Protection keys don't apply to instruction fetches, so
/// PKRU and IA32_PKRS are 0.
fn regs<R: RawReader>(block: &Block, raw: &R, memo: &mut Memo) -> (regs: Regs)
    requires
        old(memo).wf(),
        old(memo).agrees(raw),
        old(memo).spec_len() == 0,
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
        regs@ == spec::regs(&*final(memo), block.guest()),
        spec::pae(block.guest()) ==> forall|j: int|
            0 <= j < 4 ==> #[trigger] final(memo).entry(
                spec::pdpte_addr(block.guest().reg(Reg::Cr3), j),
            ) is Some,
{
    let cr0 = block.reg(Reg::Cr0);
    let cr3 = block.reg(Reg::Cr3);
    let cr4 = block.reg(Reg::Cr4);
    let efer = block.reg(Reg::Efer);
    let pdptes = if bit(cr0, 31) && bit(cr4, 5) && !bit(efer, 8) {
        pdptes(raw, memo, cr3)
    } else {
        let zeros = [0u64;4];
        assert(zeros@ =~= Seq::new(4, |j: int| 0u64));
        zeros
    };
    Regs { cr0, cr3, cr4, efer, pdptes, pkru: 0, pkrs: 0 }
}

/// The four PDPTEs of the PDPT at CR3[31:5], which it loads into `memo`, a new one, through `raw`,
/// with 0, which isn't present, for one that can't be read: a walk through it stops there, as the
/// processor's stops at the nested page fault that its read would raise.
fn pdptes<R: RawReader>(raw: &R, memo: &mut Memo, cr3: u64) -> (p: [u64; 4])
    requires
        old(memo).wf(),
        old(memo).agrees(raw),
        old(memo).spec_len() == 0,
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
        forall|j: int|
            0 <= j < 4 ==> #[trigger] final(memo).entry(spec::pdpte_addr(cr3, j)) is Some,
        p@ == spec::pdptes(&*final(memo), cr3),
{
    proof {
        lemma_pdpte_addrs(cr3);
    }
    let mut p = [0u64;4];
    p[0] = entry(raw, memo, pdpte_addr(cr3, 0));
    p[1] = entry(raw, memo, pdpte_addr(cr3, 1));
    p[2] = entry(raw, memo, pdpte_addr(cr3, 2));
    p[3] = entry(raw, memo, pdpte_addr(cr3, 3));
    assert(p@ =~= spec::pdptes(&*memo, cr3));
    p
}

/// The four PDPTEs of the PDPT at CR3[31:5] are at four addresses.
proof fn lemma_pdpte_addrs(cr3: u64)
    ensures
        forall|j: int, k: int|
            0 <= j < 4 && 0 <= k < 4 && j != k ==> #[trigger] spec::pdpte_addr(cr3, j)
                != #[trigger] spec::pdpte_addr(cr3, k),
{
    assert forall|j: int, k: int|
        0 <= j < 4 && 0 <= k < 4 && j != k implies #[trigger] spec::pdpte_addr(cr3, j)
        != #[trigger] spec::pdpte_addr(cr3, k) by {
        let (a, b) = (j as u64, k as u64);
        assert(((cr3 & 0xffff_ffe0) | (a << 3)) != ((cr3 & 0xffff_ffe0) | (b << 3))) by (bit_vector)
            requires
                a < 4,
                b < 4,
                a != b,
        ;
    }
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

/// The 8-byte word at `gpa`, which is 8-byte aligned, as `memo` holds it once it has loaded it
/// through `raw`, or 0 if it can't be read.
fn entry<R: RawReader>(raw: &R, memo: &mut Memo, gpa: GuestPhysAddr) -> (v: u64)
    requires
        gpa & 7 == 0,
        old(memo).wf(),
        old(memo).agrees(raw),
        old(memo).spec_len() < MEMO_WORDS,
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
        final(memo).spec_len() <= old(memo).spec_len() + 1,
        final(memo).entry(gpa) is Some,
        forall|g: u64| g != gpa ==> #[trigger] final(memo).entry(g) == old(memo).entry(g),
        v == spec::entry(&*final(memo), gpa),
{
    memo.load(raw, gpa).unwrap_or(0)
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
