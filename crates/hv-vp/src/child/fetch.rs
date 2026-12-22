// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instruction at a child's VP's CS:RIP, which the run fetches for an exit whose instruction it
//! decodes itself, under either backend: a stage B VP's access to its xAPIC page, whose exit gives
//! neither the instruction nor its length. hv-guest's verified fetch reads it as the VP's
//! own instruction fetch could: through the segmentation and paging that the VP's control block
//! holds, at its CPL, over the partition's memory as the host reads it (`Host`, a `GpaReader`),
//! with the paging features of hv's CPUs (`Host::features`). It's hv-svm's `fetch::fetch`, over any
//! backend's control block. A PAE guest's walk reads the four PDPTEs at CR3, as hv-svm's does,
//! though DispatchVp never enters a VP in that mode (`dispatch::pae_paging`, a v0 restriction).
//!
//! The bytes stop at the first one that hv can't fetch, and the partition's other VPs may write
//! them meanwhile: they're an instruction that the VP could have run, not necessarily the one that
//! exited.

#[cfg(verus_keep_ghost)]
use hv_guest::fetch::MAX_INSTRUCTION_LEN;
use hv_guest::fetch::{CodeSegment, Fetched};
use hv_guest::memory::GpaReader;
use hv_guest::regs::{Features, Regs};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The bytes of the instruction at the CS:RIP of the guest in `block`'s view, as hv-guest fetches
/// them on a processor with `features`: for an instruction fetch at the view's CPL, through the
/// guest's segmentation and paging, over `mem`.
pub fn fetch<B: ControlBlock, M: GpaReader>(block: &B, mem: &M, features: &Features) -> (r: Fetched)
    requires
        features.wf(),
    ensures
        r.len <= MAX_INSTRUCTION_LEN,
        forall|i: int|
            0 <= i < r.len ==> #[trigger] spec::byte(mem, features@, block.guest(), i) == Some(
                r.bytes@[i],
            ),
        forall|i: int| r.len <= i < MAX_INSTRUCTION_LEN ==> r.bytes@[i] == 0,
        r.len < MAX_INSTRUCTION_LEN ==> spec::byte(
            mem,
            features@,
            block.guest(),
            r.len as int,
        ) is None || spec::blocked(mem, features@, block.guest(), r.len as int),
{
    let regs = regs(block, mem);
    let cs = code_segment(block);
    let cpl = (block.reg(Reg::Attributes(Segment::Ss)) >> 5) & 3;
    hv_guest::fetch::fetch(mem, features, &regs, &cs, block.reg(Reg::Rip), cpl == 3)
}

/// The registers through which the guest in `block`'s view translates its instruction fetches:
/// CR0, CR3, CR4, and EFER, and while it uses PAE paging, the four PDPTEs at CR3, as `mem` reads
/// them. Protection keys don't apply to instruction fetches, so PKRU and IA32_PKRS are 0.
fn regs<B: ControlBlock, M: GpaReader>(block: &B, mem: &M) -> (regs: Regs)
    ensures
        regs@ == spec::regs(mem, block.guest()),
{
    let cr0 = block.reg(Reg::Cr0);
    let cr3 = block.reg(Reg::Cr3);
    let cr4 = block.reg(Reg::Cr4);
    let efer = block.reg(Reg::Efer);
    let pdptes = if cr0 & (1u64 << 31) != 0 && cr4 & (1u64 << 5) != 0 && efer & (1u64 << 8) == 0 {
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
/// fault that its read would raise.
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
fn pdpte_addr(cr3: u64, k: u64) -> (gpa: u64)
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

/// The 8-byte word at `gpa`, which is 8-byte aligned, as `mem` reads it, or 0, which isn't a
/// present PDPTE, if it can't: a walk through it stops there, as the processor's stops at the
/// nested fault that its read would raise.
fn entry<M: GpaReader>(mem: &M, gpa: u64) -> (v: u64)
    requires
        gpa & 7 == 0,
    ensures
        v == spec::entry(mem, gpa),
{
    mem.read_u64(gpa).unwrap_or(0)
}

/// The code segment of the guest in `block`'s view: its base and limit, and its L and D/B bits,
/// bits 13 and 14 of hv-virt's attributes.
fn code_segment<B: ControlBlock>(block: &B) -> (cs: CodeSegment)
    ensures
        cs@ == spec::code_segment(block.guest()),
{
    let attributes = block.reg(Reg::Attributes(Segment::Cs));
    CodeSegment {
        base: block.reg(Reg::Base(Segment::Cs)),
        limit: block.reg(Reg::Limit(Segment::Cs)) as u32,
        long: attributes & (1u64 << 13) != 0,
        default_big: attributes & (1u64 << 14) != 0,
    }
}

} // verus!
