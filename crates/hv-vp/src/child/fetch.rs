// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instruction at a child's VP's CS:RIP, which the run fetches for an exit whose instruction it
//! decodes itself, under either backend: a stage B VP's access to its xAPIC page, whose exit gives
//! neither the instruction nor its length. hv-guest's verified fetch reads it as the VP's
//! own instruction fetch could: through the segmentation and paging that the VP's control block
//! holds, at its CPL, over the partition's memory as the host reads it (`Host`, a `RawReader`),
//! through a memo that reads each word once (hv-guest's `memo::fetch`), with the paging features of
//! hv's CPUs (`Host::features`). It's hv-svm's `fetch::fetch`, over any backend's control block,
//! but for a VP in 32-bit PAE paging mode, where the caller must skip it (`pae_mode`; nothing
//! checks the mode at run time): VMX walks through the PDPTEs that it loaded at CR3's last write,
//! which v0 doesn't keep, and DispatchVp never enters a VP in that mode (`dispatch::pae_paging`, a
//! v0 restriction).
//!
//! The result is an unvalidated byte prefix, not an instruction: it stops at the first byte that hv
//! can't fetch, possibly mid-instruction; the reader doesn't check the nested execute right; and
//! the partition's other VPs may write the bytes meanwhile, but the memo reads each word once, so
//! they're those of one memory, the memo's, though not of one moment. Nor is it a replay of the
//! VP's own fetch: the processor may have fetched through translations that it cached, while this
//! walks the paging structures as they are now, so the prefix can differ from the bytes that
//! exited even where memory doesn't change. The caller decodes them and checks the decoded access
//! against the exit.

#[cfg(verus_keep_ghost)]
use hv_guest::fetch::MAX_INSTRUCTION_LEN;
use hv_guest::fetch::{CodeSegment, Fetched};
use hv_guest::memo::{Memo, RawReader};
use hv_guest::regs::{Features, Regs};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};
use hv_virt::processor::Processor;
use vstd::prelude::*;

use crate::dispatch::pae_paging;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The partition's memory as hv reads it for a fetch (`super::Host`), on a CPU that names each read.
pub trait Port: RawReader {
    /// Reads the word at `gpa`, as `RawReader::read` does, on CPU `cpu`. The host has no use for
    /// `cpu`: it's there for its index, and for its count of runs of guests (`Processor::runs`),
    /// which only a run moves, so that no read passes for a later one, or for another CPU's
    /// (`spec::word`).
    fn read_on<P: Processor>(&self, gpa: u64, cpu: &P) -> (value: Option<u64>)
        requires
            gpa & 7 == 0,
        ensures
            self.stable() ==> (value is Some <==> self.readable(gpa)),
            value matches Some(v) ==> spec::word(gpa, cpu.cpu(), cpu.runs().len(), v),
    ;
}

/// hv-guest's raw reader of the partition's memory: `port`, on CPU `cpu`.
pub struct Partition<'a, H: Port, P: Processor> {
    pub port: &'a H,
    pub cpu: &'a P,
}

impl<'a, H: Port, P: Processor> RawReader for Partition<'a, H, P> {
    open spec fn readable(&self, gpa: u64) -> bool {
        self.port.readable(gpa)
    }

    open spec fn stable(&self) -> bool {
        self.port.stable()
    }

    open spec fn word(&self, gpa: u64, value: u64) -> bool {
        spec::word(gpa, self.cpu.cpu(), self.cpu.runs().len(), value)
    }

    fn read(&self, gpa: u64) -> (value: Option<u64>) {
        self.port.read_on(gpa, self.cpu)
    }
}

/// [`fetch`] over `port` on CPU `cpu`: the bytes that hv fetched there, after the runs of guests
/// that `cpu` made so far (`spec::fetched_at`).
pub fn fetch_on<B: ControlBlock, H: Port, P: Processor>(
    block: &B,
    port: &H,
    cpu: &P,
    features: &Features,
) -> (r: Fetched)
    requires
        features.wf(),
        !spec::pae_mode(block.guest()),
    ensures
        r.len <= MAX_INSTRUCTION_LEN,
        spec::fetched_at(
            features@,
            cpu.cpu(),
            cpu.runs().len(),
            block.guest(),
            r.bytes@.subrange(0, r.len as int),
        ),
{
    let r = fetch(block, &Partition { port, cpu }, features);
    proof {
        reveal(spec::fetched_at);
    }
    r
}

/// Up to 15 bytes at the CS:RIP of the guest in `block`'s view, as hv-guest fetches
/// them on a processor with `features`: for an instruction fetch at the view's CPL, through the
/// guest's segmentation and paging, over `raw`, through a new memo, so that they're the bytes of one
/// memory, the memo's (`spec::instruction`), each of whose words a read of `raw` returned
/// (`RawReader::word`). The caller must skip it where [`pae_mode`] holds: nothing checks that mode
/// at run time, and the walk would read zeros for the PDPTEs.
pub fn fetch<B: ControlBlock, R: RawReader>(block: &B, raw: &R, features: &Features) -> (r: Fetched)
    requires
        features.wf(),
        !spec::pae_mode(block.guest()),
    ensures
        r.len <= MAX_INSTRUCTION_LEN,
        exists|memo: Memo| #[trigger]
            spec::instruction(&memo, features@, block.guest(), r) && memo.agrees(raw),
{
    let regs = regs(block);
    let cs = code_segment(block);
    let cpl = (block.reg(Reg::Attributes(Segment::Ss)) >> 5) & 3;
    let mut memo = Memo::new();
    let r = hv_guest::memo::fetch(
        raw,
        &mut memo,
        features,
        &regs,
        &cs,
        block.reg(Reg::Rip),
        cpl == 3,
    );
    assert(spec::instruction(&memo, features@, block.guest(), r));
    r
}

/// Whether the guest in `block`'s view is in 32-bit PAE paging mode, where the caller must not call
/// [`fetch`], which doesn't check it at run time. The mode is as the processor has it, by
/// IA32_EFER.LMA (`dispatch::pae_paging`), or as hv-guest's walker selects it, by IA32_EFER.LME,
/// which a view that hasn't passed the entry checks may set apart from LMA.
pub fn pae_mode<B: ControlBlock>(block: &B) -> (r: bool)
    ensures
        r == spec::pae_mode(block.guest()),
{
    pae_paging(block) || block.reg(Reg::Cr0) & 0x8000_0000 != 0 && block.reg(Reg::Cr4) & 0x20 != 0
        && block.reg(Reg::Efer) & 0x100 == 0
}

/// The registers through which the guest in `block`'s view translates its instruction fetches:
/// CR0, CR3, CR4, and EFER. Outside 32-bit PAE paging, the walk doesn't read the PDPTEs, so they're
/// 0, and protection keys don't apply to instruction fetches, so PKRU and IA32_PKRS are 0 too.
fn regs<B: ControlBlock>(block: &B) -> (regs: Regs)
    ensures
        regs@ == spec::regs(block.guest()),
{
    let pdptes = [0u64;4];
    assert(pdptes@ =~= Seq::new(4, |j: int| 0u64));
    Regs {
        cr0: block.reg(Reg::Cr0),
        cr3: block.reg(Reg::Cr3),
        cr4: block.reg(Reg::Cr4),
        efer: block.reg(Reg::Efer),
        pdptes,
        pkru: 0,
        pkrs: 0,
    }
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
