// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::svm::cr::{flushes_all, vmm_must_flush};
use hv_hwspec::svm::efer::efer_must_flush;
use hv_hwspec::svm::vmcb::Save;
use vstd::prelude::*;

use super::*;

verus! {

/// The paging registers of a guest whose state-save area is `s`.
pub open spec fn paging(s: Save) -> PagingRegs {
    PagingRegs { cr0: s.cr0, cr3: s.cr3, cr4: s.cr4, efer: s.efer }
}

/// hv must flush what the TLB caches of a guest where it changes the guest's paging registers from
/// `a` to `b` in its VMCB, since VMRUN loads them without flushing:
/// - where the APM has a VMM flush (§15.16's software rule): for a change of CR0.PG, CD, NW, or WP,
///   CR3, CR4.PGE, PAE, or PSE, or EFER.NXE, LMA, or LME;
/// - and where a processor would flush for the change itself (§5.5.3), which hv may have made for a
///   MOV of the guest's.
///
/// It's opaque, so that only the proofs about such a change look into it.
#[verifier::opaque]
pub open spec fn must_flush(a: PagingRegs, b: PagingRegs) -> bool {
    ||| vmm_must_flush(a.cr0, b.cr0, a.cr4, b.cr4)
    ||| a.cr3 != b.cr3
    ||| efer_must_flush(a.efer, b.efer)
    ||| flushes_all(a.cr0, b.cr0, a.cr4, b.cr4)
}

impl Tag {
    pub open(super) spec fn spec_generation(&self) -> u64 {
        self.generation
    }

    pub open(super) spec fn spec_asid(&self) -> u32 {
        self.asid
    }

    /// The tag names the ASID that the pool of processor `cpu` gave as `r`.
    pub open(super) spec fn of(&self, cpu: u32, r: Assigned) -> bool {
        self.cpu == cpu && self.generation == r.generation && self.asid == r.asid
    }

    /// The guest's paging registers that what the processor caches under the ASID suits.
    pub open(super) spec fn spec_suits(&self) -> PagingRegs {
        self.suits@
    }
}

impl Pool {
    pub open(super) spec fn spec_cpu(&self) -> u32 {
        self.cpu
    }

    /// The last guest ASID that the CPU hands out.
    pub open(super) spec fn spec_last(&self) -> u32 {
        self.last
    }

    pub open(super) spec fn spec_generation(&self) -> u64 {
        self.generation
    }

    /// How many generations the CPU has started, its last one's restarts included.
    pub open(super) spec fn spec_epoch(&self) -> nat {
        self.epoch@
    }

    /// The next ASID that the CPU hands out in its current generation: those below it, from 1,
    /// stand for what their slots say.
    pub open(super) spec fn spec_next(&self) -> u32 {
        self.next
    }

    /// The CPU's next VMRUN flushes every ASID.
    pub open(super) spec fn owed(&self) -> bool {
        self.owed
    }

    /// The TLB_CONTROL of the CPU's next VMRUN: 1, which flushes every ASID, while one is owed.
    pub open(super) spec fn spec_tlb_control(&self) -> u8 {
        if self.owed {
            1
        } else {
            0
        }
    }

    /// The CPU has run out of generations, so every VMRUN flushes every ASID.
    pub open(super) spec fn exhausted(&self) -> bool {
        self.generation == u64::MAX
    }

    /// A VMRUN with `r` flushed every ASID that the CPU owes a flush of: it took TLB_CONTROL 1 in
    /// the current generation, which isn't the last one.
    pub open(super) spec fn acknowledges(&self, r: Assigned) -> bool {
        &&& r.tlb_control == 1
        &&& r.generation == self.generation
        &&& !self.exhausted()
    }

    /// What ASID `asid` stands for, if the CPU handed it out in its current generation.
    pub open(super) spec fn slot(&self, asid: u32) -> Slot {
        self.slots@[asid as int]
    }

    /// The invariant: the CPU hands out ASIDs 1 to `last`, which its slots can record, the next
    /// one being at most `last + 1`; every VMRUN of a CPU that has run out of generations flushes
    /// every ASID; and the epoch is the generation until they run out.
    pub open(super) spec fn wf(&self) -> bool {
        &&& 1 <= self.last < SLOTS
        &&& 1 <= self.next <= self.last + 1
        &&& 1 <= self.generation
        &&& self.exhausted() ==> self.owed
        &&& self.generation as nat <= self.epoch@
        &&& !self.exhausted() ==> self.epoch@ == self.generation as nat
    }

    /// A block that last held `tag`, with nested root `root` and VP tag `vp`, may keep its ASID:
    /// the tag is from this CPU's current generation, and its ASID still stands for `root` and
    /// `vp` and hasn't been retired.
    pub open(super) spec fn usable(&self, tag: Tag, root: u64, vp: u64) -> bool {
        &&& !self.exhausted()
        &&& tag.cpu == self.cpu
        &&& tag.generation == self.generation
        &&& 1 <= tag.asid < self.next
        &&& self.slots@[tag.asid as int] == (Slot { root, vp, retired: false })
    }

    /// The CPU hadn't given the ASID of `r`, which it gave next, to any block in its generation, or
    /// `r` is of a new one: so no other block's tag names it. Once the CPU has run out of
    /// generations, no block keeps an ASID (`usable`), and every VMRUN flushes every ASID.
    pub open(super) spec fn unused(&self, r: Assigned) -> bool {
        self.next <= r.asid || r.generation != self.generation || self.exhausted()
    }

    /// The processor caches nothing under the ASID of `r`, which the CPU gave next, as the VMRUN with
    /// `r` enters the guest (`proofs::lemma_fresh`): the CPU hadn't handed the ASID out since it last
    /// flushed every ASID, or the VMRUN flushes every ASID first.
    pub open(super) spec fn fresh(&self, r: Assigned) -> bool {
        r.tlb_control == 1 || self.next <= r.asid
    }

    /// No VMRUN after `old` uses a translation that the TLB cached under one of `old`'s ASIDs for
    /// anything but what it stood for, without a flush of every ASID first. Either the CPU is in
    /// the same epoch, where each ASID that it handed out still stands for the same nested root
    /// and VP tag, retired if it was; or it's in a later one, which owes a flush of every ASID.
    pub open(super) spec fn kept(&self, old: Pool) -> bool {
        ||| self.owed && self.epoch@ > old.epoch@
        ||| {
            &&& self.epoch@ == old.epoch@
            &&& old.next <= self.next
            &&& forall|a: int|
                #![trigger self.slots@[a]]
                1 <= a < old.next ==> {
                    &&& self.slots@[a].root == old.slots@[a].root
                    &&& self.slots@[a].vp == old.slots@[a].vp
                    &&& old.slots@[a].retired ==> self.slots@[a].retired
                }
        }
    }

    /// After flush `f`, the CPU's next VMRUN uses no ASID that stands for what `f` names without
    /// flushing every ASID first: a partition's flush (`Flush::Partition`, by its nested root) and
    /// a VP's (`Flush::Vp`, by its tag) retired every such ASID that the CPU handed out in its
    /// current generation, and a flush of everything (`Flush::All`) is owed.
    pub open(super) spec fn flushed(&self, f: Flush) -> bool {
        &&& f is All ==> self.owed
        &&& forall|a: int|
            #![trigger self.slots@[a]]
            1 <= a < self.next && names(f, self.slots@[a]) ==> self.slots@[a].retired
    }
}

/// Flush `f` names the nested root (`Flush::Partition`) or the VP tag (`Flush::Vp`) that slot `s`
/// stands for. A flush of everything names no slot, since it starts a new generation instead.
pub open spec fn names(f: Flush, s: Slot) -> bool {
    match f {
        Flush::Partition(root) => s.root == root,
        Flush::Vp(vp) => s.vp == vp,
        Flush::All => false,
    }
}

} // verus!
