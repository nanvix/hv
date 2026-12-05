// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

impl Tag {
    pub open(super) spec fn spec_generation(&self) -> u64 {
        self.generation
    }

    pub open(super) spec fn spec_asid(&self) -> u32 {
        self.asid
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
