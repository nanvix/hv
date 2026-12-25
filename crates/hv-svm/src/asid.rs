// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each CPU's guest ASIDs (§15.16), which tag what the TLB caches of a guest, so that the backend
//! needs no flush by ASID, which it doesn't use (docs/architecture/svm-backend.md, "Tags and
//! invalidation"). Within one of its generations, a CPU hands out each ASID once, for one nested
//! root and one VP tag: a block that enters again on the same CPU, in the same generation, with
//! the same nested root and VP tag, keeps its ASID, and any other block takes a fresh one.
//!
//! A flush retires ASIDs rather than flushing them: a partition's retires those that stand for
//! its nested root, and a VP's those that stand for its VP tag, so that their blocks take fresh
//! ones at their next VMRUN. A retired ASID's translations stay in the TLB, but no VMRUN uses it
//! again before the CPU flushes every ASID (TLB_CONTROL 1). The CPU does that at its first VMRUN,
//! after a flush of everything, and once it runs out of ASIDs, each of which starts a new
//! generation. A CPU uses at most `SLOTS - 1` ASIDs per generation, whatever the processor has,
//! which bounds what it records of them.
//!
//! Deferring each flush to the CPU's next VMRUN is sound only because nothing runs in a guest ASID
//! between the flush and that VMRUN. So the processor flushes only while the CPU is in hv, never
//! between an `assign` and the VMRUN that uses what it gave, which run with GIF clear. It reports
//! each VMRUN (`Pool::entered`) back in hv, which acknowledges a flush of every ASID only for the
//! generation that the assignment came from, so that a flush of everything since stays owed. Each
//! CPU has one pool.
//!
//! A block also takes a fresh ASID once hv has changed its guest's paging registers in a way for
//! which it must flush what the TLB caches of the guest (`must_flush`), since VMRUN loads them
//! without flushing. The block gives its ASID up as hv changes them (`Block::write`), and otherwise
//! keeps it only where what's cached under it suits them (`Tag::follow`).
//!
//! `proofs` shows the scheme against hv-hwspec's model of what a processor caches under SVM: what
//! the processor caches under each of the pool's ASIDs stands for one nested root and VP tag, a
//! fill adds only to what stands for the running block's nested root, and a flush leaves nothing
//! standing for what it names. `cache` makes a CPU's pool and caches SVM's instance of T4's cache
//! model (hv-paging's `CacheModel`), over what stands for each nested root.

use hv_hwspec::svm::exit::VMEXIT_INVALID;
use hv_virt::flush::Flush;
use vstd::prelude::*;

use crate::cpu::Vmrun;

#[cfg(verus_keep_ghost)]
pub mod cache;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// How many ASIDs a CPU keeps track of, ASID 0, the host's, included.
pub const SLOTS: usize = 256;

/// What an ASID stands for in its CPU's current generation: the nested root and the VP tag of the
/// block that the CPU handed it out for, and whether a flush has retired it since.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub root: u64,
    pub vp: u64,
    pub retired: bool,
}

/// What a block's VMRUN takes (§15.16): its guest ASID, and its TLB_CONTROL, which is 1 to flush
/// every ASID's translations first, or 0 to keep them; and the CPU's generation that they're from,
/// which tells `Pool::entered` whose flush of every ASID the VMRUN made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Assigned {
    pub asid: u32,
    pub tlb_control: u8,
    pub generation: u64,
}

/// The registers that say how a guest translates its addresses, as far as a change of them can
/// leave something wrong in what the TLB caches of the guest (`must_flush`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PagingRegs {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
}

/// Whether hv must flush what the TLB caches of a guest whose paging registers it changes from `a`
/// to `b` (`spec::must_flush`).
pub fn must_flush(a: &PagingRegs, b: &PagingRegs) -> (f: bool)
    ensures
        f == spec::must_flush(*a, *b),
    no_unwind
{
    proof {
        reveal(spec::must_flush);
        let (x, y) = (a.cr0, b.cr0);
        assert((x ^ y) & 0xe001_0000 == 0 ==> (x & (1u64 << 31u64) != 0) == (y & (1u64 << 31u64)
            != 0)) by (bit_vector);
        assert(0x800u64 | 0x400 | 0x100 == 0xd00) by (bit_vector);
    }
    (a.cr0 ^ b.cr0) & 0xe001_0000 != 0 || a.cr3 != b.cr3 || (a.cr4 ^ b.cr4) & 0xb0 != 0 || a.cr4 & (
    1u64 << 22u64) == 0 && b.cr4 & (1u64 << 22u64) != 0 || a.cr4 & (1u64 << 17u64) != 0 && b.cr4 & (
    1u64 << 17u64) == 0 || (a.efer ^ b.efer) & 0xd00 != 0
}

/// A block's ASID on the CPU that last ran the block: that CPU, its generation then, and the
/// ASID. Only a pool sets it, and a CPU's pool takes it as valid only while it's from the CPU's
/// current generation and the ASID still stands for the block's nested root and VP tag. It also
/// says, in specifications, which paging registers of the guest's suit what the processor caches
/// under the ASID: the ones with which the guest last entered (`Tag::follow`), and then the ones that
/// it left (`Tag::ran`), since what the guest's own changes need is between it and the processor, as
/// without hv.
pub struct Tag {
    cpu: u32,
    generation: u64,
    asid: u32,
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    suits: Ghost<PagingRegs>,
}

impl Tag {
    /// A tag that no pool takes as valid, since every pool's generations start at 1.
    pub fn stale() -> (tag: Tag)
        ensures
            tag.spec_generation() == 0,
        no_unwind
    {
        Tag { cpu: 0, generation: 0, asid: 0, suits: Ghost(arbitrary()) }
    }

    /// The guest of VMRUN `ran` ran with the ASID, and left its paging registers as `ran` says.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn ran(&mut self, Tracked(ran): Tracked<&Vmrun>)
        requires
            old(self).of(ran.cpu(), ran.with()),
        ensures
            final(self).spec_generation() == old(self).spec_generation(),
            final(self).spec_asid() == old(self).spec_asid(),
            final(self).spec_suits() == spec::paging(ran.left().vmcb.save),
        no_unwind
    {
        self.suits = Ghost(spec::paging(ran.left().vmcb.save));
    }

    /// The guest's paging registers are `now`, and hv needn't flush for how they changed since, unless
    /// no pool takes the tag anyway: what the processor caches under the ASID suits them, too.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn follow(&mut self, Ghost(now): Ghost<PagingRegs>)
        requires
            spec::must_flush(old(self).spec_suits(), now) ==> old(self).spec_generation() == 0,
        ensures
            final(self).spec_generation() == old(self).spec_generation(),
            final(self).spec_asid() == old(self).spec_asid(),
            forall|cpu: u32, r: Assigned| #[trigger] final(self).of(cpu, r) == old(self).of(cpu, r),
            final(self).spec_suits() == now,
        no_unwind
    {
        self.suits = Ghost(now);
    }
}

/// One CPU's guest ASIDs, from 1 to `last`: the CPU's generation, the next ASID that it hands
/// out, what each ASID that it handed out in the generation stands for, and whether its next VMRUN
/// owes a flush of every ASID. In specifications, the epoch counts the generations that the CPU
/// has started, its last one's restarts included: it's the generation until they run out.
pub struct Pool {
    cpu: u32,
    last: u32,
    generation: u64,
    epoch: Ghost<nat>,
    next: u32,
    owed: bool,
    slots: [Slot; SLOTS],
}

impl Pool {
    /// The pool of CPU `cpu`, whose processor has guest ASIDs 1 to `max_asid` (CPUID
    /// Fn8000_000A_EBX's NASID, less 1). Its first VMRUN flushes every ASID, since the TLB may hold
    /// translations from before hv.
    pub fn new(cpu: u32, max_asid: u32) -> (pool: Pool)
        requires
            1 <= max_asid,
        ensures
            pool.wf(),
            pool.spec_cpu() == cpu,
            pool.spec_last() == vstd::math::min(max_asid as int, SLOTS - 1),
            pool.owed(),
    {
        let last = if max_asid < (SLOTS - 1) as u32 {
            max_asid
        } else {
            (SLOTS - 1) as u32
        };
        Pool {
            cpu,
            last,
            generation: 1,
            epoch: Ghost(1),
            next: 1,
            owed: true,
            slots: [Slot { root: 0, vp: 0, retired: false };SLOTS],
        }
    }

    /// The ASID and TLB_CONTROL for the VMRUN of a block that last held `tag`, with nested root
    /// `root` and VP tag `vp`. The block keeps its ASID while the tag is valid (`usable`), and
    /// takes a fresh one otherwise, which `tag` then records. A CPU that has handed out every ASID
    /// starts a new generation first. TLB_CONTROL is 1 while the CPU owes a flush of every ASID.
    /// Under a fresh ASID, which a block that has given up its own gets, the processor caches nothing
    /// yet (`fresh`).
    pub fn assign(&mut self, tag: &mut Tag, root: u64, vp: u64) -> (r: Assigned)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_cpu() == old(self).spec_cpu(),
            final(self).spec_last() == old(self).spec_last(),
            final(self).kept(*old(self)),
            old(self).owed() ==> final(self).owed(),
            old(self).usable(*old(tag), root, vp) ==> r.asid == old(tag).spec_asid(),
            old(self).unused(r) || old(tag).of(old(self).spec_cpu(), r),
            old(self).unused(r) ==> old(self).fresh(r),
            old(tag).spec_generation() == 0 ==> old(self).fresh(r),
            1 <= r.asid <= final(self).spec_last(),
            r.asid < final(self).spec_next(),
            final(self).slot(r.asid) == (Slot { root, vp, retired: false }),
            r.tlb_control == final(self).spec_tlb_control(),
            r.generation == final(self).spec_generation(),
            final(tag).of(final(self).spec_cpu(), r),
            final(tag).spec_suits() == old(tag).spec_suits(),
            !final(self).exhausted() ==> final(self).usable(*final(tag), root, vp),
        no_unwind
    {
        if self.holds(tag, root, vp) {
            return Assigned {
                asid: tag.asid,
                tlb_control: self.tlb_control(),
                generation: self.generation,
            };
        }
        if self.next > self.last {
            self.start_generation();
        }
        let asid = self.next;
        set_slot(&mut self.slots, asid as usize, Slot { root, vp, retired: false });
        self.next = asid + 1;
        *tag = Tag { cpu: self.cpu, generation: self.generation, asid, suits: Ghost(tag.suits@) };
        Assigned { asid, tlb_control: self.tlb_control(), generation: self.generation }
    }

    /// The CPU ran VMRUN with `r`, which `assign` gave, past VMRUN's checks. One that they refused
    /// (VMEXIT_INVALID) isn't counted on to have carried out TLB_CONTROL, since its #VMEXIT may
    /// come before the flush or after it (hv-hwspec's `svm::tlb::vmrun_tlb`): `exited` leaves it
    /// out, so the CPU still owes the flush. With TLB_CONTROL 1, the VMRUN flushed every ASID
    /// first, so the CPU owes no flush any more, unless a flush of everything has started a new
    /// generation since `assign`, or the CPU has run out of generations (`acknowledges`). Its ASIDs
    /// stand for what they did: only what it owes changes.
    pub fn entered(&mut self, r: Assigned)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_cpu() == old(self).spec_cpu(),
            final(self).spec_last() == old(self).spec_last(),
            final(self).kept(*old(self)),
            final(self).spec_generation() == old(self).spec_generation(),
            final(self).spec_epoch() == old(self).spec_epoch(),
            final(self).spec_next() == old(self).spec_next(),
            forall|a: u32| #[trigger] final(self).slot(a) == old(self).slot(a),
            final(self).owed() == (old(self).owed() && !old(self).acknowledges(r)),
        no_unwind
    {
        if r.tlb_control == 1 && r.generation == self.generation && self.generation < u64::MAX {
            self.owed = false;
        }
    }

    /// The CPU ran VMRUN with `r`, which `assign` gave, and the VMRUN exited with `code`: as
    /// `entered` where VMRUN's checks passed it, and nothing where they refused it
    /// (VMEXIT_INVALID), which isn't counted on to have carried out TLB_CONTROL.
    pub fn exited(&mut self, r: Assigned, code: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_cpu() == old(self).spec_cpu(),
            final(self).spec_last() == old(self).spec_last(),
            final(self).kept(*old(self)),
            final(self).spec_generation() == old(self).spec_generation(),
            final(self).spec_epoch() == old(self).spec_epoch(),
            final(self).spec_next() == old(self).spec_next(),
            forall|a: u32| #[trigger] final(self).slot(a) == old(self).slot(a),
            final(self).owed() == (old(self).owed() && !(code != VMEXIT_INVALID && old(
                self,
            ).acknowledges(r))),
        no_unwind
    {
        if code != VMEXIT_INVALID {
            self.entered(r);
        }
    }

    /// Makes the CPU's next VMRUN use no ASID that stands for what `f` names (`flushed`). A
    /// partition's flush retires the ASIDs that stand for its nested root, and a VP's those that
    /// stand for its VP tag. A flush of everything starts a new generation, whose first VMRUN
    /// flushes every ASID.
    pub fn flush(&mut self, f: Flush)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_cpu() == old(self).spec_cpu(),
            final(self).spec_last() == old(self).spec_last(),
            final(self).kept(*old(self)),
            old(self).owed() ==> final(self).owed(),
            final(self).flushed(f),
            f is All ==> final(self).spec_epoch() > old(self).spec_epoch(),
            !(f is All) ==> final(self).owed() == old(self).owed(),
        no_unwind
    {
        match f {
            Flush::All => self.start_generation(),
            _ => self.retire(f),
        }
    }

    /// The CPU whose ASIDs these are.
    pub fn cpu(&self) -> (cpu: u32)
        ensures
            cpu == self.spec_cpu(),
    {
        self.cpu
    }

    /// The TLB_CONTROL that the CPU's next VMRUN takes: 1 while it owes a flush of every ASID.
    fn tlb_control(&self) -> (c: u8)
        ensures
            c == self.spec_tlb_control(),
        no_unwind
    {
        if self.owed {
            1
        } else {
            0
        }
    }

    /// Whether `tag` is valid for a block with nested root `root` and VP tag `vp` (`usable`).
    fn holds(&self, tag: &Tag, root: u64, vp: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.usable(*tag, root, vp),
        no_unwind
    {
        if self.generation == u64::MAX || tag.cpu != self.cpu || tag.generation != self.generation
            || tag.asid == 0 || tag.asid >= self.next {
            return false;
        }
        let s = self.slots[tag.asid as usize];
        s.root == root && s.vp == vp && !s.retired
    }

    /// Retires the ASIDs that stand for what `f`, a partition's or a VP's flush, names
    /// (`spec::names`).
    fn retire(&mut self, f: Flush)
        requires
            old(self).wf(),
            !(f is All),
        ensures
            final(self).wf(),
            final(self).spec_cpu() == old(self).spec_cpu(),
            final(self).spec_last() == old(self).spec_last(),
            final(self).owed() == old(self).owed(),
            final(self).kept(*old(self)),
            final(self).flushed(f),
        no_unwind
    {
        let mut a: u32 = 1;
        while a < self.next
            invariant
                old(self).wf(),
                1 <= a <= self.next,
                self.cpu == old(self).cpu,
                self.last == old(self).last,
                self.generation == old(self).generation,
                self.epoch == old(self).epoch,
                self.next == old(self).next,
                self.owed == old(self).owed,
                forall|b: int|
                    #![trigger self.slots@[b]]
                    0 <= b < SLOTS ==> {
                        &&& self.slots@[b].root == old(self).slots@[b].root
                        &&& self.slots@[b].vp == old(self).slots@[b].vp
                        &&& old(self).slots@[b].retired ==> self.slots@[b].retired
                    },
                forall|b: int|
                    #![trigger self.slots@[b]]
                    1 <= b < a && spec::names(f, self.slots@[b]) ==> self.slots@[b].retired,
            decreases self.next - a,
        {
            let s = self.slots[a as usize];
            if named(f, s) {
                set_slot(&mut self.slots, a as usize, Slot { retired: true, ..s });
            }
            a += 1;
        }
    }

    /// Starts a new generation, whose first VMRUN flushes every ASID, so that the CPU can hand out
    /// every ASID again. A CPU that has run out of generations stays in its last one, where every
    /// VMRUN flushes every ASID.
    fn start_generation(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_cpu() == old(self).spec_cpu(),
            final(self).spec_last() == old(self).spec_last(),
            final(self).spec_next() == 1,
            final(self).owed(),
            final(self).exhausted() || final(self).spec_generation() != old(self).spec_generation(),
            final(self).spec_epoch() == old(self).spec_epoch() + 1,
            final(self).kept(*old(self)),
        no_unwind
    {
        self.generation = self.generation.saturating_add(1);
        self.epoch = Ghost(self.epoch@ + 1);
        self.next = 1;
        self.owed = true;
    }
}

/// Whether flush `f` names the nested root or the VP tag that slot `s` stands for (`spec::names`).
fn named(f: Flush, s: Slot) -> (r: bool)
    ensures
        r == spec::names(f, s),
    no_unwind
{
    match f {
        Flush::Partition(root) => s.root == root,
        Flush::Vp(vp) => s.vp == vp,
        Flush::All => false,
    }
}

/// Stores `s` in slot `a` of `slots`.
fn set_slot(slots: &mut [Slot; SLOTS], a: usize, s: Slot)
    requires
        a < SLOTS,
    ensures
        final(slots)@ == old(slots)@.update(a as int, s),
    no_unwind
{
    slots[a] = s;
}

} // verus!
