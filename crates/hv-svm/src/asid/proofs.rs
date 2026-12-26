// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pool against hv-hwspec's model of what a processor caches under SVM (`svm::tlb`). With the
//! ASIDs and TLB_CONTROL that its pool gives each VMRUN, what a CPU's processor caches under one of
//! the pool's ASIDs stands for the nested root that the CPU handed the ASID out for, hv-virt's tag
//! (`Caches::under`), until a flush retires the ASID or the CPU leaves the epoch. Each step of the
//! CPU keeps the invariant between its pool and its caches (`Caches::inv`):
//! - a VMRUN runs the guest with an ASID that stands for its block's nested root, so that the guest
//!   can use only what stands for that root (`lemma_vmrun`);
//! - a fill, while the guest runs, adds to what stands for the guest's nested root alone, as a fill
//!   that the model allows there (`lemma_fill`);
//! - a flush leaves nothing standing for the roots that it drops at once: a partition's flush
//!   retires the ASIDs that stand for its root, and owes nothing more (`lemma_retire`), and a flush
//!   of everything starts an epoch, which owes a flush of every ASID at the next VMRUN
//!   (`lemma_flush_all`);
//! - a request for a flush of everything, which hv's NMI handler or the CPU's own flush stores in
//!   the CPU's cell, leaves nothing standing for any root from the store on, since the CPU runs no
//!   guest before its next VMRUN, which takes the request first, with GIF clear, and so flushes
//!   everything (`lemma_request`, `lemma_take`);
//! - and every other step only takes mappings away from what stands for each root
//!   (`lemma_assign`, `lemma_entered`, `lemma_evict`). Fills, evictions, and `entered` keep what
//!   each ASID stands for, so the ASID that a VMRUN gives a guest stands for its nested root while
//!   the guest runs.
//!
//! So what stands for a nested root came from fills from that root, each while a VMRUN's ASID
//! stood for it, since the last flush that dropped the root. The host's own mappings, with ASID 0,
//! stand for nothing.
//!
//! The two steps of hv that hv-paging's cache model names are relations here: a flush of a nested
//! root, in any of the ways above (`Caches::flushes`, `lemma_flushes`), and hv's entry into a
//! guest, the take of the CPU's cell, `assign`, and the VMRUN (`Caches::enters`, `lemma_enters`).

use hv_hwspec::addr::{GuestPhysAddr, Perms, PhysMem, frame_number};
use hv_hwspec::bits::mask;
use hv_hwspec::svm::efer::{EFER_LMA, EFER_LME, EFER_NXE};
use hv_hwspec::svm::npt::{
    NptCaps, NptResult, NptTranslation, npt_is_leaf, npt_levels, npt_phys_addr, npt_reach, npt_walk,
};
use hv_hwspec::svm::tlb::*;
use vstd::prelude::*;

use super::spec::must_flush;
use super::*;

verus! {

/// hv needn't flush for changes of a guest's paging registers together if it needn't for each, nor
/// for none at all.
pub proof fn lemma_must_flush(a: PagingRegs, b: PagingRegs, c: PagingRegs)
    ensures
        !must_flush(a, a),
        !must_flush(a, b) && !must_flush(b, c) ==> !must_flush(a, c),
{
    reveal(must_flush);
    let m = EFER_NXE | EFER_LMA | EFER_LME;
    let (x, y, z) = (a.cr0, b.cr0, c.cr0);
    assert((x ^ x) & 0xe001_0000 == 0 && ((x ^ y) & 0xe001_0000 == 0 && (y ^ z) & 0xe001_0000 == 0
        ==> (x ^ z) & 0xe001_0000 == 0)) by (bit_vector);
    let (x, y, z) = (a.cr4, b.cr4, c.cr4);
    assert((x ^ x) & 0xb0 == 0 && ((x ^ y) & 0xb0 == 0 && (y ^ z) & 0xb0 == 0 ==> (x ^ z) & 0xb0
        == 0)) by (bit_vector);
    let (x, y, z) = (a.efer, b.efer, c.efer);
    assert((x ^ x) & m == 0 && ((x ^ y) & m == 0 && (y ^ z) & m == 0 ==> (x ^ z) & m == 0))
        by (bit_vector);
}

/// No mappings.
pub open spec fn none() -> SvmTlbState {
    SvmTlbState { nested: Set::empty(), linear: Set::empty() }
}

/// The pool gives only the TLB_CONTROLs that hv-hwspec models, 0 and 1 (`vmrun::vmcb_modeled`).
pub proof fn lemma_tlb_control(pool: Pool)
    ensures
        pool.spec_tlb_control() <= 1,
{
}

/// The mappings of `tlb` under the ASIDs in `asids`.
pub open spec fn slice(tlb: SvmTlbState, asids: ISet<u32>) -> SvmTlbState {
    SvmTlbState {
        nested: tlb.nested.filter(|c: NestedCached| asids.contains(c.asid)),
        linear: tlb.linear.filter(|c: LinearCached| asids.contains(c.asid)),
    }
}

/// A CPU's ASIDs and what its processor caches: its pool, the processor's mappings, the epoch of
/// the last VMRUN that flushed every ASID (`Pool::spec_epoch`), 0 before the first, and whether
/// the CPU's cell holds a request for a flush of everything (`Cpu::take_flush_request`).
pub struct Caches {
    pub pool: Pool,
    pub tlb: SvmTlbState,
    pub flushed: nat,
    pub requested: bool,
}

impl Caches {
    /// Whether guest ASID `asid` stands for nested root `root`: no request for a flush of
    /// everything is pending, and the CPU handed the ASID out for that root in its current epoch,
    /// after a VMRUN in the epoch flushed every ASID, and no flush has retired it since.
    pub open spec fn stands(self, asid: u32, root: u64) -> bool {
        &&& !self.requested
        &&& self.flushed == self.pool.spec_epoch()
        &&& 1 <= asid < self.pool.spec_next()
        &&& self.pool.slot(asid).root == root
        &&& !self.pool.slot(asid).retired
    }

    /// The ASIDs that stand for nested root `root`.
    pub open spec fn standing(self, root: u64) -> ISet<u32> {
        ISet::new(|asid: u32| self.stands(asid, root))
    }

    /// The processor's mappings that stand for nested root `root`.
    pub open spec fn under(self, root: u64) -> SvmTlbState {
        slice(self.tlb, self.standing(root))
    }

    /// The invariant: the CPU owes a flush of every ASID until a VMRUN in its current epoch has
    /// made one, and from that VMRUN on, the processor caches mappings under guest ASIDs that the
    /// CPU handed out in the epoch alone.
    pub open spec fn inv(self) -> bool {
        &&& self.pool.wf()
        &&& self.flushed <= self.pool.spec_epoch()
        &&& !self.pool.owed() ==> self.flushed == self.pool.spec_epoch()
        &&& self.flushed == self.pool.spec_epoch() ==> {
            &&& forall|c: NestedCached| #[trigger]
                self.tlb.nested.contains(c) && c.asid != 0 ==> c.asid < self.pool.spec_next()
            &&& forall|c: LinearCached| #[trigger]
                self.tlb.linear.contains(c) && c.asid != 0 ==> c.asid < self.pool.spec_next()
        }
    }

    /// What stands for each nested root after a step to `post` stood for it before.
    pub open spec fn shrinks(self, post: Caches) -> bool {
        forall|root: u64| svm_tlb_evicts(self.under(root), #[trigger] post.under(root))
    }
}

/// A new pool owes a flush of every ASID, so its CPU's caches meet the invariant whatever they
/// hold, before any VMRUN, and nothing in them stands for any nested root.
pub proof fn lemma_new(c: Caches)
    requires
        c.pool.wf(),
        c.pool.owed(),
        c.flushed == 0,
    ensures
        c.inv(),
        forall|root: u64| #[trigger] c.under(root) == none(),
{
    assert forall|root: u64| #[trigger] c.under(root) == none() by {
        lemma_slice_none(c.tlb, c.standing(root));
    }
}

/// `assign` keeps the invariant, and only takes mappings away from what stands for each nested
/// root. The ASID that it gives stands for its block's once the VMRUN has run (`lemma_vmrun`).
pub proof fn lemma_assign(pre: Caches, post: Caches)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed && post.requested == pre.requested,
        post.pool.wf(),
        post.pool.kept(pre.pool),
        pre.pool.owed() ==> post.pool.owed(),
    ensures
        post.inv(),
        pre.shrinks(post),
{
    lemma_kept(pre, post);
}

/// A VMRUN with `r` enters the guest with nothing cached under its ASID, where `assign` gave the
/// block a fresh one for it (`Pool::fresh`). So the guest finds nothing in the TLB that it cached
/// before hv changed its paging registers.
pub proof fn lemma_fresh(pre: Caches, assigned: Caches, post: Caches, r: Assigned, root: u64)
    requires
        pre.inv(),
        pre.assigns(assigned, r, root),
        pre.pool.fresh(r),
        assigned.runs(post, r),
    ensures
        forall|c: NestedCached| #[trigger] post.tlb.nested.contains(c) ==> c.asid != r.asid,
        forall|c: LinearCached| #[trigger] post.tlb.linear.contains(c) ==> c.asid != r.asid,
{
}

/// A VMRUN with `r` that enters the guest, which `assign` gave a block with nested root `root`, the
/// VMRUN's N_CR3, keeps the invariant, with every ASID flushed in the pool's epoch by the VMRUN's
/// flush, and only takes mappings away from what stands for each nested root. The guest runs with
/// an ASID that stands for its block's nested root, so every mapping that it can use stands for
/// that root (`svm::tlb::nested_usable`). No request is pending: the CPU took any before `assign`,
/// with GIF clear (`lemma_take`).
pub proof fn lemma_vmrun(pre: Caches, post: Caches, r: Assigned, root: u64)
    requires
        pre.inv(),
        !pre.requested,
        post.pool == pre.pool && post.requested == pre.requested,
        post.flushed == if r.tlb_control == 1 {
            pre.pool.spec_epoch()
        } else {
            pre.flushed
        },
        r.tlb_control == pre.pool.spec_tlb_control(),
        r.generation == pre.pool.spec_generation(),
        1 <= r.asid < pre.pool.spec_next(),
        pre.pool.slot(r.asid).root == root && !pre.pool.slot(r.asid).retired,
        vmrun_tlb(pre.tlb, post.tlb, r.tlb_control, true),
    ensures
        post.inv(),
        post.flushed == post.pool.spec_epoch(),
        r.generation as nat <= post.flushed,
        post.stands(r.asid, root),
        pre.shrinks(post),
{
    if r.tlb_control == 1 {
        assert forall|root2: u64|
            svm_tlb_evicts(pre.under(root2), #[trigger] post.under(root2)) by {
            assert(post.under(root2).nested =~= Set::empty());
            assert(post.under(root2).linear =~= Set::empty());
        }
    } else {
        lemma_evict(pre, post);
    }
}

/// A fill, while the processor runs a guest whose ASID stands for nested root `root`, its N_CR3,
/// keeps the invariant, and adds to what stands for that root alone, as a fill that the model
/// allows there: what it caches stems from a walk of `root`'s tables, or from a cached entry under
/// the guest's ASID, which stands for the root too.
pub proof fn lemma_fill(
    pre: Caches,
    post: Caches,
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    root: u64,
)
    requires
        pre.inv(),
        post.pool == pre.pool && post.flushed == pre.flushed && post.requested == pre.requested,
        pre.stands(ctx.asid, root),
        ctx.ncr3 == root,
        svm_tlb_fill(mem, caps, ctx, pre.tlb, post.tlb),
    ensures
        post.inv(),
        svm_tlb_fill(mem, caps, ctx, pre.under(root), post.under(root)),
        forall|other: u64| other != root ==> #[trigger] post.under(other) == pre.under(other),
{
    lemma_fill_slice(mem, caps, ctx, pre.tlb, post.tlb, pre.standing(root));
    assert(post.standing(root) =~= pre.standing(root));
    assert forall|other: u64| other != root implies #[trigger] post.under(other) == pre.under(
        other,
    ) by {
        assert(post.standing(other) =~= pre.standing(other));
        lemma_fill_outside(mem, caps, ctx, pre.tlb, post.tlb, pre.standing(other));
    }
    lemma_fill_asid(mem, caps, ctx, pre.tlb, post.tlb);
}

/// An eviction, which a #VMEXIT may make too, as may a VMRUN that its checks refuse
/// (`vmrun_tlb` with `entered` false), keeps the invariant, and only takes mappings away from what
/// stands for each nested root.
pub proof fn lemma_evict(pre: Caches, post: Caches)
    requires
        pre.inv(),
        post.pool == pre.pool && post.flushed == pre.flushed && post.requested == pre.requested,
        svm_tlb_evicts(pre.tlb, post.tlb),
    ensures
        post.inv(),
        pre.shrinks(post),
{
    assert forall|root: u64| svm_tlb_evicts(pre.under(root), #[trigger] post.under(root)) by {
        assert(post.standing(root) =~= pre.standing(root));
        lemma_evict_slice(pre.tlb, post.tlb, pre.standing(root));
    }
}

/// `entered`, after the VMRUN with `r`, keeps the invariant and what each ASID stands for, and
/// only takes mappings away from what stands for each nested root. With TLB_CONTROL 1, that VMRUN
/// flushed every ASID in `r`'s generation or later (`lemma_vmrun`), so the flush that `entered`
/// acknowledges happened.
pub proof fn lemma_entered(pre: Caches, post: Caches, r: Assigned)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed && post.requested == pre.requested,
        post.pool.wf(),
        post.pool.kept(pre.pool),
        post.pool.spec_epoch() == pre.pool.spec_epoch(),
        post.pool.spec_next() == pre.pool.spec_next(),
        forall|a: u32| #[trigger] post.pool.slot(a) == pre.pool.slot(a),
        post.pool.owed() == (pre.pool.owed() && !pre.pool.acknowledges(r)),
        r.tlb_control == 1 ==> r.generation as nat <= pre.flushed,
    ensures
        post.inv(),
        pre.shrinks(post),
        forall|asid: u32, root: u64| #[trigger] post.stands(asid, root) == pre.stands(asid, root),
{
    lemma_kept(pre, post);
    assert forall|asid: u32, root: u64| #[trigger]
        post.stands(asid, root) == pre.stands(asid, root) by {
        assert(post.pool.slot(asid) == pre.pool.slot(asid));
    }
}

/// A partition's or a VP's flush `f` retires ASIDs rather than flushing them: it keeps the
/// invariant and what the CPU owes, only takes mappings away from what stands for each nested
/// root, and at once leaves nothing standing for the root that it drops (hv-virt's
/// `Flush::drops`), a partition's flush its nested root. The retired ASIDs' mappings stay cached,
/// but stand for nothing.
pub proof fn lemma_retire(pre: Caches, post: Caches, f: Flush)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed && post.requested == pre.requested,
        !(f is All),
        post.pool.wf(),
        post.pool.kept(pre.pool),
        post.pool.owed() == pre.pool.owed(),
        post.pool.flushed(f),
    ensures
        post.inv(),
        pre.shrinks(post),
        forall|root: u64| f.drops(root) ==> #[trigger] post.under(root) == none(),
{
    lemma_kept(pre, post);
    assert forall|root: u64| f.drops(root) implies #[trigger] post.under(root) == none() by {
        assert forall|asid: u32| !#[trigger] post.standing(root).contains(asid) by {
            if post.stands(asid, root) {
                assert(spec::names(f, post.pool.slots@[asid as int]));
            }
        }
        lemma_slice_none(post.tlb, post.standing(root));
    }
}

/// A flush of everything starts an epoch, which owes a flush of every ASID at the CPU's next
/// VMRUN: it keeps the invariant, and at once leaves nothing standing for any nested root, though
/// the processor still caches what it did until that VMRUN.
pub proof fn lemma_flush_all(pre: Caches, post: Caches)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed && post.requested == pre.requested,
        post.pool.wf(),
        post.pool.kept(pre.pool),
        post.pool.owed(),
        post.pool.spec_epoch() > pre.pool.spec_epoch(),
    ensures
        post.inv(),
        forall|root: u64| #[trigger] post.under(root) == none(),
{
    assert forall|root: u64| #[trigger] post.under(root) == none() by {
        lemma_slice_none(post.tlb, post.standing(root));
    }
}

/// A store of a request for a flush of everything in the CPU's cell, by hv's NMI handler or by
/// the CPU's own flush, keeps the invariant, and leaves nothing standing for any nested root from
/// then on, though the processor still caches what it did: the CPU runs no guest before its next
/// VMRUN, which takes the request first (`lemma_take`). So the flush takes effect at the store. No
/// store happens while a guest runs: every guest intercepts NMIs, so an NMI reaches hv's handler
/// only after the guest's #VMEXIT.
pub proof fn lemma_request(pre: Caches, post: Caches)
    requires
        pre.inv(),
        post == (Caches { requested: true, ..pre }),
    ensures
        post.inv(),
        pre.shrinks(post),
        forall|root: u64| #[trigger] post.under(root) == none(),
{
    assert forall|root: u64| #[trigger] post.under(root) == none() by {
        lemma_slice_none(post.tlb, post.standing(root));
    }
    assert forall|root: u64| svm_tlb_evicts(pre.under(root), #[trigger] post.under(root)) by {
        assert(post.under(root) == none());
    }
}

/// The CPU's take of its cell, which finds `requested`, with GIF clear before its `assign`
/// (`Cpu::take_flush_request`): with a request, a flush of everything, which leaves nothing
/// standing for any nested root, as nothing has since the store (`lemma_request`), until the
/// CPU's next VMRUN flushes every ASID; without one, no change. Either way, it keeps the invariant,
/// only takes mappings away from what stands for each nested root, and clears the cell.
pub proof fn lemma_take(pre: Caches, post: Caches, requested: bool)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed,
        requested == pre.requested && !post.requested,
        requested ==> {
            &&& post.pool.wf()
            &&& post.pool.kept(pre.pool)
            &&& post.pool.owed()
            &&& post.pool.spec_epoch() > pre.pool.spec_epoch()
        },
        !requested ==> post.pool == pre.pool,
    ensures
        post.inv(),
        pre.shrinks(post),
        requested ==> forall|root: u64| #[trigger] post.under(root) == none(),
{
    if requested {
        assert forall|root: u64| #[trigger] post.under(root) == none() by {
            lemma_slice_none(post.tlb, post.standing(root));
        }
        assert forall|root: u64| svm_tlb_evicts(pre.under(root), #[trigger] post.under(root)) by {
            assert(post.under(root) == none());
        }
    } else {
        assert forall|root: u64| svm_tlb_evicts(pre.under(root), #[trigger] post.under(root)) by {
            assert(post.standing(root) =~= pre.standing(root));
        }
    }
}

impl Caches {
    /// Whether a flush of the ASIDs that ran under nested root `root` takes the caches from `self`
    /// to `post`, in one of the ways that hv makes one (`lemma_flushes`): the pool retires the
    /// ASIDs that stand for `root` (`retires`), starts an epoch (`restarts`), or the CPU's cell
    /// takes a request for a flush of everything (`requests`).
    pub open spec fn flushes(self, post: Caches, root: u64) -> bool {
        ||| self.retires(post, root)
        ||| self.restarts(post)
        ||| self.requests(post)
    }

    /// Whether the pool retires the ASIDs that stand for nested root `root`, as `Pool::flush` does
    /// for a partition's flush, which owes nothing more, with the processor's caches as they were.
    pub open spec fn retires(self, post: Caches, root: u64) -> bool {
        &&& post.tlb == self.tlb && post.flushed == self.flushed
        &&& post.requested == self.requested
        &&& post.pool.wf()
        &&& post.pool.kept(self.pool)
        &&& post.pool.owed() == self.pool.owed()
        &&& post.pool.flushed(Flush::Partition(root))
    }

    /// Whether the pool starts an epoch, which owes a flush of every ASID, as `Pool::flush` does
    /// for a flush of everything, with the processor's caches as they were.
    pub open spec fn restarts(self, post: Caches) -> bool {
        &&& post.tlb == self.tlb && post.flushed == self.flushed
        &&& post.requested == self.requested
        &&& post.pool.wf()
        &&& post.pool.kept(self.pool)
        &&& post.pool.owed()
        &&& post.pool.spec_epoch() > self.pool.spec_epoch()
    }

    /// Whether hv's NMI handler, or the CPU's own flush, stores a request for a flush of everything
    /// in the CPU's cell (`lemma_request`).
    pub open spec fn requests(self, post: Caches) -> bool {
        post == (Caches { requested: true, ..self })
    }

    /// Whether the CPU's take of its cell, with GIF clear, takes the caches from `self` to `post`
    /// (`Cpu::take_flush_request`, `lemma_take`): a flush of everything, which starts an epoch, if
    /// the cell held a request, and no change to the pool otherwise. The cell is clear after it.
    pub open spec fn takes(self, post: Caches) -> bool {
        &&& post.tlb == self.tlb && post.flushed == self.flushed && !post.requested
        &&& self.requested ==> {
            &&& post.pool.wf()
            &&& post.pool.kept(self.pool)
            &&& post.pool.owed()
            &&& post.pool.spec_epoch() > self.pool.spec_epoch()
        }
        &&& !self.requested ==> post.pool == self.pool
    }

    /// Whether `assign` takes the caches from `self` to `post` and gives `r` for a block with
    /// nested root `root` (`Pool::assign`, `lemma_assign`): an ASID that the CPU handed out for
    /// `root` in its current epoch and hasn't retired, with the pool's TLB_CONTROL and generation
    /// then.
    pub open spec fn assigns(self, post: Caches, r: Assigned, root: u64) -> bool {
        &&& post.tlb == self.tlb && post.flushed == self.flushed
        &&& post.requested == self.requested
        &&& post.pool.wf()
        &&& post.pool.kept(self.pool)
        &&& self.pool.owed() ==> post.pool.owed()
        &&& 1 <= r.asid < post.pool.spec_next()
        &&& post.pool.slot(r.asid).root == root
        &&& !post.pool.slot(r.asid).retired
        &&& r.tlb_control == post.pool.spec_tlb_control()
        &&& r.generation == post.pool.spec_generation()
    }

    /// Whether the VMRUN with `r` that enters the guest takes the caches from `self` to `post`
    /// (`lemma_vmrun`): with TLB_CONTROL 1, it flushes every ASID, in the pool's epoch.
    pub open spec fn runs(self, post: Caches, r: Assigned) -> bool {
        &&& post.pool == self.pool && post.requested == self.requested
        &&& post.flushed == if r.tlb_control == 1 {
            self.pool.spec_epoch()
        } else {
            self.flushed
        }
        &&& vmrun_tlb(self.tlb, post.tlb, r.tlb_control, true)
    }

    /// Whether hv's entry into a guest with ASID `asid` and nested root `root`, its N_CR3, takes
    /// the caches from `self` to `post` (`lemma_enters`): with GIF clear, the CPU takes its cell
    /// (`takes`), `assign` gives the guest's block `asid` for `root` (`assigns`), and the VMRUN
    /// with them enters the guest (`runs`).
    pub open spec fn enters(self, post: Caches, asid: u32, root: u64) -> bool {
        exists|taken: Caches, assigned: Caches, r: Assigned|
            #![trigger taken.assigns(assigned, r, root)]
            self.takes(taken) && taken.assigns(assigned, r, root) && assigned.runs(post, r)
                && r.asid == asid
    }
}

/// A flush of the ASIDs that ran under nested root `root`, in any of the ways that hv makes one
/// (`Caches::flushes`), keeps the invariant, only takes mappings away from what stands for each
/// nested root, and at once leaves nothing standing for `root`.
pub proof fn lemma_flushes(pre: Caches, post: Caches, root: u64)
    requires
        pre.inv(),
        pre.flushes(post, root),
    ensures
        post.inv(),
        pre.shrinks(post),
        post.under(root) == none(),
{
    if pre.retires(post, root) {
        lemma_retire(pre, post, Flush::Partition(root));
    } else if pre.restarts(post) {
        lemma_flush_all(pre, post);
        assert forall|other: u64|
            svm_tlb_evicts(pre.under(other), #[trigger] post.under(other)) by {
            assert(post.under(other) == none());
        }
    } else {
        lemma_request(pre, post);
    }
}

/// hv's entry into a guest with ASID `asid` and nested root `root` (`Caches::enters`) keeps the
/// invariant, only takes mappings away from what stands for each nested root, and leaves `asid`
/// standing for `root`: the take and `assign` keep the invariant, and the take leaves no request
/// pending, so the VMRUN gives the guest an ASID that stands for its nested root (`lemma_vmrun`).
pub proof fn lemma_enters(pre: Caches, post: Caches, asid: u32, root: u64)
    requires
        pre.inv(),
        pre.enters(post, asid, root),
    ensures
        post.inv(),
        pre.shrinks(post),
        post.stands(asid, root),
{
    let (taken, assigned, r) = choose|taken: Caches, assigned: Caches, r: Assigned|
        #![trigger taken.assigns(assigned, r, root)]
        pre.takes(taken) && taken.assigns(assigned, r, root) && assigned.runs(post, r) && r.asid
            == asid;
    lemma_take(pre, taken, pre.requested);
    lemma_assign(taken, assigned);
    lemma_vmrun(assigned, post, r, root);
    lemma_shrinks_trans(pre, taken, assigned);
    lemma_shrinks_trans(pre, assigned, post);
}

/// Steps that each only take mappings away from what stands for each nested root do so together.
proof fn lemma_shrinks_trans(a: Caches, b: Caches, c: Caches)
    requires
        a.shrinks(b),
        b.shrinks(c),
    ensures
        a.shrinks(c),
{
    assert forall|root: u64| svm_tlb_evicts(a.under(root), #[trigger] c.under(root)) by {
        assert(svm_tlb_evicts(a.under(root), b.under(root)));
    }
}

/// A step of the pool that keeps its epoch, with the nested root that each ASID handed out in it
/// stands for, retiring some ASIDs perhaps, or that starts a later epoch, which owes a flush of
/// every ASID; after which the CPU owes such a flush unless a VMRUN in the epoch has made one. It
/// keeps the invariant, and only takes mappings away from what stands for each nested root.
proof fn lemma_kept(pre: Caches, post: Caches)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed && post.requested == pre.requested,
        post.pool.wf(),
        post.pool.kept(pre.pool),
        post.pool.owed() || pre.flushed == pre.pool.spec_epoch(),
    ensures
        post.inv(),
        pre.shrinks(post),
{
    assert forall|root: u64| svm_tlb_evicts(pre.under(root), #[trigger] post.under(root)) by {
        if post.pool.spec_epoch() == pre.pool.spec_epoch() {
            lemma_kept_stands(pre, post, root);
            lemma_slice_within(pre.tlb, post.standing(root), pre.standing(root));
        } else {
            lemma_slice_none(pre.tlb, post.standing(root));
        }
    }
}

/// In an epoch that a step of the pool keeps, an ASID that the processor caches under stands for
/// nested root `root` after the step only if it did before: the CPU handed it out before the step,
/// which kept the root that it stands for, and retired it if it was.
proof fn lemma_kept_stands(pre: Caches, post: Caches, root: u64)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed && post.requested == pre.requested,
        post.pool.kept(pre.pool),
        post.pool.spec_epoch() == pre.pool.spec_epoch(),
    ensures
        forall|c: NestedCached| #[trigger]
            pre.tlb.nested.contains(c) && post.stands(c.asid, root) ==> pre.stands(c.asid, root),
        forall|c: LinearCached| #[trigger]
            pre.tlb.linear.contains(c) && post.stands(c.asid, root) ==> pre.stands(c.asid, root),
{
    assert forall|c: NestedCached| #[trigger]
        pre.tlb.nested.contains(c) && post.stands(c.asid, root) implies pre.stands(
        c.asid,
        root,
    ) by {
        assert(post.pool.slots@[c.asid as int].root == pre.pool.slots@[c.asid as int].root);
    }
    assert forall|c: LinearCached| #[trigger]
        pre.tlb.linear.contains(c) && post.stands(c.asid, root) implies pre.stands(
        c.asid,
        root,
    ) by {
        assert(post.pool.slots@[c.asid as int].root == pre.pool.slots@[c.asid as int].root);
    }
}

/// A fill under an ASID in `asids` is a fill of the mappings under `asids` too: what it caches
/// stems from a walk from N_CR3, or from a cached entry under its own ASID.
pub proof fn lemma_fill_slice(
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    pre: SvmTlbState,
    post: SvmTlbState,
    asids: ISet<u32>,
)
    requires
        svm_tlb_fill(mem, caps, ctx, pre, post),
        asids.contains(ctx.asid),
    ensures
        svm_tlb_fill(mem, caps, ctx, slice(pre, asids), slice(post, asids)),
{
    let (spre, spost) = (slice(pre, asids), slice(post, asids));
    if exists|c: NestedCached| #[trigger]
        npt_may_cache(mem, caps, pre.nested, ctx, c) && post == (SvmTlbState {
            nested: pre.nested.insert(c),
            ..pre
        }) {
        let c = choose|c: NestedCached| #[trigger]
            npt_may_cache(mem, caps, pre.nested, ctx, c) && post == SvmTlbState {
                nested: pre.nested.insert(c),
                ..pre
            };
        lemma_may_cache_within(mem, caps, ctx, pre.nested, spre.nested, c);
        assert(spost.nested =~= spre.nested.insert(c));
        assert(spost.linear =~= spre.linear);
    } else {
        let c = choose|c: LinearCached| #[trigger]
            linear_may_cache(mem, caps, pre, ctx, c) && post == SvmTlbState {
                linear: pre.linear.insert(c),
                ..pre
            };
        lemma_linear_within(mem, caps, ctx, pre, spre, c);
        assert(spost.linear =~= spre.linear.insert(c));
        assert(spost.nested =~= spre.nested);
    }
}

/// A fill under an ASID outside `asids` leaves the mappings under `asids` as they were.
pub proof fn lemma_fill_outside(
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    pre: SvmTlbState,
    post: SvmTlbState,
    asids: ISet<u32>,
)
    requires
        svm_tlb_fill(mem, caps, ctx, pre, post),
        !asids.contains(ctx.asid),
    ensures
        slice(post, asids) == slice(pre, asids),
{
    lemma_fill_asid(mem, caps, ctx, pre, post);
    assert(slice(post, asids).nested =~= slice(pre, asids).nested);
    assert(slice(post, asids).linear =~= slice(pre, asids).linear);
}

/// An eviction takes mappings away from those under `asids` alone.
pub proof fn lemma_evict_slice(pre: SvmTlbState, post: SvmTlbState, asids: ISet<u32>)
    requires
        svm_tlb_evicts(pre, post),
    ensures
        svm_tlb_evicts(slice(pre, asids), slice(post, asids)),
{
    assert(slice(post, asids).nested.subset_of(slice(pre, asids).nested));
    assert(slice(post, asids).linear.subset_of(slice(pre, asids).linear));
}

/// A fill caches one mapping, under the ASID that the processor runs the guest with, and keeps the
/// others.
proof fn lemma_fill_asid(
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    pre: SvmTlbState,
    post: SvmTlbState,
)
    requires
        svm_tlb_fill(mem, caps, ctx, pre, post),
    ensures
        pre.nested.subset_of(post.nested),
        pre.linear.subset_of(post.linear),
        forall|c: NestedCached| #[trigger]
            post.nested.contains(c) ==> pre.nested.contains(c) || c.asid == ctx.asid,
        forall|c: LinearCached| #[trigger]
            post.linear.contains(c) ==> pre.linear.contains(c) || c.asid == ctx.asid,
{
    if exists|c: NestedCached| #[trigger]
        npt_may_cache(mem, caps, pre.nested, ctx, c) && post == (SvmTlbState {
            nested: pre.nested.insert(c),
            ..pre
        }) {
        let c = choose|c: NestedCached| #[trigger]
            npt_may_cache(mem, caps, pre.nested, ctx, c) && post == SvmTlbState {
                nested: pre.nested.insert(c),
                ..pre
            };
        assert(c.asid == ctx.asid);
    } else {
        let c = choose|c: LinearCached| #[trigger]
            linear_may_cache(mem, caps, pre, ctx, c) && post == SvmTlbState {
                linear: pre.linear.insert(c),
                ..pre
            };
        assert(c.asid == ctx.asid);
    }
}

/// The mappings of `tlb` under `asids` are among those under `wider`, if every ASID in `asids`
/// that `tlb` caches under is in `wider`.
proof fn lemma_slice_within(tlb: SvmTlbState, asids: ISet<u32>, wider: ISet<u32>)
    requires
        forall|c: NestedCached| #[trigger]
            tlb.nested.contains(c) && asids.contains(c.asid) ==> wider.contains(c.asid),
        forall|c: LinearCached| #[trigger]
            tlb.linear.contains(c) && asids.contains(c.asid) ==> wider.contains(c.asid),
    ensures
        svm_tlb_evicts(slice(tlb, wider), slice(tlb, asids)),
{
    assert(slice(tlb, asids).nested.subset_of(slice(tlb, wider).nested));
    assert(slice(tlb, asids).linear.subset_of(slice(tlb, wider).linear));
}

/// Nothing of `tlb` is under `asids` if they're empty.
proof fn lemma_slice_none(tlb: SvmTlbState, asids: ISet<u32>)
    requires
        forall|asid: u32| !#[trigger] asids.contains(asid),
    ensures
        slice(tlb, asids) == none(),
{
    assert(slice(tlb, asids).nested =~= Set::empty());
    assert(slice(tlb, asids).linear =~= Set::empty());
}

/// What a processor may cache from cached entries `cache`, it may from `within`, if `within` has
/// what `cache` has under the ASID that it runs the guest with, since only those are usable.
proof fn lemma_may_cache_within(
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    cache: Set<NestedCached>,
    within: Set<NestedCached>,
    c: NestedCached,
)
    requires
        npt_may_cache(mem, caps, cache, ctx, c),
        forall|d: NestedCached| #[trigger]
            cache.contains(d) && d.asid == ctx.asid ==> within.contains(d),
    ensures
        npt_may_cache(mem, caps, within, ctx, c),
{
    // By contraposition: were `c` not cacheable from `within`, no walk from N_CR3 for an address
    // within the walk's reach would reach it, and no cached entry under the guest's ASID would
    // either, since `within` has them all.
    if !npt_may_cache(mem, caps, within, ctx, c) {
        assert forall|gpa: GuestPhysAddr, d: NestedCached|
            #![trigger cache.contains(d), nested_usable(d, ctx.asid, gpa)]
            gpa >> npt_reach(caps) == 0 implies !(cache.contains(d) && nested_usable(
            d,
            ctx.asid,
            gpa,
        ) && !npt_is_leaf(d.entry, d.level) && npt_walk_reaches(
            mem,
            caps,
            gpa,
            (d.level - 1) as nat,
            d.entry & mask(51, 12),
            d.perms,
            c,
        )) by {
            // The term that a walk from N_CR3 for `gpa` triggers on.
            let _walk = npt_walk_reaches(
                mem,
                caps,
                gpa,
                npt_levels(caps),
                ctx.ncr3,
                Perms::all(),
                c,
            );
            if cache.contains(d) && nested_usable(d, ctx.asid, gpa) {
                assert(within.contains(d));
            }
        }
        assert(!npt_may_cache(mem, caps, cache, ctx, c));
    }
}

/// What a processor may cache as a guest-linear mapping with `tlb`, it may with `within`, if
/// `within`'s nested mappings have what `tlb`'s have under the ASID that it runs the guest with.
proof fn lemma_linear_within(
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    tlb: SvmTlbState,
    within: SvmTlbState,
    c: LinearCached,
)
    requires
        linear_may_cache(mem, caps, tlb, ctx, c),
        forall|d: NestedCached| #[trigger]
            tlb.nested.contains(d) && d.asid == ctx.asid ==> within.nested.contains(d),
    ensures
        linear_may_cache(mem, caps, within, ctx, c),
{
    let (gpa, t) = choose|gpa: GuestPhysAddr, t: NptTranslation| #[trigger]
        npt_may_translate(mem, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
            >> npt_reach(caps) == 0 && frame_number(c.frame) == frame_number(npt_phys_addr(t, gpa))
            && c.perms.within(t.perms);
    lemma_may_translate_within(
        mem,
        caps,
        ctx,
        tlb.nested,
        within.nested,
        gpa,
        NptResult::Translated(t),
    );
}

/// What a processor may translate with cached entries `cache`, it may with `within`, if `within`
/// has what `cache` has under the ASID that it runs the guest with.
pub proof fn lemma_may_translate_within(
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    cache: Set<NestedCached>,
    within: Set<NestedCached>,
    gpa: GuestPhysAddr,
    r: NptResult,
)
    requires
        npt_may_translate(mem, caps, cache, ctx, gpa, r),
        forall|d: NestedCached| #[trigger]
            cache.contains(d) && d.asid == ctx.asid ==> within.contains(d),
    ensures
        npt_may_translate(mem, caps, within, ctx, gpa, r),
{
    if r != npt_walk(mem, caps, ctx.ncr3, gpa) {
        let d = choose|d: NestedCached| #[trigger]
            cache.contains(d) && nested_usable(d, ctx.asid, gpa) && r == npt_resume_from(
                mem,
                caps,
                d,
                gpa,
            );
        assert(within.contains(d));
    }
}

} // verus!
