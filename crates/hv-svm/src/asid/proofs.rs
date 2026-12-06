// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pool against hv-hwspec's model of what a processor caches under SVM (`svm::tlb`). With the
//! ASIDs and TLB_CONTROL that its pool gives each VMRUN, what a CPU's processor caches under one of
//! the pool's ASIDs stands for the nested root that the CPU handed the ASID out for, hv-virt's tag
//! (`Caches::under`), until a flush retires the ASID or the CPU leaves the epoch. Each step of the
//! CPU keeps the invariant between its pool and its caches (`Caches::inv`):
//! - a VMRUN runs the guest with an ASID that stands for its block's nested root, so that the guest
//!   can use only what stands for that root (`lemma_vmrun`);
//! - a flush leaves nothing standing for the roots that it drops at once: a partition's flush
//!   retires the ASIDs that stand for its root, and owes nothing more (`lemma_retire`), and a flush
//!   of everything starts an epoch, which owes a flush of every ASID at the next VMRUN
//!   (`lemma_flush_all`);
//! - and the pool's other steps, and evictions, only take mappings away from what stands for each
//!   root (`lemma_assign`, `lemma_entered`, `lemma_evict`).
//!
//! The host's own mappings, with ASID 0, stand for nothing.

use hv_hwspec::svm::tlb::*;
use vstd::prelude::*;

use super::*;

verus! {

/// No mappings.
pub open spec fn none() -> SvmTlbState {
    SvmTlbState { nested: Set::empty(), linear: Set::empty() }
}

/// The mappings of `tlb` under the ASIDs in `asids`.
pub open spec fn slice(tlb: SvmTlbState, asids: ISet<u32>) -> SvmTlbState {
    SvmTlbState {
        nested: tlb.nested.filter(|c: NestedCached| asids.contains(c.asid)),
        linear: tlb.linear.filter(|c: LinearCached| asids.contains(c.asid)),
    }
}

/// A CPU's ASIDs and what its processor caches: its pool, the processor's mappings, and the epoch
/// of the last VMRUN that flushed every ASID (`Pool::spec_epoch`), 0 before the first.
pub struct Caches {
    pub pool: Pool,
    pub tlb: SvmTlbState,
    pub flushed: nat,
}

impl Caches {
    /// Whether guest ASID `asid` stands for nested root `root`: the CPU handed it out for that
    /// root in its current epoch, after a VMRUN in the epoch flushed every ASID, and no flush has
    /// retired it since.
    pub open spec fn stands(self, asid: u32, root: u64) -> bool {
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
        post.tlb == pre.tlb && post.flushed == pre.flushed,
        post.pool.wf(),
        post.pool.kept(pre.pool),
        pre.pool.owed() ==> post.pool.owed(),
    ensures
        post.inv(),
        pre.shrinks(post),
{
    lemma_kept(pre, post);
}

/// A VMRUN with `r` that enters the guest, which `assign` gave a block with nested root `root`, the
/// VMRUN's N_CR3, keeps the invariant, with every ASID flushed in the pool's epoch by the VMRUN's
/// flush, and only takes mappings away from what stands for each nested root. The guest runs with
/// an ASID that stands for its block's nested root, so every mapping that it can use stands for
/// that root (`svm::tlb::nested_usable`).
pub proof fn lemma_vmrun(pre: Caches, post: Caches, r: Assigned, root: u64)
    requires
        pre.inv(),
        post.pool == pre.pool,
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

/// An eviction, which a #VMEXIT may make too, as may a VMRUN that its checks refuse
/// (`vmrun_tlb` with `entered` false), keeps the invariant, and only takes mappings away from what
/// stands for each nested root.
pub proof fn lemma_evict(pre: Caches, post: Caches)
    requires
        pre.inv(),
        post.pool == pre.pool && post.flushed == pre.flushed,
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

/// `entered`, after the VMRUN with `r`, keeps the invariant, and only takes mappings away from
/// what stands for each nested root. With TLB_CONTROL 1, that VMRUN flushed every ASID in `r`'s
/// generation or later (`lemma_vmrun`), so the flush that `entered` acknowledges happened.
pub proof fn lemma_entered(pre: Caches, post: Caches, r: Assigned)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed,
        post.pool.wf(),
        post.pool.kept(pre.pool),
        post.pool.owed() == (pre.pool.owed() && !pre.pool.acknowledges(r)),
        r.tlb_control == 1 ==> r.generation as nat <= pre.flushed,
    ensures
        post.inv(),
        pre.shrinks(post),
{
    lemma_kept(pre, post);
}

/// A partition's or a VP's flush `f` retires ASIDs rather than flushing them: it keeps the
/// invariant and what the CPU owes, only takes mappings away from what stands for each nested
/// root, and at once leaves nothing standing for the root that it drops (hv-virt's
/// `Flush::drops`), a partition's flush its nested root. The retired ASIDs' mappings stay cached,
/// but stand for nothing.
pub proof fn lemma_retire(pre: Caches, post: Caches, f: Flush)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed,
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
        post.tlb == pre.tlb && post.flushed == pre.flushed,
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

/// A step of the pool that keeps its epoch, with the nested root that each ASID handed out in it
/// stands for, retiring some ASIDs perhaps, or that starts a later epoch, which owes a flush of
/// every ASID; after which the CPU owes such a flush unless a VMRUN in the epoch has made one. It
/// keeps the invariant, and only takes mappings away from what stands for each nested root.
proof fn lemma_kept(pre: Caches, post: Caches)
    requires
        pre.inv(),
        post.tlb == pre.tlb && post.flushed == pre.flushed,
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
        post.tlb == pre.tlb && post.flushed == pre.flushed,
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

} // verus!
