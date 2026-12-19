// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::policy::{hypercall_msr, reference_tsc_msr};
use hv_spec::exit::time::{tsc_page_gfn, tsc_page_mapped};
use hv_spec::exit::{page_gfn, page_mapped};
use hv_spec::prim::*;
use hv_spec::state::{HypercallPage, Partition, State};
use vstd::prelude::*;

use super::super::spec::*;
use super::*;
use crate::ports::spec::pool_of;
use crate::ports::vps::MAX_VPS;

verus! {

/// The reference TSC MSR places its page by the hypercall MSR's bits: what `page_target` decides
/// for `msr` as partition `part`'s hypercall MSR, from `old`, its reference TSC MSR, is what hv-spec
/// decides for `msr` as its reference TSC MSR (`time::tsc_page_mapped`), and the guest page that
/// `msr` names is the same as either MSR.
pub(super) proof fn lemma_tsc_target(part: Partition, old: nat, msr: nat)
    requires
        old == part.hypercall_page.reference_tsc,
    ensures
        page_mapped(
            Partition { hypercall_page: HypercallPage { msr: old, ..part.hypercall_page }, ..part },
            msr,
        ) == tsc_page_mapped(part, msr),
        page_gfn(msr) == tsc_page_gfn(msr),
{
    assert(reference_tsc_msr::ENABLE == hypercall_msr::ENABLE);
    assert(reference_tsc_msr::PAGE_SHIFT == hypercall_msr::PAGE_SHIFT);
}

/// A table whose VP directory changed only child `p`'s hypercall page, to `page`, refines `pre`
/// with that page.
pub(super) proof fn lemma_page_set<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    page: HypercallPage,
)
    requires
        before.refines(pre),
        before.live(p),
        after == (Partitions { vps: after.vps, ..before }),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.held() == before.vps.held(),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        forall|q: nat| #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat|
            q != p ==> #[trigger] after.vps.hypercall_page(q) == before.vps.hypercall_page(q),
        after.vps.hypercall_page(p) == page,
    ensures
        after.refines(
            pre.with_partition(p, Partition { hypercall_page: page, ..pre.partitions[p] }),
        ),
        crate::partition::o1::call::kept(after, before),
{
    crate::partition::o1::call::lemma_kept_root(before, after);
    let post = pre.with_partition(p, Partition { hypercall_page: page, ..pre.partitions[p] });
    assert(pre.partitions[p] == before.child_view(p));
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert forall|q: PartitionId|
        #![trigger after.vps.vps(q)]
        after.vps.vps(q).is_empty() implies after.vps.metadata(q).is_empty() by {
        assert(before.vps.vps(q).is_empty() ==> before.vps.metadata(q).is_empty());
    }
    assert forall|q: PartitionId| #![trigger after.vps.vps(q)] !after.live(q) implies after.vps.vps(
        q,
    ).is_empty() by {
        assert(!before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle && i < MAX_VPS by {
        assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

} // verus!
