// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};
use vstd::prelude::*;

use hv_abi_verus::policy::{HANDLEABLE_MSRS, HYPERVISOR_MSRS};

use super::*;
use crate::hypercall::partition::handleable_msrs;
use crate::hypercall::partition::proofs::lemma_handleable_msrs;

verus! {

/// hv-abi's handleable MSRs lie outside the hypervisor range, where the fast paths' MSRs are. hv
/// has no fast path yet; once it has the hypercall page, its MSRs join the handleable ones.
pub proof fn lemma_handleable_plain(m: nat)
    requires
        handleable_msrs().contains(m),
    ensures
        !(HYPERVISOR_MSRS.first as nat <= m <= HYPERVISOR_MSRS.last as nat),
{
    lemma_handleable_msrs(m);
    let i = choose|i: int|
        0 <= i < HANDLEABLE_MSRS@.len() && #[trigger] HANDLEABLE_MSRS@[i] as nat == m;
    assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8
        || i == 9 || i == 10 || i == 11 || i == 12 || i == 13 || i == 14 || i == 15 || i == 16);
}

/// An MSR policy within the handleable MSRs holds no fast path's MSRs, so it's valid as far as fast
/// paths go.
pub proof fn lemma_msr_policy_plain(s: State, p: PartitionId, set: Set<nat>)
    requires
        set.subset_of(handleable_msrs()),
    ensures
        msr_policy_valid(s, p, set),
        forall|f: nat| #[trigger] msrs(f).disjoint(set),
{
    let page = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
    page.to_set_ensures();
    assert forall|f: nat| #[trigger] msrs(f).disjoint(set) by {
        if f == 0 {
            assert forall|m: nat| msrs(f).contains(m) implies !set.contains(m) by {
                let i = choose|i: int| 0 <= i < page.len() && page[i] == m;
                assert(i == 0 || i == 1);
                if set.contains(m) {
                    lemma_handleable_plain(m);
                }
            }
        }
    }
}

/// Fast path `f`, which needs another, isn't fast path 0, which needs none, so it has no MSRs.
proof fn lemma_needing(f: nat, g: nat)
    requires
        needs(f, g),
    ensures
        f != 0,
        msrs(f) == Set::<nat>::empty(),
{
    lemma_pow2_pos(g);
    if f == 0 {
        assert(0nat / pow2(g) == 0) by (nonlinear_arith)
            requires
                pow2(g) > 0,
        ;
    }
}

/// A partition without a hypercall policy uses no fast path that needs another: such a fast path
/// has no MSRs, and none of its calls are in an empty policy.
pub proof fn lemma_needs_met_plain(part: Partition)
    requires
        part.hypercall_policy.is_empty(),
    ensures
        needs_met(part),
{
    assert forall|f: nat, g: nat| #[trigger] needs(f, g) && uses(part, f) implies uses(part, g) by {
        lemma_needing(f, g);
        if calls(f).subset_of(part.hypercall_policy) {
            assert(calls(f) =~= Set::<nat>::empty());
        }
    }
}

} // verus!
