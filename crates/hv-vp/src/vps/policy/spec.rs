// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::HANDLEABLE_MSRS;
use hv_spec::hypercall::partition::handleable_msrs;
use hv_spec::hypercall::partition::proofs::lemma_handleable_msrs;

use super::ALL;

verus! {

/// Bit `k` of policy word `w` says whether `msrs` holds hv-abi's `HANDLEABLE_MSRS[k]`.
pub open spec fn bit_holds(w: u64, k: int, msrs: Set<nat>) -> bool {
    ((w >> k as u64) & 1 == 1) == msrs.contains(HANDLEABLE_MSRS@[k] as nat)
}

/// Policy word `w` holds the MSRs of `msrs` that hv can handle: bit `k` for hv-abi's
/// `HANDLEABLE_MSRS[k]`, and no bit from 16 up.
pub open spec fn policy_holds(w: u64, msrs: Set<nat>) -> bool {
    &&& w >> 16u64 == 0
    &&& forall|k: int| 0 <= k < 16 ==> #[trigger] bit_holds(w, k, msrs)
}

/// A new child's policy word holds every MSR that hv can handle.
pub proof fn lemma_all()
    ensures
        policy_holds(ALL, handleable_msrs()),
{
    assert(forall|k: u64| k < 16 ==> #[trigger] ((0xffffu64 >> k) & 1) == 1) by (bit_vector);
    assert(0xffffu64 >> 16u64 == 0) by (bit_vector);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] bit_holds(ALL, k, handleable_msrs()) by {
        lemma_handleable_msrs(HANDLEABLE_MSRS@[k] as nat);
        assert((0xffffu64 >> (k as u64)) & 1 == 1);
    }
}

} // verus!
