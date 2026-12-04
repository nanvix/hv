// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::HANDLEABLE_MSRS;

verus! {

/// Bit `k` of policy word `w` says whether `msrs` holds hv-abi's `HANDLEABLE_MSRS[k]`.
pub open spec fn bit_holds(w: u64, k: int, msrs: Set<nat>) -> bool {
    ((w >> k as u64) & 1 == 1) == msrs.contains(HANDLEABLE_MSRS@[k] as nat)
}

/// Policy word `w` holds the MSRs of `msrs` that hv can handle: bit `k` for hv-abi's
/// `HANDLEABLE_MSRS[k]`, and no bit past the list's.
pub open spec fn policy_holds(w: u64, msrs: Set<nat>) -> bool {
    &&& w >> (HANDLEABLE_MSRS@.len() as u64) == 0
    &&& forall|k: int| 0 <= k < HANDLEABLE_MSRS@.len() ==> #[trigger] bit_holds(w, k, msrs)
}

} // verus!
