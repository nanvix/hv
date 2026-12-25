// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::prim::VpRef;

use super::*;

verus! {

/// The key of the slot of VP `i` of partition `p`.
pub open spec fn key(p: nat, i: nat) -> nat {
    p * MAX_VPS as nat + i
}

/// The VP whose slot has key `k` (`key`; `proofs::lemma_vp_of`). It's opaque, so that the port's and
/// the dispatch's queries, which only pass it on, don't take its arithmetic.
#[verifier::opaque]
pub open spec fn vp_of(k: nat) -> VpRef {
    VpRef { partition: k / MAX_VPS as nat, index: k % MAX_VPS as nat }
}

} // verus!
