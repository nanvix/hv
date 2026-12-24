// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// The key of the slot of VP `i` of partition `p`.
pub open spec fn key(p: nat, i: nat) -> nat {
    p * MAX_VPS as nat + i
}

/// The partition whose slot has key `k` (`key`; `proofs::lemma_partition_of`). It's opaque, so that
/// the port's and the dispatch's queries, which only pass it on, don't take its arithmetic.
#[verifier::opaque]
pub open spec fn partition_of(k: nat) -> nat {
    k / MAX_VPS as nat
}

} // verus!
