// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};
use vstd::prelude::*;

use super::*;

verus! {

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
