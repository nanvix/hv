// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};
use vstd::prelude::*;

use super::*;

verus! {

/// Fast path `f`, which needs another, isn't one of those with MSRs, fast paths 0, 3, 4, and 5,
/// which need none, so it has no MSRs.
proof fn lemma_needing(f: nat, g: nat)
    requires
        needs(f, g),
    ensures
        f != 0 && f != 3 && f != 4 && f != 5,
        msrs(f) == Set::<nat>::empty(),
{
    lemma_pow2_pos(g);
    if f == 0 || f == 3 || f == 4 || f == 5 {
        assert(FAST_PATH_NEEDS@[f as int] == 0);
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

/// Fast path 5's MSRs are those of hv-abi's list of them, `MTRR_MSRS`: each MSR of the list, and
/// only those.
pub proof fn lemma_mtrr_msrs()
    ensures
        forall|j: int|
            0 <= j < MTRR_MSRS@.len() ==> #[trigger] msrs(5).contains(MTRR_MSRS@[j] as nat),
        forall|m: nat| #[trigger]
            msrs(5).contains(m) ==> exists|j: int|
                0 <= j < MTRR_MSRS@.len() && MTRR_MSRS@[j] as nat == m,
{
    reveal(mtrr_msrs);
    let list = MTRR_MSRS@.map_values(|m: u32| m as nat);
    list.to_set_ensures();
    assert forall|j: int| 0 <= j < MTRR_MSRS@.len() implies #[trigger] msrs(5).contains(
        MTRR_MSRS@[j] as nat,
    ) by {
        assert(list[j] == MTRR_MSRS@[j] as nat);
        assert(list.contains(list[j]));
    }
    assert forall|m: nat| #[trigger] msrs(5).contains(m) implies exists|j: int|
        0 <= j < MTRR_MSRS@.len() && MTRR_MSRS@[j] as nat == m by {
        let j = choose|j: int| 0 <= j < list.len() && list[j] == m;
        assert(MTRR_MSRS@[j] as nat == m);
    }
}

} // verus!
