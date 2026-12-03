// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::HANDLEABLE_MSRS;
use hv_partition::ports::spec::msr_set;

use super::spec::bit_holds;

verus! {

/// The MSRs of the first `k + 1` ranges: those of the first `k`, and range `k`'s.
pub proof fn lemma_msr_set_take(ranges: Seq<(u32, u32)>, k: int)
    requires
        0 <= k < ranges.len(),
    ensures
        msr_set(ranges.take(k + 1)) == msr_set(ranges.take(k)).union(
            Set::<nat>::range(ranges[k].0 as nat, ranges[k].1 as nat + 1),
        ),
{
    assert(ranges.take(k + 1).drop_last() =~= ranges.take(k));
    assert(ranges.take(k + 1).last() == ranges[k]);
}

/// Setting bit `k` of a policy word whose bits from `k` up are clear, if `held`, keeps its lower
/// bits, and gives bit `k` the value of `held`.
pub proof fn lemma_bits_step(w: u64, next: u64, k: u64, held: bool, msrs: Set<nat>)
    requires
        k < 16,
        w >> k == 0,
        forall|j: int| 0 <= j < k ==> #[trigger] bit_holds(w, j, msrs),
        held == msrs.contains(HANDLEABLE_MSRS@[k as int] as nat),
        next == if held {
            w | (1u64 << k)
        } else {
            w
        },
    ensures
        next >> (k + 1) == 0,
        forall|j: int| 0 <= j <= k ==> #[trigger] bit_holds(next, j, msrs),
{
    let set = w | (1u64 << k);
    assert(set >> (k + 1) == 0 && w >> (k + 1) == 0 && (set >> k) & 1 == 1 && (w >> k) & 1 == 0)
        by (bit_vector)
        requires
            k < 16,
            w >> k == 0,
            set == w | (1u64 << k),
    ;
    assert(forall|j: u64| j < k ==> #[trigger] ((set >> j) & 1) == (w >> j) & 1) by (bit_vector)
        requires
            k < 16,
            set == w | (1u64 << k),
    ;
    assert forall|j: int| 0 <= j <= k implies #[trigger] bit_holds(next, j, msrs) by {
        if j < k {
            assert(bit_holds(w, j, msrs));
            assert((set >> (j as u64)) & 1 == (w >> (j as u64)) & 1);
        }
    }
}

} // verus!
