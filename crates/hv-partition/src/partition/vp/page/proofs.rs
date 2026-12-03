// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::abi::decode::vp::page_regs;
use hv_spec::abi::decode::{le_u64, le_u128};
use hv_spec::prim::*;
use vstd::prelude::*;

use super::super::spec::regs_of;

verus! {

/// Appending register `first + k` of a group, with its value at `off + width * k` in register page
/// `p`, to fields that hold the group's first `k` registers after `n` others extends them by it.
pub(super) proof fn lemma_group_step(
    before: Seq<(u32, u128)>,
    mid: Seq<(u32, u128)>,
    after: Seq<(u32, u128)>,
    p: Seq<u8>,
    n: int,
    k: int,
    first: nat,
    off: int,
    width: int,
    value: u128,
)
    requires
        0 <= n,
        0 <= k,
        n + k < mid.len(),
        first + k <= u32::MAX,
        mid.take(n) == before.take(n),
        regs_of(mid.take(n + k)) == regs_of(before.take(n)).union_prefer_right(
            page_regs(p, first, k as nat, off, width),
        ),
        forall|j: int| n <= j < n + k ==> #[trigger] mid[j].0 == first + (j - n),
        value as int == if width == 16 {
            le_u128(p, off + width * k) as int
        } else {
            le_u64(p, off + width * k) as int
        },
        after == mid.update(n + k, ((first + k) as u32, value)),
    ensures
        after.take(n) == before.take(n),
        regs_of(after.take(n + k + 1)) == regs_of(before.take(n)).union_prefer_right(
            page_regs(p, first, (k + 1) as nat, off, width),
        ),
        forall|j: int| n <= j < n + k + 1 ==> #[trigger] after[j].0 == first + (j - n),
{
    assert(after.take(n) =~= mid.take(n));
    assert(after.take(n + k) =~= mid.take(n + k));
    assert(after.take(n + k + 1).drop_last() =~= after.take(n + k));
    let regs = regs_of(before.take(n));
    let group = page_regs(p, first, k as nat, off, width);
    assert(regs.union_prefer_right(group).insert((first + k) as nat, value as int)
        =~= regs.union_prefer_right(group.insert((first + k) as nat, value as int)));
}

} // verus!
