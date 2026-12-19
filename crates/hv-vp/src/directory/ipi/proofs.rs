// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::spec::{bits, reported};
use hv_abi_verus::vp::WakeSet;
use vstd::prelude::*;

verus! {

pub(super) proof fn lemma_empty(w: WakeSet)
    requires
        forall|k: int| 0 <= k < 32 ==> #[trigger] w.0@[k] == 0,
    ensures
        bits(w) == reported(None),
{
    assert forall|i: int| 0 <= i < 256 implies !#[trigger] bits(w)[i] by {
        let b = (i % 8) as u64;
        assert((0u8 >> b) & 1 == 0) by (bit_vector);
    }
    assert(bits(w) =~= reported(None));
}

pub(super) proof fn lemma_insert(before: WakeSet, after: WakeSet, i: u64)
    requires
        i < 256,
        after.0@ == before.0@.update((i / 8) as int, before.0@[(i / 8) as int] | (1u8 << (i % 8))),
    ensures
        bits(after) == bits(before).update(i as int, true),
        bits(after).contains(true),
{
    assert forall|j: int| 0 <= j < 256 implies #[trigger] bits(after)[j] == (j == i || bits(
        before,
    )[j]) by {
        if j / 8 == i / 8 {
            let w = before.0@[j / 8];
            let a = i % 8;
            let b = (j % 8) as u64;
            assert(a < 8 && b < 8 ==> (((w | (1u8 << a)) >> b) & 1 == 1 <==> a == b || (w >> b) & 1
                == 1)) by (bit_vector);
        }
    }
    assert(bits(after) =~= bits(before).update(i as int, true));
    assert(bits(after)[i as int]);
}

pub(super) proof fn lemma_report(w: WakeSet, result: Option<WakeSet>)
    requires
        result == if bits(w).contains(true) {
            Some(w)
        } else {
            None
        },
    ensures
        reported(result) == bits(w),
{
    if result is None {
        assert forall|j: int| 0 <= j < 256 implies !#[trigger] bits(w)[j] by {
            if bits(w)[j] {
                assert(bits(w).contains(true));
            }
        }
        assert(reported(result) =~= bits(w));
    }
}

} // verus!
