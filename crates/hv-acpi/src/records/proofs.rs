// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for record arrays.
use super::RecordKind;
use super::spec::*;
use vstd::prelude::*;

verus! {

/// Taking the first of `count` records leaves the `count - 1` records after it.
pub(super) proof fn lemma_next<K: RecordKind>(t: Seq<u8>, pos: int, count: int)
    requires
        0 <= pos,
        0 < count,
        0 < K::spec_size(),
        pos + count * K::spec_size() <= t.len(),
    ensures
        pos + K::spec_size() + (count - 1) * K::spec_size() <= t.len(),
        records::<K>(t, pos, count)[0] == K::spec_decode(t, pos),
        records::<K>(t, pos, count).drop_first() == records::<K>(
            t,
            pos + K::spec_size(),
            count - 1,
        ),
{
    let size = K::spec_size() as int;
    let all = records::<K>(t, pos, count);
    let rest = records::<K>(t, pos + size, count - 1);
    assert(count * size == size + (count - 1) * size) by (nonlinear_arith);
    assert forall|i: int| 0 <= i < count - 1 implies #[trigger] all.drop_first()[i] == rest[i] by {
        assert((i + 1) * size == size + i * size) by (nonlinear_arith);
    }
    assert(all.drop_first() =~= rest);
}

} // verus!
