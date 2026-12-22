// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the root's copy of the MCFG.
use super::spec::*;
use crate::bytes::proofs::{lemma_u16_at, lemma_u64_at};
use crate::mcfg::spec::allocations;
use crate::mcfg::{ALLOCATION_LEN, FIXED_LEN, McfgAllocation};
use crate::write::proofs::{lemma_le16, lemma_le64};
use crate::write::spec::{le16, le64};
use vstd::prelude::*;

verus! {

/// The whole allocations of the MCFG `t` fit in it.
pub(super) proof fn lemma_count(t: Seq<u8>)
    requires
        t.len() >= FIXED_LEN,
    ensures
        0 <= count(t),
        whole(t) <= t.len(),
        allocations(t).len() == count(t),
{
}

/// The `i`th of `n` allocations ends at or before the `n`th's end.
pub(super) proof fn lemma_within(i: int, n: int)
    requires
        0 <= i < n,
    ensures
        i * ALLOCATION_LEN + ALLOCATION_LEN <= n * ALLOCATION_LEN,
{
    assert(i * 16 + 16 <= n * 16) by (nonlinear_arith)
        requires
            0 <= i < n,
    ;
}

/// The root's copy of the MCFG `t` lists `t`'s allocations and then `segment`'s at `ecam`.
pub(super) proof fn lemma_allocations(t: Seq<u8>, segment: u16, ecam: u64, c: Seq<u8>)
    requires
        t.len() >= FIXED_LEN,
        is_root_mcfg(t, segment, ecam, c),
    ensures
        allocations(c) == allocations(t).push(
            McfgAllocation { base_address: ecam, segment, start_bus: 0, end_bus: 0 },
        ),
{
    let n = count(t);
    let w = whole(t);
    lemma_count(t);
    let added = McfgAllocation { base_address: ecam, segment, start_bus: 0, end_bus: 0 };
    let a = allocations(c);
    let b = allocations(t).push(added);
    assert(count(c) == n + 1);
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        let p = FIXED_LEN + i * ALLOCATION_LEN;
        if i < n {
            lemma_within(i, n);
            assert forall|x: int| 0 <= x < ALLOCATION_LEN implies #[trigger] c[p + x] == t[p
                + x] by {
                assert(c.subrange(10, w)[p + x - 10] == t.subrange(10, w)[p + x - 10]);
            }
            lemma_u64_at(c, p, t, p, ALLOCATION_LEN as int, 0);
            lemma_u16_at(c, p, t, p, ALLOCATION_LEN as int, 8);
            assert(c[p + 10] == t[p + 10]);
            assert(c[p + 11] == t[p + 11]);
        } else {
            let bytes = allocation_bytes(segment, ecam);
            assert(p == w);
            assert forall|x: int| 0 <= x < ALLOCATION_LEN implies #[trigger] c[w + x] == bytes[0
                + x] by {
                assert(c.subrange(w, c.len() as int)[x] == c[w + x]);
            }
            assert forall|x: int| 0 <= x < 8 implies #[trigger] bytes[0 + x] == le64(ecam)[0
                + x] by {}
            assert forall|x: int| 0 <= x < 2 implies #[trigger] bytes[8 + x] == le16(segment)[0
                + x] by {}
            lemma_u64_at(c, w, bytes, 0, ALLOCATION_LEN as int, 0);
            lemma_u64_at(bytes, 0, le64(ecam), 0, 8, 0);
            lemma_le64(ecam);
            lemma_u16_at(c, w, bytes, 0, ALLOCATION_LEN as int, 8);
            lemma_u16_at(bytes, 8, le16(segment), 0, 2, 0);
            lemma_le16(segment);
            assert(c[w + 10] == bytes[10]);
            assert(c[w + 11] == bytes[11]);
        }
    }
    assert(a =~= b);
}

} // verus!
