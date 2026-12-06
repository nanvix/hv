// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bit-level facts behind the PBA's pending bits, and where an entry's delivery and a flush's
//! go.
use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::hvctl::message::proofs::lemma_ipi;
use crate::hvctl::message::spec::root_id;

verus! {

/// No bit of 0 is set.
pub proof fn lemma_zero(x: u32)
    ensures
        0u32 & x == 0,
{
    assert(0u32 & x == 0) by (bit_vector);
}

/// Setting or clearing bit `a` of `w` leaves its other bits as they were.
proof fn lemma_bit(w: u32, a: u32, b: u32)
    requires
        a < 32,
        b < 32,
    ensures
        (w | (1u32 << a)) & (1u32 << b) != 0 <==> a == b || w & (1u32 << b) != 0,
        (w & !(1u32 << a)) & (1u32 << b) != 0 <==> a != b && w & (1u32 << b) != 0,
{
    assert((w | (1u32 << a)) & (1u32 << b) != 0 <==> a == b || w & (1u32 << b) != 0) by (bit_vector)
        requires
            a < 32,
            b < 32,
    ;
    assert((w & !(1u32 << a)) & (1u32 << b) != 0 <==> a != b && w & (1u32 << b) != 0)
        by (bit_vector)
        requires
            a < 32,
            b < 32,
    ;
}

/// Setting or clearing entry `k`'s pending bit changes no other entry's.
pub proof fn lemma_with_pending(m: MsixView, k: int, on: bool, j: int)
    requires
        m.pending.len() == PBA_DWORDS,
        0 <= k < 256,
        0 <= j < 256,
    ensures
        pending(with_pending(m, k, on), j) == if j == k {
            on
        } else {
            pending(m, j)
        },
{
    if j / 32 == k / 32 {
        lemma_bit(m.pending[k / 32], (k % 32) as u32, (j % 32) as u32);
        assert(j == k <==> j % 32 == k % 32);
    }
}

/// What hv delivers for an entry is a dropped message, or an IPI to a root vCPU.
pub proof fn lemma_delivery(m: MsixView, k: int, cpus: Seq<Option<u32>>)
    ensures
        delivery(m, k, cpus) matches Some(i) ==> root_id(cpus, i.destination),
{
    let e = 4 * k;
    if delivery(m, k, cpus) is Some {
        lemma_ipi(m.table[e] as u64 | (m.table[e + 1] as u64) << 32, m.table[e + 2], cpus);
    }
}

/// Each IPI that a flush of the first `n` entries delivers goes to a root vCPU.
pub proof fn lemma_flushed(m: MsixView, open: bool, cpus: Seq<Option<u32>>, n: int)
    ensures
        forall|j: int|
            0 <= j < flushed(m, open, cpus, n).len() ==> (#[trigger] flushed(
                m,
                open,
                cpus,
                n,
            )[j] matches Some(i) ==> root_id(cpus, i.destination)),
    decreases n,
{
    if n > 0 {
        lemma_flushed(m, open, cpus, n - 1);
        lemma_delivery(m, n - 1, cpus);
        let before = flushed(m, open, cpus, n - 1);
        let d = delivery(m, n - 1, cpus);
        assert forall|j: int| 0 <= j < before.len() implies before.push(d)[j]
            == #[trigger] before[j] by {}
    }
}

} // verus!
