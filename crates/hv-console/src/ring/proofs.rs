// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the log ring.

use vstd::prelude::*;

use super::spec::{kept, tail};
use super::{CAPACITY, LogRing};

verus! {

/// Two stream positions less than [`CAPACITY`] apart use different slots.
proof fn lemma_slots_differ(p: int, q: int)
    requires
        0 <= p < q < p + CAPACITY,
    ensures
        p % (CAPACITY as int) != q % (CAPACITY as int),
{
}

/// Writing `b` at the next stream position appends it to the bytes that the ring keeps.
proof fn lemma_append(before: LogRing, after: LogRing, b: u8)
    requires
        before.written < u64::MAX,
        after.written == before.written + 1,
        after.bytes@ == before.bytes@.update(before.written as int % (CAPACITY as int), b),
    ensures
        after@ == tail(before@.push(b), CAPACITY as nat),
{
    let (w, n) = (before.written as int, CAPACITY as int);
    let expected = tail(before@.push(b), CAPACITY as nat);
    assert forall|i: int| 0 <= i < after@.len() implies #[trigger] after@[i] == expected[i] by {
        let p = after.written - kept(after.written) + i;
        if p < w {
            lemma_slots_differ(p, w);
        }
    }
    assert(after@ =~= expected);
}

/// Keeping the tail of a sequence and then appending to it keeps the same tail as appending
/// first.
proof fn lemma_tail_push<T>(s: Seq<T>, x: T)
    ensures
        tail(tail(s, CAPACITY as nat).push(x), CAPACITY as nat) == tail(s.push(x), CAPACITY as nat),
{
    assert(tail(tail(s, CAPACITY as nat).push(x), CAPACITY as nat) =~= tail(
        s.push(x),
        CAPACITY as nat,
    ));
}

/// One step of `write`: writing `data[i]` at the next stream position turns the kept bytes of
/// `prefix + data[..i]` into those of `prefix + data[..i + 1]`.
pub(super) proof fn lemma_write_byte(
    before: LogRing,
    after: LogRing,
    prefix: Seq<u8>,
    data: Seq<u8>,
    i: int,
)
    requires
        0 <= i < data.len(),
        before@ == tail(prefix + data.take(i), CAPACITY as nat),
        before.written < u64::MAX,
        after.written == before.written + 1,
        after.bytes@ == before.bytes@.update(before.written as int % (CAPACITY as int), data[i]),
    ensures
        after@ == tail(prefix + data.take(i + 1), CAPACITY as nat),
{
    lemma_append(before, after, data[i]);
    lemma_tail_push(prefix + data.take(i), data[i]);
    assert(prefix + data.take(i + 1) =~= (prefix + data.take(i)).push(data[i]));
}

} // verus!
