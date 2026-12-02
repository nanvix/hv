// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the queue holds what hv wrote, and a wait that wrote fresh data completed last.

use crate::descriptor::Descriptor;
use crate::descriptor::spec::{Desc, decode};
use crate::regs::spec::*;
use crate::regs::{Hw, SLOTS};
use vstd::prelude::*;

use super::spec::*;

verus! {

/// Writing `descs[n]` to the next slot extends what the frame holds.
pub proof fn lemma_holds_more(
    before: Seq<u64>,
    after: Seq<u64>,
    start: u64,
    at: u64,
    descs: Seq<Descriptor>,
    n: int,
)
    requires
        holds_from(before, start, descs, n),
        start < SLOTS,
        0 <= n < descs.len() < SLOTS - 1,
        at == (start + n) % SLOTS as int,
        after == before.update(2 * at as int, descs[n].lo).update(2 * at as int + 1, descs[n].hi),
    ensures
        holds_from(after, start, descs, n + 1),
{
    assert forall|j: int| #![trigger descs[j]] 0 <= j < n + 1 implies slot(
        after,
        ((start + j) % SLOTS as int) as u64,
    ) == descs[j] by {
        let s = ((start + j) % SLOTS as int) as u64;
        if j < n {
            assert(s != at);
            assert(slot(before, s) == descs[j]);
        }
    }
}

/// After the wait goes to the slot after `descs`, the slots from `start` to the one after the
/// wait hold `descs` and then the wait.
pub proof fn lemma_queued(
    written: Seq<u64>,
    frame: Seq<u64>,
    start: u64,
    last: u64,
    descs: Seq<Descriptor>,
    wait: Descriptor,
)
    requires
        holds_from(written, start, descs, descs.len() as int),
        start < SLOTS,
        descs.len() < SLOTS - 1,
        last == (start + descs.len()) % SLOTS as int,
        frame == written.update(2 * last as int, wait.lo).update(2 * last as int + 1, wait.hi),
    ensures
        slots(start, ((start + descs.len() + 1) % SLOTS as int) as u64) == descs.len() + 1,
        queued(frame, start, ((start + descs.len() + 1) % SLOTS as int) as u64) == descs + seq![
            wait,
        ],
{
    let tail = ((start + descs.len() + 1) % SLOTS as int) as u64;
    let q = queued(frame, start, tail);
    let expected = descs + seq![wait];
    assert(q.len() == expected.len());
    assert forall|i: int| 0 <= i < q.len() implies q[i] == expected[i] by {
        let s = ((start + i) % SLOTS as int) as u64;
        if i < descs.len() {
            assert(s != last);
            assert(slot(written, s) == descs[i]);
        }
    }
    assert(q =~= expected);
}

/// Invalidations followed by a wait to the status word at `addr`, below 2^HAW, have no wait
/// that writes above it.
pub proof fn lemma_waits_below(
    hw: Hw,
    descs: Seq<Descriptor>,
    wait: Descriptor,
    addr: u64,
    data: u32,
)
    requires
        forall|i: int| 0 <= i < descs.len() ==> invalidation(#[trigger] descs[i]),
        decode(wait) == Some(Desc::Wait { addr, data }),
        addr >> hw.haw == 0,
    ensures
        waits_below(hw, descs + seq![wait]),
{
    let all = descs + seq![wait];
    assert forall|i: int| #![trigger decode(all[i])] 0 <= i < all.len() implies match decode(
        all[i],
    ) {
        Some(Desc::Wait { addr: a, .. }) => a >> hw.haw == 0,
        _ => true,
    } by {
        if i < descs.len() {
            assert(all[i] == descs[i]);
            assert(invalidation(descs[i]));
        }
    }
}

/// A wait to the status word at `addr` with data `data` that no earlier wait wrote, after
/// invalidations, completed if its data appears: so did everything before it, and the data is
/// now used.
pub proof fn lemma_waited(
    old_submitted: Seq<Descriptor>,
    descs: Seq<Descriptor>,
    wait: Descriptor,
    hw: Hw,
    addr: u64,
    data: u32,
)
    requires
        hw.submitted == old_submitted + (descs + seq![wait]),
        hw.completed <= hw.submitted.len(),
        fresh(old_submitted, addr, data),
        forall|i: int| 0 <= i < descs.len() ==> invalidation(#[trigger] descs[i]),
        decode(wait) == Some(Desc::Wait { addr, data }),
        data < u32::MAX,
        waited(hw, addr, data),
    ensures
        hw.completed == hw.submitted.len(),
        fresh(hw.submitted, addr, (data + 1) as u32),
{
    let k = choose|k: int|
        0 <= k < hw.completed && #[trigger] decode(hw.submitted[k]) == Some(
            Desc::Wait { addr, data },
        );
    let n = old_submitted.len() as int;
    if k < n {
        assert(hw.submitted[k] == old_submitted[k]);
        assert(decode(old_submitted[k]) == Some(Desc::Wait { addr, data }));
    } else if k < n + descs.len() {
        assert(hw.submitted[k] == descs[k - n]);
        assert(invalidation(descs[k - n]));
    }
    assert(k == hw.submitted.len() - 1);
    assert forall|j: int| #![trigger decode(hw.submitted[j])] 0 <= j < hw.submitted.len() implies (
    match decode(hw.submitted[j]) {
        Some(Desc::Wait { addr: a, data: d }) => a == addr ==> d < (data + 1) as u32,
        _ => true,
    }) by {
        if j < n {
            assert(hw.submitted[j] == old_submitted[j]);
        } else if j < n + descs.len() {
            assert(hw.submitted[j] == descs[j - n]);
            assert(invalidation(descs[j - n]));
        }
    }
}

} // verus!
