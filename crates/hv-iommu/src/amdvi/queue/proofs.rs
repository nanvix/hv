// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the command buffer holds what hv wrote, and a COMPLETION_WAIT that stored fresh data
//! finished last.

use vstd::prelude::*;

use super::spec::*;
use crate::amdvi::command::Command;
use crate::amdvi::command::spec::{Cmd, decode};
use crate::amdvi::unit::spec::{fresh, queued, settled, slot, slots, stores_to, waited};
use crate::amdvi::unit::{Hw, SLOTS};

verus! {

/// Writing `cmds[n]` to the next entry extends what the frame holds.
pub proof fn lemma_holds_more(
    before: Seq<u64>,
    after: Seq<u64>,
    start: u64,
    at: u64,
    cmds: Seq<Command>,
    n: int,
)
    requires
        holds_from(before, start, cmds, n),
        start < SLOTS,
        0 <= n < cmds.len() < SLOTS - 1,
        at == (start + n) % SLOTS as int,
        after == before.update(2 * at as int, cmds[n].lo).update(2 * at as int + 1, cmds[n].hi),
    ensures
        holds_from(after, start, cmds, n + 1),
{
    assert forall|j: int| #![trigger cmds[j]] 0 <= j < n + 1 implies slot(
        after,
        ((start + j) % SLOTS as int) as u64,
    ) == cmds[j] by {
        let s = ((start + j) % SLOTS as int) as u64;
        if j < n {
            assert(s != at);
            assert(slot(before, s) == cmds[j]);
        }
    }
}

/// After the COMPLETION_WAIT goes to the entry after `cmds`, the entries from `start` to the one
/// after it hold `cmds` and then the COMPLETION_WAIT, each of which the model decodes, and whose
/// only COMPLETION_WAIT stores to `addr`, after `submitted`, whose data there, from the `from`th
/// on, was below `data`.
pub proof fn lemma_queued(
    written: Seq<u64>,
    frame: Seq<u64>,
    start: u64,
    last: u64,
    cmds: Seq<Command>,
    wait: Command,
    from: int,
    addr: u64,
    data: u64,
    submitted: Seq<Command>,
)
    requires
        holds_from(written, start, cmds, cmds.len() as int),
        start < SLOTS,
        cmds.len() < SLOTS - 1,
        last == (start + cmds.len()) % SLOTS as int,
        frame == written.update(2 * last as int, wait.lo).update(2 * last as int + 1, wait.hi),
        forall|i: int| 0 <= i < cmds.len() ==> invalidation(#[trigger] cmds[i]),
        decode(wait) == Some(Cmd::Wait { addr, data }),
        fresh(submitted, from, addr, data),
        data < u64::MAX,
    ensures
        slots(start, ((start + cmds.len() + 1) % SLOTS as int) as u64) == cmds.len() + 1,
        queued(frame, start, ((start + cmds.len() + 1) % SLOTS as int) as u64) == cmds + seq![wait],
        forall|i: int|
            0 <= i < cmds.len() + 1 ==> decode(#[trigger] (cmds + seq![wait])[i]) is Some,
        stores_to(queued(frame, start, ((start + cmds.len() + 1) % SLOTS as int) as u64), addr),
        fresh(submitted + (cmds + seq![wait]), from, addr, (data + 1) as u64),
{
    let tail = ((start + cmds.len() + 1) % SLOTS as int) as u64;
    let q = queued(frame, start, tail);
    let expected = cmds + seq![wait];
    assert(q.len() == expected.len());
    assert forall|i: int| 0 <= i < q.len() implies q[i] == expected[i] by {
        let s = ((start + i) % SLOTS as int) as u64;
        if i < cmds.len() {
            assert(s != last);
            assert(slot(written, s) == cmds[i]);
        }
    }
    assert(q =~= expected);
    assert forall|i: int| #![trigger decode(q[i])] 0 <= i < q.len() implies decode(q[i]) is Some
        && match decode(q[i]) {
        Some(Cmd::Wait { addr: a, .. }) => a == addr,
        _ => true,
    } by {
        if i < cmds.len() {
            assert(invalidation(cmds[i]));
        }
    }
    let all = submitted + (cmds + seq![wait]);
    let n = submitted.len() as int;
    assert forall|j: int|
        #![trigger decode(all[j])]
        0 <= j < all.len() && from <= j implies match decode(all[j]) {
        Some(Cmd::Wait { addr: a, data: d }) => a == addr ==> d < (data + 1) as u64,
        _ => true,
    } by {
        if j < n {
            assert(all[j] == submitted[j]);
        } else if j < n + cmds.len() {
            assert(all[j] == cmds[j - n]);
            assert(invalidation(cmds[j - n]));
        }
    }
}

/// A COMPLETION_WAIT after invalidations, whose data no earlier COMPLETION_WAIT to the same word
/// from the `from`th command on stored, finished if one from the `from`th on stored its data: it's
/// the last command.
pub proof fn lemma_waited(
    old_submitted: Seq<Command>,
    cmds: Seq<Command>,
    wait: Command,
    hw: Hw,
    from: int,
    addr: u64,
    data: u64,
)
    requires
        hw.submitted == old_submitted + (cmds + seq![wait]),
        fresh(old_submitted, from, addr, data),
        forall|i: int| 0 <= i < cmds.len() ==> invalidation(#[trigger] cmds[i]),
        decode(wait) == Some(Cmd::Wait { addr, data }),
        waited(hw, from, addr, data),
    ensures
        hw.finished.contains(hw.submitted.len() - 1),
{
    let k = choose|k: int|
        0 <= k < hw.submitted.len() && from <= k && hw.finished.contains(k) && #[trigger] decode(
            hw.submitted[k],
        ) == Some(Cmd::Wait { addr, data });
    let n = old_submitted.len() as int;
    if k < n {
        assert(hw.submitted[k] == old_submitted[k]);
        assert(decode(old_submitted[k]) == Some(Cmd::Wait { addr, data }));
    } else if k < n + cmds.len() {
        assert(hw.submitted[k] == cmds[k - n]);
        assert(invalidation(cmds[k - n]));
    }
    assert(k == hw.submitted.len() - 1);
}

/// A request's COMPLETION_WAIT, the last command, has finished, and so has every earlier one to the
/// word: so has every COMPLETION_WAIT to it, and none stores to it again.
pub proof fn lemma_settled(pre: Hw, hw: Hw, cmds: Seq<Command>, wait: Command, addr: u64)
    requires
        hw.submitted == pre.submitted + (cmds + seq![wait]),
        settled(pre, addr),
        pre.finished.subset_of(hw.finished),
        forall|i: int| 0 <= i < cmds.len() ==> invalidation(#[trigger] cmds[i]),
        hw.finished.contains(hw.submitted.len() - 1),
    ensures
        settled(hw, addr),
{
    let n = pre.submitted.len() as int;
    assert forall|k: int|
        #![trigger decode(hw.submitted[k])]
        0 <= k < hw.submitted.len() implies match decode(hw.submitted[k]) {
        Some(Cmd::Wait { addr: a, .. }) => a == addr ==> hw.finished.contains(k),
        _ => true,
    } by {
        if k < n {
            assert(hw.submitted[k] == pre.submitted[k]);
        } else if k < n + cmds.len() {
            assert(hw.submitted[k] == cmds[k - n]);
            assert(invalidation(cmds[k - n]));
        }
    }
}

} // verus!
