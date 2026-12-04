// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::scan::proofs::{lemma_count_bound, lemma_count_insert};
use super::scan::spec::count;
use super::spec::*;
use super::*;
use hv_spec::state::FrameState;

verus! {

/// Setting the code of `frame` to `code` gives the frame the owner that `code` stands for.
pub(super) proof fn lemma_set(before: FrameTable, after: FrameTable, frame: int, code: u16)
    requires
        before.inv(),
        0 <= frame < before.codes@.len(),
        after.codes@ == before.codes@.update(frame, code),
        after.limit == before.limit,
        valid_code(code),
    ensures
        after.inv(),
        after@ == before@.insert(frame as nat, state_of(code)),
{
    assert(after@ =~= before@.insert(frame as nat, state_of(code)));
}

/// Replacing the code `previous` of `frame` with `code` moves the frame out of hv's or the root's
/// count, if `previous` stands for either, and into it, if `code` does: the counts that `after`
/// should keep, which stay below its limit.
pub(super) proof fn lemma_recounted(
    before: FrameTable,
    after: FrameTable,
    frame: nat,
    previous: u16,
    code: u16,
)
    requires
        before.inv(),
        before.counted(),
        frame < before.codes@.len(),
        previous == before.codes@[frame as int],
        valid_code(code),
        after.limit == before.limit,
        after@ == before@.insert(frame, state_of(code)),
    ensures
        count(after@, FrameState::Hv, after.limit as nat) + (if previous == HV {
            1nat
        } else {
            0nat
        }) == before.hv + (if code == HV {
            1nat
        } else {
            0nat
        }),
        count(after@, FrameState::Root, after.limit as nat) + (if previous == ROOT {
            1nat
        } else {
            0nat
        }) == before.root + (if code == ROOT {
            1nat
        } else {
            0nat
        }),
        count(after@, FrameState::Hv, after.limit as nat) <= after.limit,
        count(after@, FrameState::Root, after.limit as nat) <= after.limit,
{
    let n = before.limit as nat;
    lemma_state_of_injective(previous);
    lemma_state_of_injective(code);
    assert(before@[frame] == state_of(previous));
    assert(state_of(HV) == FrameState::Hv && state_of(ROOT) == FrameState::Root);
    lemma_count_insert(before@, frame, state_of(code), FrameState::Hv, n);
    lemma_count_insert(before@, frame, state_of(code), FrameState::Root, n);
    lemma_count_bound(after@, FrameState::Hv, n);
    lemma_count_bound(after@, FrameState::Root, n);
}

/// Different valid codes stand for different owners.
pub(super) proof fn lemma_state_of_injective(code: u16)
    requires
        valid_code(code),
    ensures
        forall|other: u16|
            valid_code(other) && #[trigger] state_of(other) == state_of(code) ==> other == code,
{
}

} // verus!
