// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::spec::*;
use super::*;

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

} // verus!
