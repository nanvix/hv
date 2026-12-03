// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// Adding the exceptions that every child intercepts sets them, and keeps every other bit.
pub proof fn lemma_add_child_exceptions(mine: u32)
    ensures
        (mine | CHILD_EXCEPTIONS) & CHILD_EXCEPTIONS == CHILD_EXCEPTIONS,
        mine & !(mine | CHILD_EXCEPTIONS) == 0,
{
    let child = CHILD_EXCEPTIONS;
    assert((mine | child) & child == child) by (bit_vector);
    assert(mine & !(mine | child) == 0) by (bit_vector);
}

} // verus!
