// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about reads of a child's memory.

use vstd::prelude::*;

verus! {

/// The word at `gpa` in a frame below 2^40 lies at an 8-byte-aligned host address below 2^52, at
/// `gpa`'s offset in the frame.
pub(super) proof fn lemma_word(frame: u64, gpa: u64)
    requires
        frame < 0x100_0000_0000,
        gpa & 7 == 0,
    ensures
        ((frame << 12) | (gpa & 0xfff)) & 7 == 0,
        ((frame << 12) | (gpa & 0xfff)) < 0x10_0000_0000_0000,
        ((frame << 12) | (gpa & 0xfff)) == frame * 4096 + gpa % 4096,
{
    assert(((frame << 12) | (gpa & 0xfff)) & 7 == 0 && ((frame << 12) | (gpa & 0xfff))
        < 0x10_0000_0000_0000 && ((frame << 12) | (gpa & 0xfff)) == add(
        mul(frame, 4096),
        gpa % 4096,
    )) by (bit_vector)
        requires
            frame < 0x100_0000_0000,
            gpa & 7 == 0,
    ;
}

} // verus!
