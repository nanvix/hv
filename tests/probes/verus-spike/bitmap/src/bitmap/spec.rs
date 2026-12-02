// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specification of the bitmap frame allocator: its view and its invariant.

use vstd::prelude::*;

verus! {

/// Whether bit `bit` of `word` is set.
pub open spec fn bit_set(word: u64, bit: u64) -> bool {
    (word >> bit) & 1 == 1
}

/// 1 for a free frame, 0 for an allocated one.
pub open spec fn free_indicator(allocated: bool) -> nat {
    if allocated {
        0
    } else {
        1
    }
}

/// The number of free frames in `frames`.
pub open spec fn num_free(frames: Seq<bool>) -> nat
    decreases frames.len(),
{
    if frames.len() == 0 {
        0
    } else {
        num_free(frames.drop_last()) + free_indicator(frames.last())
    }
}

impl View for super::FrameBitmap {
    type V = Seq<bool>;

    /// Frame `i` is allocated iff `self@[i]`.
    open(super) spec fn view(&self) -> Seq<bool> {
        Seq::new(self.frames as nat, |i: int| bit_set(self.words@[i / 64], (i % 64) as u64))
    }
}

impl super::FrameBitmap {
    /// The allocator's invariant: one bit per frame, the spare bits of the last word are set, and
    /// the free count is exact.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.words@.len() == (self.frames + 63) / 64
        &&& forall|w: int, bit: u64|
            0 <= w < self.words@.len() && bit < 64 && w * 64 + bit >= self.frames
                ==> #[trigger] bit_set(self.words@[w], bit)
        &&& self.free == num_free(self@)
    }
}

} // verus!
