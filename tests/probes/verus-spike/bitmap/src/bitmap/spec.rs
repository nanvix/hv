// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specification of the bitmap frame allocator: its view and its invariant.

use vstd::prelude::*;

verus! {

/// Whether bit `bit` of `word` is set.
pub open spec fn bit_set(word: u64, bit: u64) -> bool {
    (word >> bit) & 1 == 1
}

impl View for super::FrameBitmap {
    type V = Seq<bool>;

    /// Frame `i` is allocated iff `self@[i]`.
    open(super) spec fn view(&self) -> Seq<bool> {
        Seq::new(self.frames as nat, |i: int| bit_set(self.words@[i / 64], (i % 64) as u64))
    }
}

impl super::FrameBitmap {
    /// The allocator's invariant: one bit per frame, and the spare bits of the last word are set.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.words@.len() == (self.frames + 63) / 64
        &&& forall|w: int, bit: u64|
            0 <= w < self.words@.len() && bit < 64 && w * 64 + bit >= self.frames
                ==> #[trigger] bit_set(self.words@[w], bit)
    }
}

} // verus!
