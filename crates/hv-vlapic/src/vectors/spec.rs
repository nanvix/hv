// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vectors that a vector set holds.

use vstd::prelude::*;

use super::VectorSet;

verus! {

/// Whether `words` holds vector `v`: bit `v % 64` of word `v / 64`.
pub open spec fn flag(words: [u64; 4], v: int) -> bool {
    words@[v / 64] & 1u64 << (v % 64) as u64 != 0
}

impl View for VectorSet {
    type V = Seq<bool>;

    /// One flag per vector, 0 to 255.
    open(super) spec fn view(&self) -> Seq<bool> {
        Seq::new(256, |v: int| flag(self.words, v))
    }
}

} // verus!
