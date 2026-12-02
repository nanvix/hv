// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the bitmap frame allocator.

use vstd::prelude::*;

use super::FrameBitmap;
use super::spec::bit_set;

verus! {

/// Bit `bit` of `u64::MAX << shift` is set iff `bit >= shift`.
#[verifier::bit_vector]
proof fn lemma_mask_bit(shift: u64, bit: u64)
    requires
        shift < 64,
        bit < 64,
    ensures
        ((u64::MAX << shift) >> bit) & 1 == 1 <==> bit >= shift,
{
}

/// No bit of 0 is set, and every bit of `u64::MAX` is.
#[verifier::bit_vector]
proof fn lemma_uniform_bit(bit: u64)
    requires
        bit < 64,
    ensures
        (0u64 >> bit) & 1 != 1,
        (u64::MAX >> bit) & 1 == 1,
{
}

/// Frame `frame` is bit `frame % 64` of word `frame / 64`.
pub(super) proof fn lemma_frame_word(bitmap: FrameBitmap, frame: int)
    requires
        bitmap.wf(),
        0 <= frame < bitmap@.len(),
    ensures
        frame / 64 < bitmap.words@.len(),
        bitmap@[frame] == bit_set(bitmap.words@[frame / 64], (frame % 64) as u64),
{
}

/// A new bitmap satisfies the invariant and has every frame free.
pub(super) proof fn lemma_new(bitmap: FrameBitmap)
    requires
        bitmap.words@.len() == (bitmap.frames + 63) / 64,
        forall|w: int|
            0 <= w < bitmap.words@.len() ==> bitmap.words@[w] == if (w + 1) * 64 > bitmap.frames {
                u64::MAX << (bitmap.frames % 64) as u64
            } else {
                0
            },
    ensures
        bitmap.wf(),
        bitmap@ == Seq::new(bitmap.frames as nat, |_i: int| false),
{
    assert forall|w: int, bit: u64|
        0 <= w < bitmap.words@.len() && bit < 64 implies #[trigger] bit_set(bitmap.words@[w], bit)
        == (w * 64 + bit >= bitmap.frames) by {
        lemma_mask_bit((bitmap.frames % 64) as u64, bit);
        lemma_uniform_bit(bit);
    }
    assert(bitmap@ == Seq::new(bitmap.frames as nat, |_i: int| false));
}

} // verus!
