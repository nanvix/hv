// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the bitmap frame allocator.

use vstd::prelude::*;

use super::FrameBitmap;
use super::spec::{bit_set, free_indicator, num_free};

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

/// Setting bit `bit` of `word` sets that bit and keeps the others.
#[verifier::bit_vector]
proof fn lemma_set_bit(word: u64, bit: u64, other: u64)
    requires
        bit < 64,
        other < 64,
    ensures
        ((word | (1u64 << bit)) >> other) & 1 == 1 <==> other == bit || (word >> other) & 1 == 1,
{
}

/// Clearing bit `bit` of `word` clears that bit and keeps the others.
#[verifier::bit_vector]
proof fn lemma_clear_bit(word: u64, bit: u64, other: u64)
    requires
        bit < 64,
        other < 64,
    ensures
        ((word & !(1u64 << bit)) >> other) & 1 == 1 <==> other != bit && (word >> other) & 1 == 1,
{
}

/// Changing frame `i` to `allocated` updates the free count accordingly.
proof fn lemma_num_free_update(frames: Seq<bool>, i: int, allocated: bool)
    requires
        0 <= i < frames.len(),
    ensures
        num_free(frames.update(i, allocated)) + free_indicator(frames[i]) == num_free(frames)
            + free_indicator(allocated),
    decreases frames.len(),
{
    let updated = frames.update(i, allocated);
    if i == frames.len() - 1 {
        assert(updated.drop_last() == frames.drop_last());
    } else {
        assert(updated.drop_last() == frames.drop_last().update(i, allocated));
        lemma_num_free_update(frames.drop_last(), i, allocated);
    }
}

/// There are at most as many free frames as frames.
proof fn lemma_num_free_bounded(frames: Seq<bool>)
    ensures
        num_free(frames) <= frames.len(),
    decreases frames.len(),
{
    if frames.len() > 0 {
        lemma_num_free_bounded(frames.drop_last());
    }
}

/// If every frame is `allocated`, there are no free frames, or only free ones.
proof fn lemma_num_free_uniform(frames: Seq<bool>, allocated: bool)
    requires
        forall|i: int| 0 <= i < frames.len() ==> frames[i] == allocated,
    ensures
        num_free(frames) == frames.len() * free_indicator(allocated),
    decreases frames.len(),
{
    if frames.len() > 0 {
        lemma_num_free_uniform(frames.drop_last(), allocated);
    }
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
        bitmap.free == bitmap.frames,
        forall|w: int|
            0 <= w < bitmap.words@.len() ==> bitmap.words@[w] == if (w + 1) * 64 > bitmap.frames {
                u64::MAX << (bitmap.frames % 64) as u64
            } else {
                0
            },
    ensures
        bitmap.wf(),
        bitmap@ == Seq::new(bitmap.frames as nat, |_i: int| false),
        num_free(bitmap@) == bitmap.frames,
{
    assert forall|w: int, bit: u64|
        0 <= w < bitmap.words@.len() && bit < 64 implies #[trigger] bit_set(bitmap.words@[w], bit)
        == (w * 64 + bit >= bitmap.frames) by {
        lemma_mask_bit((bitmap.frames % 64) as u64, bit);
        lemma_uniform_bit(bit);
    }
    assert(bitmap@ == Seq::new(bitmap.frames as nat, |_i: int| false));
    lemma_num_free_uniform(bitmap@, false);
}

/// An allocated frame means that not every frame is free.
pub(super) proof fn lemma_allocated_frame(bitmap: FrameBitmap, frame: int)
    requires
        bitmap.wf(),
        0 <= frame < bitmap@.len(),
        bitmap@[frame],
    ensures
        bitmap.free < bitmap.frames,
{
    lemma_num_free_update(bitmap@, frame, false);
    lemma_num_free_bounded(bitmap@.update(frame, false));
}

/// Without free frames, every frame is allocated.
pub(super) proof fn lemma_none_free(bitmap: FrameBitmap)
    requires
        bitmap.wf(),
        bitmap.free == 0,
    ensures
        forall|i: int| 0 <= i < bitmap@.len() ==> bitmap@[i],
{
    assert forall|i: int| 0 <= i < bitmap@.len() implies bitmap@[i] by {
        lemma_num_free_update(bitmap@, i, true);
    }
}

/// The lowest clear bit of a word that isn't full is a free frame.
pub(super) proof fn lemma_lowest_free_bit(bitmap: FrameBitmap, w: int)
    requires
        bitmap.wf(),
        0 <= w < bitmap.words@.len(),
        bitmap.words@[w] != u64::MAX,
    ensures
        ({
            let bit = bitmap.words@[w].trailing_ones() as u64;
            &&& bit < 64
            &&& w * 64 + bit < bitmap.frames
            &&& !bitmap@[w * 64 + bit]
            &&& bitmap.free > 0
        }),
{
    let word = bitmap.words@[w];
    let bit = word.trailing_ones() as u64;
    vstd::std_specs::bits::axiom_u64_trailing_ones(word);
    assert(!bit_set(word, bit));
    lemma_num_free_update(bitmap@, w * 64 + bit, true);
}

/// Setting the bit of frame `w * 64 + bit` allocates exactly that frame.
pub(super) proof fn lemma_alloc(old: FrameBitmap, new: FrameBitmap, w: int, bit: u64)
    requires
        old.wf(),
        0 <= w < old.words@.len(),
        bit < 64,
        w * 64 + bit < old.frames,
        !old@[w * 64 + bit],
        new.words@ == old.words@.update(w, old.words@[w] | (1u64 << bit)),
        new.frames == old.frames,
        new.free == old.free - 1,
    ensures
        new.wf(),
        new@ == old@.update(w * 64 + bit, true),
{
    assert forall|v: int, other: u64|
        0 <= v < new.words@.len() && other < 64 implies #[trigger] bit_set(new.words@[v], other)
        == (bit_set(old.words@[v], other) || (v == w && other == bit)) by {
        lemma_set_bit(old.words@[v], bit, other);
    }
    assert(new@ == old@.update(w * 64 + bit, true));
    lemma_num_free_update(old@, w * 64 + bit, true);
}

/// Clearing the bit of frame `frame` frees exactly that frame.
pub(super) proof fn lemma_free(old: FrameBitmap, new: FrameBitmap, frame: int)
    requires
        old.wf(),
        0 <= frame < old.frames,
        old@[frame],
        new.words@ == old.words@.update(
            frame / 64,
            old.words@[frame / 64] & !(1u64 << (frame % 64) as u64),
        ),
        new.frames == old.frames,
        new.free == old.free + 1,
    ensures
        new.wf(),
        new@ == old@.update(frame, false),
{
    let (w, bit) = (frame / 64, (frame % 64) as u64);
    lemma_frame_word(old, frame);
    assert forall|v: int, other: u64|
        0 <= v < new.words@.len() && other < 64 implies #[trigger] bit_set(new.words@[v], other)
        == (bit_set(old.words@[v], other) && !(v == w && other == bit)) by {
        lemma_clear_bit(old.words@[v], bit, other);
    }
    assert(new@ == old@.update(frame, false));
    lemma_num_free_update(old@, frame, false);
}

/// Every frame of a bitmap whose words are all full is allocated.
pub(super) proof fn lemma_full(bitmap: FrameBitmap)
    requires
        bitmap.wf(),
        forall|w: int| 0 <= w < bitmap.words@.len() ==> bitmap.words@[w] == u64::MAX,
    ensures
        forall|i: int| 0 <= i < bitmap@.len() ==> bitmap@[i],
{
    assert forall|i: int| 0 <= i < bitmap@.len() implies bitmap@[i] by {
        lemma_frame_word(bitmap, i);
        lemma_uniform_bit((i % 64) as u64);
    }
}

} // verus!
