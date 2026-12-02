// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A bitmap frame allocator: bit `i % 64` of word `i / 64` is set iff frame `i` is allocated.

use alloc::vec;
use alloc::vec::Vec;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A frame allocator over frames `0..frames()`. The spare bits of the last word stay set, so they
/// are never handed out.
pub struct FrameBitmap {
    words: Vec<u64>,
    frames: usize,
}

impl FrameBitmap {
    /// Creates an allocator over `frames` frames, all of them free.
    pub fn new(frames: usize) -> (bitmap: Self)
        ensures
            bitmap.wf(),
            bitmap@ == Seq::new(frames as nat, |_i: int| false),
    {
        let rem = frames % 64;
        let mut words = vec![0u64; frames / 64];
        if rem != 0 {
            words.push(u64::MAX << (rem as u64));
        }
        let bitmap = FrameBitmap { words, frames };
        proof {
            proofs::lemma_new(bitmap);
        }
        bitmap
    }

    /// The number of frames.
    pub fn frames(&self) -> (n: usize)
        ensures
            n == self@.len(),
    {
        self.frames
    }

    /// Whether `frame` is allocated.
    pub fn is_allocated(&self, frame: usize) -> (allocated: bool)
        requires
            self.wf(),
            frame < self@.len(),
        ensures
            allocated == self@[frame as int],
    {
        proof {
            proofs::lemma_frame_word(*self, frame as int);
        }
        (self.words[frame / 64] >> (frame % 64) as u64) & 1 == 1
    }
}

} // verus!
