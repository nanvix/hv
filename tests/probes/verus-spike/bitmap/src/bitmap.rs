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
    free: usize,
}

impl FrameBitmap {
    /// Creates an allocator over `frames` frames, all of them free.
    pub fn new(frames: usize) -> (bitmap: Self)
        ensures
            bitmap.wf(),
            bitmap@ == Seq::new(frames as nat, |_i: int| false),
            spec::num_free(bitmap@) == frames,
    {
        let rem = frames % 64;
        let mut words = vec![0u64; frames / 64];
        if rem != 0 {
            words.push(u64::MAX << (rem as u64));
        }
        let bitmap = FrameBitmap { words, frames, free: frames };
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

    /// The number of free frames.
    pub fn free_count(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == spec::num_free(self@),
    {
        self.free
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

    /// Allocates a free frame, or returns `None` if every frame is allocated.
    pub fn alloc(&mut self) -> (frame: Option<usize>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            match frame {
                Some(f) => {
                    &&& f < old(self)@.len()
                    &&& !old(self)@[f as int]
                    &&& final(self)@ == old(self)@.update(f as int, true)
                    &&& spec::num_free(final(self)@) == spec::num_free(old(self)@) - 1
                },
                None => {
                    &&& forall|i: int| 0 <= i < old(self)@.len() ==> old(self)@[i]
                    &&& final(self)@ == old(self)@
                },
            },
    {
        let w = self.free_word()?;
        let word = self.words[w];
        let bit = word.trailing_ones() as u64;
        proof {
            proofs::lemma_lowest_free_bit(*self, w as int);
        }
        self.words[w] = word | (1u64 << bit);
        self.free -= 1;
        proof {
            proofs::lemma_alloc(*old(self), *self, w as int, bit);
        }
        Some(w * 64 + bit as usize)
    }

    /// Frees `frame`, which must be allocated.
    pub fn free(&mut self, frame: usize)
        requires
            old(self).wf(),
            frame < old(self)@.len(),
            old(self)@[frame as int],
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(frame as int, false),
            spec::num_free(final(self)@) == spec::num_free(old(self)@) + 1,
    {
        proof {
            proofs::lemma_frame_word(*self, frame as int);
            proofs::lemma_allocated_frame(*self, frame as int);
        }
        self.words[frame / 64] &= !(1u64 << (frame % 64) as u64);
        self.free += 1;
        proof {
            proofs::lemma_free(*old(self), *self, frame as int);
        }
    }

    /// The index of a word with a free frame, if any.
    fn free_word(&self) -> (w: Option<usize>)
        requires
            self.wf(),
        ensures
            match w {
                Some(w) => w < self.words@.len() && self.words@[w as int] != u64::MAX,
                None => forall|i: int| 0 <= i < self@.len() ==> self@[i],
            },
    {
        if self.free == 0 {
            proof {
                proofs::lemma_none_free(*self);
            }
            return None;
        }
        let mut w = 0;
        while w < self.words.len()
            invariant
                self.wf(),
                w <= self.words@.len(),
                forall|j: int| 0 <= j < w ==> self.words@[j] == u64::MAX,
            decreases self.words@.len() - w,
        {
            if self.words[w] != u64::MAX {
                return Some(w);
            }
            w += 1;
        }
        proof {
            proofs::lemma_full(*self);
        }
        None
    }
}

} // verus!
