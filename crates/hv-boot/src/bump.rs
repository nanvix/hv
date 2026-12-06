// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A bump allocator: it hands out an address range's bytes in order, each block aligned as asked,
//! and never takes them back. hv's boot memory uses one over the pool that hvloader reserved.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A bump allocator over an address range.
pub struct Bump {
    next: u64,
    end: u64,
}

impl Bump {
    /// An allocator over the addresses `start..end`.
    pub const fn new(start: u64, end: u64) -> (bump: Self)
        requires
            start <= end,
        ensures
            bump.next() == start,
            bump.end() == end,
    {
        Self { next: start, end }
    }

    /// Hands out `size` bytes at a multiple of `align`, or returns `None`, changing nothing, if
    /// the rest of the range is too small. Each block starts at or after the end of the previous
    /// one, so blocks never overlap.
    pub fn alloc(&mut self, size: u64, align: u64) -> (start: Option<u64>)
        requires
            align > 0,
        ensures
            final(self).end() == old(self).end(),
            final(self).next() <= final(self).end(),
            match start {
                Some(start) => {
                    &&& old(self).next() <= start
                    &&& start as nat % align as nat == 0
                    &&& final(self).next() == start + size
                },
                None => final(self).next() == old(self).next(),
            },
    {
        self.alloc_below(size, align, u64::MAX)
    }

    /// Hands out `size` bytes at a multiple of `align` that end at or before the address `limit`,
    /// as [`Bump::alloc`] does, or returns `None`, changing nothing, if the rest of the range has
    /// no such block.
    pub fn alloc_below(&mut self, size: u64, align: u64, limit: u64) -> (start: Option<u64>)
        requires
            align > 0,
        ensures
            final(self).end() == old(self).end(),
            final(self).next() <= final(self).end(),
            match start {
                Some(start) => {
                    &&& old(self).next() <= start
                    &&& start as nat % align as nat == 0
                    &&& start + size <= limit
                    &&& final(self).next() == start + size
                },
                None => final(self).next() == old(self).next(),
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        let gap = match self.next % align {
            0 => 0,
            rem => align - rem,
        };
        if gap > self.end - self.next || size > self.end - self.next - gap {
            return None;
        }
        let start = self.next + gap;
        if size > limit || start > limit - size {
            return None;
        }
        proof {
            proofs::lemma_round_up(self.next as nat, align as nat);
        }
        self.next = start + size;
        Some(start)
    }

    /// The bytes that are left to hand out, before any alignment.
    pub fn left(&self) -> (left: u64)
        ensures
            left == self.end() - self.next(),
    {
        proof {
            use_type_invariant(self);
        }
        self.end - self.next
    }
}

} // verus!
