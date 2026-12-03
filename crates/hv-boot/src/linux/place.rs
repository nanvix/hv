// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A first-fit placer for the objects that hv puts in the root's RAM before it starts the root
//! kernel: the lowest aligned address in free memory where an object fits, within its bounds and
//! clear of memory that's already taken.

use vstd::prelude::*;

use crate::bump::Bump;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The physical addresses `start..end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: u64,
    pub end: u64,
}

/// Where an object of `size` bytes may go: at a multiple of `align`, inside `min..end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    pub size: u64,
    pub align: u64,
    pub min: u64,
    pub end: u64,
}

/// The lowest place for `req` in the first span of `free` that has one, clear of every span in
/// `taken`. With `free` sorted by address, that's the lowest place there is.
pub fn place(free: &[Span], taken: &[Span], req: Request) -> (r: Option<u64>)
    requires
        req.wf(),
    ensures
        r matches Some(start) ==> spec::fits(free@, taken@, req, start as int),
{
    let mut i = 0;
    while i < free.len()
        invariant
            req.wf(),
            i <= free@.len(),
        decreases free.len() - i,
    {
        let lo = if free[i].start > req.min {
            free[i].start
        } else {
            req.min
        };
        let hi = if free[i].end < req.end {
            free[i].end
        } else {
            req.end
        };
        let mut cursor = lo;
        while cursor <= hi
            invariant
                req.wf(),
                i < free@.len(),
                free@[i as int].start <= lo <= cursor,
                req.min <= lo,
                hi <= free@[i as int].end,
                hi <= req.end,
            decreases hi - cursor,
        {
            let mut bump = Bump::new(cursor, hi);
            let start = match bump.alloc(req.size, req.align) {
                Some(start) => start,
                None => break,
            };
            match overlap(taken, start, start + req.size) {
                None => {
                    proof {
                        assert(free@[i as int].covers(start as int, start + req.size));
                    }
                    return Some(start);
                },
                Some(span) => {
                    if span.end > hi {
                        break;
                    }
                    cursor = span.end;
                },
            }
        }
        i += 1;
    }
    None
}

/// The first span in `taken` that shares an address with `start..end`.
fn overlap(taken: &[Span], start: u64, end: u64) -> (r: Option<Span>)
    ensures
        match r {
            Some(span) => span.overlaps(start as int, end as int),
            None => forall|j: int|
                0 <= j < taken@.len() ==> !#[trigger] taken@[j].overlaps(start as int, end as int),
        },
{
    let mut j = 0;
    while j < taken.len()
        invariant
            forall|k: int| 0 <= k < j ==> !#[trigger] taken@[k].overlaps(start as int, end as int),
        decreases taken.len() - j,
    {
        let span = taken[j];
        if span.start < span.end && start < end && span.start < end && start < span.end {
            return Some(span);
        }
        j += 1;
    }
    None
}

} // verus!
