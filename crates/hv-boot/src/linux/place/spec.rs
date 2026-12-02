// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a place for an object is.

use vstd::prelude::*;

use super::{Request, Span};

verus! {

impl Span {
    /// The span holds all of `start..end`.
    pub open spec fn covers(self, start: int, end: int) -> bool {
        self.start <= start && end <= self.end
    }

    /// The span and `start..end` share an address: both are nonempty, and each starts before the
    /// other ends.
    pub open spec fn overlaps(self, start: int, end: int) -> bool {
        self.start < self.end && start < end && self.start < end && start < self.end
    }
}

impl Request {
    /// The object has bytes, and its alignment is nonzero.
    pub open spec fn wf(self) -> bool {
        self.size > 0 && self.align > 0
    }
}

/// `start` is a place for `req`: aligned, within its bounds, inside a span of `free`, and clear of
/// every span of `taken`.
pub open spec fn fits(free: Seq<Span>, taken: Seq<Span>, req: Request, start: int) -> bool {
    let end = start + req.size;
    &&& start % req.align as int == 0
    &&& req.min <= start && end <= req.end
    &&& exists|i: int| 0 <= i < free.len() && #[trigger] free[i].covers(start, end)
    &&& forall|j: int| 0 <= j < taken.len() ==> !#[trigger] taken[j].overlaps(start, end)
}

} // verus!
