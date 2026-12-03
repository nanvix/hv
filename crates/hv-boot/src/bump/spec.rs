// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bump allocator's state: its invariant, and the addresses that its contracts name.

use vstd::prelude::*;

use super::Bump;

verus! {

impl Bump {
    #[verifier::type_invariant]
    pub(super) open spec fn inv(self) -> bool {
        self.next <= self.end
    }

    /// The first address that isn't handed out yet.
    pub open(super) spec fn next(self) -> nat {
        self.next as nat
    }

    /// The end of the range.
    pub open(super) spec fn end(self) -> nat {
        self.end as nat
    }
}

} // verus!
