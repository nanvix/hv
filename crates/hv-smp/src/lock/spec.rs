// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a guard stands for: the lock it holds and the value it gives access to.

use vstd::prelude::*;

use super::{Guard, LockInvariant, TicketLock};

verus! {

impl<'a, T, I: LockInvariant<T>> Guard<'a, T, I> {
    /// The lock that the guard holds.
    pub open(super) spec fn lock(self) -> TicketLock<T, I> {
        *self.lock
    }

    /// The protected value.
    pub open(super) spec fn view(self) -> T {
        *self.perm@.value()
    }
}

} // verus!
