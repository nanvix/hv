// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What senders and servers see of a mailbox: requests, rounds, and the kinds they carry.

use vstd::prelude::*;

use super::{Mailbox, Request, Round, Service};

verus! {

impl<'a> Request<'a> {
    /// The mailbox that the request was posted to.
    pub open(super) spec fn mailbox(self) -> Mailbox {
        *self.mailbox
    }

    /// The request's kinds.
    pub open(super) spec fn kinds(self) -> u16 {
        self.token@.value().0
    }
}

impl<'a> Service<'a> {
    /// The mailbox that the service serves.
    pub open(super) spec fn mailbox(self) -> Mailbox {
        *self.mailbox
    }
}

impl<'a> Round<'a> {
    /// The mailbox that the round serves.
    pub open(super) spec fn mailbox(self) -> Mailbox {
        *self.mailbox
    }

    /// The kinds that the round took.
    pub open(super) spec fn kinds(self) -> u16 {
        self.tokens@.1.value()->0
    }
}

} // verus!
