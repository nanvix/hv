// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a latch's senders and taker see: the latch's protocol instance, the latch that a taker
//! takes from, and the signals that it took.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use hv_virt::signal::ApSignal;

use super::{Latch, Taker};

verus! {

impl Latch {
    /// The `LatchProtocol` instance that the latch follows, which its receipts name.
    pub open(super) spec fn instance_id(self) -> InstanceId {
        self.instance@.id()
    }
}

impl<'a> Taker<'a> {
    /// The latch whose signals the taker takes.
    pub open(super) spec fn latch(self) -> Latch {
        *self.latch
    }

    /// Every signal that the taker took, in the order in which the latch got them.
    pub open(super) spec fn taken(self) -> Seq<ApSignal> {
        self.token@.value()
    }
}

} // verus!
