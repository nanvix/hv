// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The finalized 0303h call. Partition membership stays fixed, but each VP's APIC state is
//! observed under its own lock. A trace is a map of holds ordered by VP index, not a partition
//! state: other CPUs may act between any two holds.
use vstd::prelude::*;

use super::Vp;
pub use crate::hypercall::InterruptRequest as Request;
use crate::prim::VpIndex;
use crate::state::State;

pub mod proofs;
pub mod reads;
pub mod spec;

verus! {

/// Both endpoints belong to the same hold, including for a read or a dropped receipt.
pub struct Hold {
    /// Position in this call's history, not a timestamp or a clock shared by the VP locks.
    pub at: nat,
    pub before: Vp,
    pub after: Vp,
}

/// The two system states on either side of one VP's hold, not the states of the whole call.
pub struct Visit {
    pub index: VpIndex,
    pub before: State,
    pub after: State,
}

} // verus!
