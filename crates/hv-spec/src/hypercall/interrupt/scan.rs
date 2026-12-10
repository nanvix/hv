// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The finalized 0303h call. Partition membership stays fixed, but each VP's APIC state is
//! observed under its own lock. A trace is a map of holds ordered by VP index, not a partition
//! state: other CPUs may act between any two holds.
use vstd::prelude::*;

use super::{InterruptKind, Vp};

pub mod proofs;
pub mod spec;

verus! {

pub struct Request {
    pub kind: InterruptKind,
    pub vector: nat,
    pub level: bool,
    pub logical: bool,
    pub dest: u64,
}

/// Both endpoints belong to the same hold, including for a read or a dropped receipt.
pub struct Hold {
    /// Position in this call's history, not a timestamp or a clock shared by the VP locks.
    pub at: nat,
    pub before: Vp,
    pub after: Vp,
}

} // verus!
