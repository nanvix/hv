// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The directory of the child partitions' VPs, which DispatchVp reads without the lock that the
//! partition calls hold (docs/architecture/partitions-and-world-switch.md, "VP run ownership").
//!
//! A VP's slot word holds the physical address of the VP's record, a frame from hv's pool, and the
//! VP's run-owner status:
//!
//! - `EMPTY`: there's no VP.
//! - `SETUP`: the VP's partition is in setup, and the partition calls own its record.
//! - `IDLE`: the VP is idle in a finalized partition, and the slot keeps its record.
//! - `HELD`: a partition call holds the record, or a dispatch does while it checks the VP.
//! - `RUNNING + c`: CPU `c` runs the VP.
//!
//! The run-owner protocol (`protocol`) gives a VP's record to one owner at a time, so a VP never
//! runs on two CPUs, nor while a call reads or writes its state. Only the owner changes the word
//! of an owned VP, and it parks the record before the VP is idle again: a parked record's control
//! block is clear (VMX: the CPU that ran the VP has VMCLEARed its VMCS), so any CPU may load it,
//! which is what lets a VP move between CPUs. A dispatch holds the VP while it checks it, and runs
//! it only if the checks pass, so a call never sees a VP running whose dispatch fails. A call that
//! finds the VP held waits for the dispatch's checks, which are bounded, and a dispatch that finds
//! it held waits for the call.

use vstd::prelude::*;

pub mod protocol;
pub mod slot;

verus! {

/// Where hv reaches VP records, and what an idle VP's record satisfies. The hv glue implements
/// it.
pub trait Records<R> {
    /// The address at which hv reaches the record in the frame at physical address `frame`.
    spec fn address(frame: nat) -> *mut R;

    /// `record` can be an idle VP's: any CPU may load its control block (VMX: its VMCS is clear).
    spec fn parked(record: R) -> bool;

    fn exec_address(frame: u64) -> (p: *mut R)
        ensures
            p == Self::address(frame as nat),
    ;
}

} // verus!
