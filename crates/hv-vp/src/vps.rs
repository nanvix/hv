// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table's port to the children's VPs (hv-partition's `Vps`), over the directory
//! that DispatchVp reads without the table's lock (`directory`).
//!
//! The port keeps, under the table's lock, each partition slot's phase, TSC offset, and MSR
//! policy, which it also publishes in the directory for DispatchVp, and each VP's slot, frames,
//! and run page. A VP's record, in pool frames that CreateVp takes from its partition's deposits,
//! holds its control block, the registers that hv switches beside it, its XSAVE area, and its
//! CPUID table. The port owns a VP's record while the VP's partition is in setup, and while a call
//! holds the VP: FinalizePartition parks every record in its slot, where DispatchVp takes it.
//!
//! The VPs' view is the lock holder's (hv-partition's `ports::vps`): the port refreshes a VP's
//! registers and activity from its record when it holds the VP. The proofs (`spec`, `proofs`)
//! keep each VP's view the one that its record gives while the port owns the record
//! (`regs::spec::agrees`), each partition's metadata the frames of its VPs, and every record that
//! the port parks one that any of hv's CPUs may load.

use alloc::vec::Vec;
use vstd::prelude::*;

use hv_spec::prim::Frame;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;

#[cfg(verus_only)]
use crate::directory::MAX_VPS;
use crate::directory::slot::{Claim, ShutRecord, Slot};
use crate::directory::{self, Directory, Records};
use crate::record::Record;

pub mod blocks;
pub mod page;
pub mod policy;
pub mod regs;
#[cfg(verus_keep_ghost)]
mod spec;
pub mod translate;
pub mod xsave;

pub use blocks::Blocks;
use policy::Limits;
use translate::Paging;

verus! {

/// The pool frames of a VP's records: the record, its control block's region, its XSAVE area, and
/// its CPUID table.
pub const VP_FRAMES: u64 = 4;

/// A VP that exists: its slot in the directory, the pool frames of its records, by page number
/// (`VP_FRAMES`' order), its run page, the limits that its CPUID table sets, and the claim on its
/// record while the port owns it: in setup, and while the lock holder holds the VP. A VP that a
/// triple fault shut down parks shut, and its entry keeps the slot's token for the parked record
/// (`shut`), which the next hold redeems. Its view may be `stale` if a dispatch, not the port,
/// parked the record: the port hasn't seen the run that shut the VP down.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, makes entries")]
struct Entry<B: 'static, M: Records<Record<B>> + 'static> {
    slot: &'static Slot<Record<B>, M>,
    frames: [u64; 4],
    run_page: [u64; 2],
    limits: Limits,
    claim: Option<Claim<Record<B>, M>>,
    shut: bool,
    stale: bool,
    token: Tracked<Option<ShutRecord<Record<B>, M>>>,
}

/// The port.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, reads the fields")]
pub struct Children<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> {
    directory: &'static Directory<Record<B>, M>,
    /// Each partition slot's phase and TSC offset.
    phases: Vec<directory::Phase>,
    offsets: Vec<u64>,
    /// The VPs, by their slot's key.
    entries: Vec<Option<Entry<B, M>>>,
    /// Each partition slot's VP high-water mark: its VPs' indices are below it.
    tops: Vec<u32>,
    /// The partition high-water mark: only the partition slots below it have VPs. With `tops`, it
    /// keeps the scans of every VP to the slots that VPs may hold.
    ptop: usize,
    /// The VP that the lock holder holds, whose entry holds the claim on its record.
    held: Option<(u16, u32)>,
    /// The paging features of hv's CPUs, with which TranslateGva walks.
    paging: Paging,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    vps: Ghost<Map<nat, Map<nat, Vp>>>,
    /// Each partition's metadata: its VPs' pool frames, and the VP that each belongs to.
    #[allow(dead_code)]
    owners: Ghost<Map<nat, Map<Frame, nat>>>,
    #[allow(dead_code)]
    msrs: Ghost<Map<nat, Option<Set<nat>>>>,
}

} // verus!
