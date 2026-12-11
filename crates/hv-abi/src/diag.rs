// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Diagnostics calls (class 5): read hv's log and its counters.
//!
//! hv's log is a stream of UTF-8 text, one line per record, of which hv keeps the latest bytes in
//! a ring. A position in the log counts the bytes that hv logged before it.

use super::hypercall::{CallCode, PAGE_SIZE};
use super::partition::PartitionId;
use super::vp::VpIndex;

impl CallCode {
    /// [`LogReadInput`]; the output holds a [`LogReadHeader`] and then the log bytes that it
    /// counts, up to the end of the log or of the page. They start at the position, or at the
    /// oldest byte that hv keeps if the ring has overwritten it, or at the end of the log if the
    /// position is past it. A reader passes each call's `next` to its next one.
    pub const LOG_READ: Self = Self(0x0501);
    /// [`StatsInput`]; the output holds the scope's counters: [`HvStats`], [`PartitionStats`],
    /// [`VpStats`], [`ExitStats`], or [`FrameStats`]. Fails with `INVALID_PARAMETER` (an unknown
    /// scope, or a nonzero partition or VP that the scope doesn't take), `INVALID_PARTITION_ID`
    /// (not a child), or `INVALID_VP_INDEX`.
    pub const STATS: Self = Self(0x0502);
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LogReadInput {
    /// Where to start; zero starts at the oldest byte that hv keeps. A call returns at most
    /// [`LOG_READ_MAX`] bytes, so a reader calls again from `next` until `length` is zero.
    pub position: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LogReadHeader {
    /// The position after the bytes returned. A read at or past the end of the log returns no
    /// bytes, and the end of the log here.
    pub next: u64,
    /// The bytes from the position on that the ring overwrote before the first byte returned:
    /// zero unless the position is older than every byte that hv keeps.
    pub lost: u64,
    /// The number of bytes returned, at most [`LOG_READ_MAX`].
    pub length: u32,
    /// Zero.
    pub reserved: u32,
}

/// The most log bytes that `LOG_READ` returns: they fill the output page after the header.
pub const LOG_READ_MAX: u32 = (PAGE_SIZE - size_of::<LogReadHeader>()) as u32;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatsInput {
    /// The child, for [`StatsScope::PARTITION`] and [`StatsScope::VP`]; zero for
    /// [`StatsScope::HV`], [`StatsScope::EXITS`], and [`StatsScope::FRAMES`].
    pub partition: PartitionId,
    /// The VP, for [`StatsScope::VP`]; zero for the others.
    pub vp: VpIndex,
    pub scope: StatsScope,
}

/// Whose counters `STATS` reads.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StatsScope(pub u32);

impl StatsScope {
    /// hv's: [`HvStats`].
    pub const HV: Self = Self(0);
    /// A child's: [`PartitionStats`].
    pub const PARTITION: Self = Self(1);
    /// A child's VP's: [`VpStats`].
    pub const VP: Self = Self(2);
    /// hv's VM exits by reason: [`ExitStats`].
    pub const EXITS: Self = Self(3);
    /// The census of the frames that hv's frame table covers: [`FrameStats`].
    pub const FRAMES: Self = Self(4);
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HvStats {
    /// The children.
    pub partitions: u64,
    /// The frames that the root has deposited and not withdrawn.
    pub pool_frames: u64,
    /// The pool frames that hold no metadata.
    pub pool_free: u64,
    /// The bytes that hv has logged: the position at the end of the log.
    pub log_bytes: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PartitionStats {
    /// The child's VPs.
    pub vps: u64,
    /// The guest pages that the child's memory maps.
    pub mapped_pages: u64,
    /// The pool frames that hold the child's metadata.
    pub pool_frames: u64,
    /// The `ASSERT_VIRTUAL_INTERRUPT` calls whose destination named no VP.
    pub empty_destinations: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VpStats {
    /// The `DISPATCH_VP` calls that entered the VP.
    pub dispatches: u64,
    /// The dispatches that ended with an exit for the VMM.
    pub vmm_exits: u64,
    /// The dispatches that ended with nothing for the VMM: at a physical interrupt, or at one of
    /// hv's bounds (`DispatchOutcome::INTERRUPTED`).
    pub interrupted: u64,
    /// The exits that hv handled itself, including any after which one of its bounds ended the
    /// dispatch.
    pub hv_exits: u64,
}

/// The VM exits that hv has taken since it started, by VMX basic exit reason: bits 15:0 of the
/// exit reason (SDM Vol. 3D, Appendix C), so a VM-entry failure counts under its own (33, 34, or
/// 41). Under SVM, hv counts each exit that its backend reports at the basic reason that VMX gives
/// the same kind of exit, and one of a kind that VMX has no reason for in `other`. hv adds up each
/// CPU's counts without stopping the CPUs, so while VPs run, the counts aren't a snapshot.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitStats {
    /// The counts of each basic exit reason below [`EXIT_REASONS`], at its index. hv counts no
    /// reason at or above it.
    pub reasons: [ExitCounts; EXIT_REASONS],
    /// The exits of a kind that VMX has no basic reason for, at index [`EXIT_OTHER`]: under SVM,
    /// the SVM instructions, RDPRU, and the exits that hv doesn't support. Under VMX, every exit
    /// has its basic reason, so this stays 0.
    pub other: ExitCounts,
}

impl Default for ExitStats {
    fn default() -> Self {
        Self {
            reasons: [ExitCounts::default(); EXIT_REASONS],
            other: ExitCounts::default(),
        }
    }
}

/// The VM exits of one basic exit reason.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExitCounts {
    /// From the root's VPs.
    pub root: u64,
    /// From the children's VPs.
    pub children: u64,
}

/// The basic exit reasons that [`ExitStats`] counts, from 0. A later hv may count more, in entries
/// after these.
pub const EXIT_REASONS: usize = 128;

/// The index of [`ExitStats`]' `other`, right after the basic exit reasons: its counts are at 16
/// times it in the `EXITS` scope's output.
pub const EXIT_OTHER: usize = EXIT_REASONS;

/// The frames that hv's frame table covers, by owner. Each frame is in exactly one class, so the
/// classes add up to `frames`. hv counts them under the table's lock, so they're one consistent
/// census.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FrameStats {
    /// The frames that the table covers: every frame below the platform's physical-address limit.
    pub frames: u64,
    /// hv's memory, and the MMIO that it keeps from the root.
    pub hv: u64,
    /// Root RAM that only the root maps.
    pub root: u64,
    /// Root RAM that a child also maps. It's zero once no child maps any frame, so a frame that a
    /// deleted child left mapped would show here.
    pub shared: u64,
    /// Deposited pool frames that hold no metadata.
    pub pool_free: u64,
    /// Deposited pool frames that hold metadata.
    pub pool_used: u64,
    /// Firmware memory and MMIO that the root may access, and the frames above the RAM that are
    /// MMIO or nothing at all.
    pub reserved: u64,
}

const _: () = {
    assert!(size_of::<LogReadInput>() == 8);
    assert!(size_of::<LogReadHeader>() == 24);
    assert!(LOG_READ_MAX == 4072);
    assert!(size_of::<StatsInput>() == 16);
    assert!(size_of::<StatsScope>() == 4);
    assert!(size_of::<HvStats>() == 32);
    assert!(size_of::<PartitionStats>() == 32);
    assert!(core::mem::offset_of!(PartitionStats, empty_destinations) == 24);
    assert!(size_of::<VpStats>() == 32);
    assert!(size_of::<ExitCounts>() == 16);
    assert!(size_of::<ExitStats>() == 2064);
    assert!(core::mem::offset_of!(ExitStats, other) == 16 * EXIT_OTHER);
    assert!(size_of::<FrameStats>() == 56);
};
