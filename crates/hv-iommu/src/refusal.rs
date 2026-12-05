// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why hv refuses to start on the VT-d units (docs/architecture/boot.md, "VT-d first"), in the
//! words of hv's log, and the checks that hv makes before it brings them up (`boot::start`): the
//! units must reach the boot pool, where hv builds their queues and tables, and the processor must
//! have CLFLUSH, which flushes hv's writes to those tables from its caches. Tools that predict
//! hv's refusals off the machine run these checks on what they read of it, and print hv's lines.

use core::fmt;

use vstd::prelude::*;

use crate::boot::Error;

#[cfg(test)]
mod tests;

verus! {

/// CPUID.01H:EDX\[19\]: the processor has CLFLUSH.
pub const CPUID_CLFLUSH: u32 = 1 << 19;

/// The invalidation wait descriptor's type (VT-d §6.5.2.8).
pub const WAIT_DESCRIPTOR: u64 = 0x5;

/// Why hv refuses to start on the VT-d units. Each is one of docs/bare-metal.md's `vtd-*` checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The boot pool lies beyond the units' host address width (`vtd-pool-reach`).
    PoolBeyondReach,
    /// The processor has no CLFLUSH (`vtd-clflush`).
    NoClflush,
    /// `boot::start` failed (`vtd-units`, `vtd-domain-pool`, or `vtd-takeover`), other than on a
    /// queue that firmware left on.
    Start(Error),
    /// VT-d unit `index` keeps firmware's invalidation queue on (`vtd-takeover`), as `queue` says.
    FirmwareQueue { index: usize, queue: Queue },
}

/// What hv found of the invalidation queue that firmware left on in a unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Queue {
    /// The unit hasn't fetched the descriptors from IQH_REG `head` up to IQT_REG `tail`.
    Unfetched { head: u64, tail: u64 },
    /// The unit fetched every descriptor, but hv doesn't read the last one, at `at`, which isn't
    /// in RAM that the entry identity map reaches.
    Unread { at: u64 },
    /// The unit fetched every descriptor, and the last one, at `at`, has type `kind`.
    Last { at: u64, kind: u64 },
}

/// The frames below 2^HAW, for a DMAR that reports `haw_field`, HAW minus one, and at most the
/// frames below 2^52.
pub open spec fn reach(haw_field: u8) -> u64 {
    if haw_field >= 51 {
        1u64 << 40u64
    } else {
        1u64 << ((haw_field as u64 + 1 - 12) as u64)
    }
}

/// Checks that the units, on a platform whose DMAR reports `haw_field`, reach the boot pool, whose
/// frames end at frame `pool_end`: the host address width is at least 12 bits, and the pool lies
/// below 2^HAW.
pub fn check_pool_reach(haw_field: u8, pool_end: u64) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> haw_field >= 11 && pool_end <= reach(haw_field),
{
    if haw_field < 11 {
        return Err(Refusal::PoolBeyondReach);
    }
    let frames = if haw_field >= 51 {
        1u64 << 40u64
    } else {
        1u64 << (haw_field as u64 + 1 - 12)
    };
    if pool_end > frames {
        return Err(Refusal::PoolBeyondReach);
    }
    Ok(())
}

/// Checks that the processor whose CPUID.01H:EDX is `leaf1_edx` has CLFLUSH.
pub fn check_clflush(leaf1_edx: u32) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> leaf1_edx & CPUID_CLFLUSH != 0,
{
    if leaf1_edx & CPUID_CLFLUSH != 0 {
        Ok(())
    } else {
        Err(Refusal::NoClflush)
    }
}

/// Where the last descriptor that a unit fetched from its invalidation queue lies, from its
/// IQA_REG `iqa` and IQH_REG `head` (VT-d §11.4.9): IQA_REG's DW (bit 11) sets 256-bit
/// descriptors, and its QS (bits 2:0) a queue of 2^QS pages; IQH_REG holds the byte offset of the
/// next descriptor, so the last one comes before it, around the end of the queue.
pub fn last_descriptor(iqa: u64, head: u64) -> u64 {
    let width: u64 = if iqa & 0x800 != 0 {
        32
    } else {
        16
    };
    let pages = iqa & 7;
    proof {
        assert(iqa & 7 <= 7) by (bit_vector);
        assert(0x1000u64 << pages >= 0x1000) by (bit_vector)
            requires
                pages <= 7,
        ;
    }
    let size = 0x1000u64 << pages;
    let offset = head & (size - 1) & !(width - 1);
    let last = if offset >= width {
        offset - width
    } else {
        size - width
    };
    (iqa & !0xfffu64).wrapping_add(last)
}

/// A descriptor's type, from its low quadword `lo`: bits 3:0, then bits 11:9 (VT-d §6.5.2).
pub fn descriptor_kind(lo: u64) -> u64 {
    (lo & 0xf) | (((lo >> 9u64) & 7) << 4u64)
}

/// The line that hv logs when it refuses to start on the VT-d units, after `hv: error: `. Verus
/// has no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("hv refuses to start: ")?;
        match *self {
            Refusal::PoolBeyondReach => f.write_str("the boot pool lies beyond VT-d's reach"),
            Refusal::NoClflush => f.write_str("the processor has no CLFLUSH for VT-d's tables"),
            Refusal::Start(error) => write!(f, "VT-d: {error:?}"),
            Refusal::FirmwareQueue { index, queue } => {
                write!(f, "VT-d unit {index} keeps firmware's invalidation queue on")?;
                match queue {
                    Queue::Unfetched {
                        head,
                        tail,
                    } => write!(
                        f,
                        "; it hasn't fetched the descriptors from {head:#x} up to {tail:#x}"
                    ),
                    Queue::Unread {
                        at,
                    } => write!(
                        f,
                        "; its last descriptor, at {at:#x}, isn't in RAM that the entry \
                         identity map reaches"
                    ),
                    Queue::Last { at, kind } if kind
                        == WAIT_DESCRIPTOR => write!(
                        f,
                        ", although its last descriptor, at {at:#x}, is a wait \
                         ({WAIT_DESCRIPTOR:#x})"
                    ),
                    Queue::Last {
                        at,
                        kind,
                    } => write!(
                        f,
                        "; its last descriptor, at {at:#x}, has type {kind:#x}, not a wait \
                         ({WAIT_DESCRIPTOR:#x})"
                    ),
                }
            },
        }
    }
}

} // verus!
