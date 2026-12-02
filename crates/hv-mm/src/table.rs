// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The frame ownership table (§4.5): the owner of every physical frame below the platform's
//! physical-address limit.

use alloc::vec::Vec;
use vstd::prelude::*;

pub mod build;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The partitions that the table can name: `0..PARTITIONS`, where 0 is the root.
pub const PARTITIONS: u16 = 0x4000;

/// Who owns a frame: hv-spec's `FrameState`, for partitions below [`PARTITIONS`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    /// hv's own memory, and the MMIO it keeps from the root.
    Hv,
    /// A frame the root deposited for hv metadata: free, or holding metadata of `user`.
    Pool { user: Option<u16> },
    /// The root's RAM.
    Root,
    /// Root RAM that is also mapped into child `child`.
    Shared { child: u16 },
    /// Firmware memory and MMIO that the root may access.
    Reserved,
}

/// Why the table refused an operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A frame is outside the table, or in a state that the operation doesn't accept.
    Invalid,
}

/// The owner of each frame below the limit. A frame below `codes.len()` has a 2-byte code; the
/// frames from there to the limit are MMIO or nothing at all, and `Reserved`.
pub struct FrameTable {
    codes: Vec<u16>,
    limit: u64,
}

// The codes: four fixed ones, then one per child for `Shared`, and one per partition for a pool
// frame in use.
const RESERVED: u16 = 0;

const HV: u16 = 1;

const ROOT: u16 = 2;

const FREE: u16 = 3;

const SHARED: u16 = 4;

const USED: u16 = SHARED + PARTITIONS;

impl FrameTable {
    /// The number of frames the table covers: frames `0..frames()`.
    pub fn frames(&self) -> (frames: u64)
        ensures
            frames == self.spec_frames(),
    {
        self.limit
    }

    /// The owner of `frame`.
    pub fn owner(&self, frame: u64) -> (owner: Owner)
        requires
            self.wf(),
            frame < self.spec_frames(),
        ensures
            owner.wf(),
            owner@ == self@[frame as nat],
    {
        if frame < self.codes.len() as u64 {
            decode(self.codes[frame as usize])
        } else {
            Owner::Reserved
        }
    }
}

fn decode(code: u16) -> (owner: Owner)
    requires
        spec::valid_code(code),
    ensures
        owner.wf(),
        owner@ == spec::state_of(code),
{
    match code {
        RESERVED => Owner::Reserved,
        HV => Owner::Hv,
        ROOT => Owner::Root,
        FREE => Owner::Pool { user: None },
        _ if code < USED => Owner::Shared { child: code - SHARED },
        _ => Owner::Pool { user: Some(code - USED) },
    }
}

} // verus!
