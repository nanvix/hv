// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The frame ownership table (§4.5): the owner of every physical frame below the platform's
//! physical-address limit.

use alloc::vec::Vec;
use vstd::prelude::*;

pub mod build;
pub mod dmar;
pub mod platform;
#[cfg(verus_keep_ghost)]
mod proofs;
pub mod scan;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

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
    /// hv's pool has no free frame for the metadata that a call needs, or no room for another
    /// deposit: hv-spec's `InsufficientMemory`.
    InsufficientMemory,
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

    /// The number of frames that have codes, frames `0..span()`: the first 4 GiB and the memory
    /// map's RAM and hv regions (`new`). Every frame from there to the limit is reserved.
    pub fn span(&self) -> (span: u64)
        ensures
            span == self.spec_span(),
    {
        self.codes.len() as u64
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

    /// Whether `frame` is in the table, with owner `owner`.
    pub fn has(&self, frame: u64, owner: Owner) -> (has: bool)
        requires
            self.wf(),
            owner.wf(),
        ensures
            has == (self@.contains_key(frame as nat) && self@[frame as nat] == owner@),
    {
        let code = encode(owner);
        proof {
            proofs::lemma_state_of_injective(code);
        }
        if frame < self.codes.len() as u64 {
            self.codes[frame as usize] == code
        } else {
            frame < self.limit && code == RESERVED
        }
    }

    /// Gives `frame` the owner `owner`: a change at run time among the root's, shared, and pool
    /// frames. hv's frames and reserved frames never change once hv has booted.
    pub(crate) fn set(&mut self, frame: u64, owner: Owner)
        requires
            old(self).wf(),
            old(self)@.contains_key(frame as nat),
            spec::dynamic(old(self)@[frame as nat]),
            owner.wf(),
            spec::dynamic(owner@),
        ensures
            final(self).wf(),
            final(self).spec_frames() == old(self).spec_frames(),
            final(self)@ == old(self)@.insert(frame as nat, owner@),
    {
        let ghost before = *self;
        let code = encode(owner);
        self.codes[frame as usize] = code;
        proof {
            proofs::lemma_set(before, *self, frame as int, code);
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

fn encode(owner: Owner) -> (code: u16)
    requires
        owner.wf(),
    ensures
        spec::valid_code(code),
        spec::state_of(code) == owner@,
{
    match owner {
        Owner::Reserved => RESERVED,
        Owner::Hv => HV,
        Owner::Root => ROOT,
        Owner::Pool { user: None } => FREE,
        Owner::Shared { child } => SHARED + child,
        Owner::Pool { user: Some(user) } => USED + user,
    }
}

} // verus!
