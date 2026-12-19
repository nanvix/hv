// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's message rule (docs/architecture/hv-ctl.md, "Delivery"): what hv sends for an MSI-X
//! entry's message when it sends the entry. hv accepts a message in the compatibility format, in
//! physical destination mode, with fixed or lowest-priority delivery, edge-triggered, and a vector
//! from 16 to 255, whose destination is a root vCPU's x2APIC ID. It sends it to that vCPU as a
//! fixed IPI with the vector, which the root could send through its own ICR, and it sends nothing
//! for any other message. So hv-ctl interrupts only the root's vCPUs (`proofs::lemma_confined`).

use vstd::prelude::*;

use crate::root::cpus::RootCpus;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use spec::*;

verus! {

/// Message Address's bits 31:20 in the compatibility format, whose high doubleword is 0.
pub const ADDRESS_BASE: u64 = 0xfee;

/// Message Address's Destination Mode (bit 2), which is logical if set.
pub const LOGICAL: u64 = 0x4;

/// Message Address's bits 11:4: the remappable format's flag (bit 4) and an extended destination
/// ID (bits 11:5), neither of which hv offers.
pub const EXTENDED: u64 = 0xff0;

/// Message Data's Trigger Mode (bit 15), which is level if set.
pub const LEVEL: u32 = 0x8000;

/// The lowest vector that a LAPIC accepts.
pub const MIN_VECTOR: u32 = 16;

/// A fixed IPI in physical destination mode, which hv sends for a message: the x2APIC ID of the
/// root vCPU that it reaches, and its vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ipi {
    pub destination: u32,
    pub vector: u8,
}

/// hv's delivery of the device's messages, which is trusted (hv-ctl.md, "Verified, trusted, and
/// T3"): it sends an IPI through the x2APIC ICR, as hv's kicks do, and counts a message that the
/// rule refuses in hv's stats.
pub trait Delivery {
    /// What hv delivered so far, in order: each IPI that it sent, or `None` for a message that it
    /// dropped.
    spec fn delivered(&self) -> Seq<Option<Ipi>>;

    /// Sends `ipi`, or counts a dropped message for `None`.
    fn deliver(&mut self, ipi: Option<Ipi>)
        ensures
            final(self).delivered() == old(self).delivered().push(ipi),
    ;
}

/// The IPI that hv sends for a message with address `address` and data `data`, given the root's
/// vCPUs, or `None` if the rule refuses the message (`spec::ipi_for`).
pub fn ipi(address: u64, data: u32, cpus: &RootCpus) -> (r: Option<Ipi>)
    ensures
        r == ipi_for(address, data, cpus@),
{
    let format = address >> 20 == ADDRESS_BASE && address & LOGICAL == 0 && address & EXTENDED == 0
        && (data >> 8) & 7 <= 1 && data & LEVEL == 0 && data & 0xff >= MIN_VECTOR;
    let destination = ((address >> 12) & 0xff) as u32;
    if format && has(cpus, destination) {
        Some(Ipi { destination, vector: (data & 0xff) as u8 })
    } else {
        None
    }
}

/// Whether a root vCPU has x2APIC ID `id`.
fn has(cpus: &RootCpus, id: u32) -> (r: bool)
    ensures
        r == root_id(cpus@, id),
{
    let ids = cpus.ids();
    let mut i = 0;
    while i < ids.len()
        invariant
            i <= ids.len(),
            ids@ == cpus@,
            forall|j: int| 0 <= j < i ==> ids@[j] != Some(id),
        decreases ids.len() - i,
    {
        if ids[i] == Some(id) {
            assert(ids@[i as int] == Some(id));
            return true;
        }
        i += 1;
    }
    false
}

} // verus!
