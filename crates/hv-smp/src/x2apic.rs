// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The x2APIC's interrupt command register (ICR), which sends inter-processor interrupts (SDM
//! Vol. 3A §13.6.1, §13.12.9).
//!
//! In x2APIC mode the ICR is one 64-bit MSR, and writing it sends the IPI that the value
//! describes. This module composes the IPIs that hv sends (NMI kicks, and the INIT and start-up
//! IPIs that start APs), and decodes ICR values, as hv must for the root's ICR writes, which it
//! intercepts. hv itself accesses the MSRs.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use spec::{destination_of, mode_of, shorthand_of, vector_of};

use crate::startup::InitSent;

verus! {

/// IA32_APIC_BASE (SDM Vol. 3A §13.4.4).
pub const APIC_BASE_MSR: u32 = 0x1b;

/// IA32_APIC_BASE: the processor is the bootstrap processor.
pub const APIC_BASE_BSP: u64 = 1 << 8;

/// IA32_APIC_BASE: x2APIC mode, which also needs [`APIC_BASE_ENABLE`].
pub const APIC_BASE_EXTD: u64 = 1 << 10;

/// IA32_APIC_BASE: the local APIC is enabled.
pub const APIC_BASE_ENABLE: u64 = 1 << 11;

/// The x2APIC ID register's MSR.
pub const ID_MSR: u32 = 0x802;

/// The spurious-interrupt vector register's MSR.
pub const SVR_MSR: u32 = 0x80f;

/// The spurious-interrupt vector register's APIC software enable flag.
pub const SVR_ENABLE: u64 = 1 << 8;

/// The interrupt command register's MSR.
pub const ICR_MSR: u32 = 0x830;

/// The ICR's bits that x2APIC mode reserves: writing one raises #GP. Bit 12, the xAPIC's delivery
/// status, isn't among them: x2APIC mode ignores it on writes.
pub const ICR_RESERVED: u64 = 0xfff3_2000;

/// The destination that sends an IPI to every processor, in physical destination mode too.
pub const BROADCAST: u32 = 0xffff_ffff;

/// How an IPI is delivered: the ICR's bits 10:8.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeliveryMode {
    Fixed,
    LowestPriority,
    Smi,
    Nmi,
    Init,
    StartUp,
    Reserved,
}

/// Which processors an IPI goes to, besides its destination field: the ICR's bits 19:18.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shorthand {
    /// The processors that the destination field names.
    Destination,
    SelfOnly,
    All,
    AllButSelf,
}

/// The value of an x2APIC ICR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Icr(pub u64);

impl Icr {
    /// An NMI to the processor whose x2APIC ID is `destination`.
    pub fn nmi(destination: u32) -> (icr: Icr)
        requires
            destination != BROADCAST,
        ensures
            icr.is_physical(destination),
            mode_of(icr.0) == 4,
    {
        proof {
            proofs::lemma_nmi(destination as u64);
        }
        Icr((destination as u64) << 32 | 0x400)
    }

    /// An INIT IPI to every processor but the sender, asserted and edge-triggered, as the SDM has
    /// the bootstrap processor send it (Vol. 3A Table 11-1): level-triggered, it's invalid with this
    /// shorthand (Table 13-3).
    pub fn init_others() -> (icr: Icr)
        ensures
            icr.is_init_to_others(),
    {
        proof {
            proofs::lemma_init_others();
        }
        Icr(0xc_4500)
    }

    /// A start-up IPI to the processor whose x2APIC ID is `destination`: it starts executing in
    /// real mode at `page << 12`. It takes one only after an INIT, which hv `_sent`.
    pub fn startup(_sent: InitSent, destination: u32, page: u8) -> (icr: Icr)
        requires
            destination != BROADCAST,
        ensures
            icr.is_physical(destination),
            mode_of(icr.0) == 6,
            vector_of(icr.0) == page,
    {
        proof {
            proofs::lemma_startup(destination as u64, page as u64);
        }
        Icr((destination as u64) << 32 | 0x600 | page as u64)
    }

    /// A fixed, edge-triggered IPI with `vector` to the processor whose x2APIC ID is
    /// `destination`.
    pub fn fixed(destination: u32, vector: u8) -> (icr: Icr)
        requires
            destination != BROADCAST,
        ensures
            icr.is_physical(destination),
            mode_of(icr.0) == 0,
            vector_of(icr.0) == vector,
            icr.0 & 0x8000 == 0,
    {
        proof {
            proofs::lemma_fixed(destination as u64, vector as u64);
        }
        Icr((destination as u64) << 32 | vector as u64)
    }

    /// Whether the value sets no reserved bit.
    pub fn is_valid(self) -> (valid: bool)
        ensures
            valid == (self.0 & ICR_RESERVED == 0),
    {
        self.0 & ICR_RESERVED == 0
    }

    /// The vector.
    pub fn vector(self) -> (vector: u8)
        ensures
            vector == vector_of(self.0),
    {
        (self.0 & 0xff) as u8
    }

    /// The delivery mode.
    pub fn mode(self) -> (mode: DeliveryMode)
        ensures
            mode == spec::delivery_mode(mode_of(self.0)),
    {
        match (self.0 >> 8) & 7 {
            0 => DeliveryMode::Fixed,
            1 => DeliveryMode::LowestPriority,
            2 => DeliveryMode::Smi,
            4 => DeliveryMode::Nmi,
            5 => DeliveryMode::Init,
            6 => DeliveryMode::StartUp,
            _ => DeliveryMode::Reserved,
        }
    }

    /// Whether the destination field is a logical destination rather than an x2APIC ID.
    pub fn is_logical(self) -> (logical: bool)
        ensures
            logical == ((self.0 >> 11) & 1 == 1),
    {
        (self.0 >> 11) & 1 == 1
    }

    /// The destination shorthand.
    pub fn shorthand(self) -> (shorthand: Shorthand)
        ensures
            shorthand == spec::shorthand(shorthand_of(self.0)),
    {
        match (self.0 >> 18) & 3 {
            0 => Shorthand::Destination,
            1 => Shorthand::SelfOnly,
            2 => Shorthand::All,
            _ => Shorthand::AllButSelf,
        }
    }

    /// The destination field: an x2APIC ID, or a logical destination.
    pub fn destination(self) -> (destination: u32)
        ensures
            destination == destination_of(self.0),
    {
        (self.0 >> 32) as u32
    }
}

} // verus!
