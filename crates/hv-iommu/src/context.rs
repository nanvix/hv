// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Root and context entries (§9.1, §9.3). hv points every requester that a unit translates at one
//! context entry: the root's identity domain, with 4-level second-stage tables.

use crate::caps::AW_4_LEVEL;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The domain ID of the root's identity domain on every unit. Domain IDs are at least 4 bits
/// wide (CAP_REG.ND), so it fits every unit.
pub const ROOT_DID: u64 = 1;

/// A 128-bit root or context entry: its low and high 64 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry128 {
    pub lo: u64,
    pub hi: u64,
}

/// The root entry of a bus whose requesters use the context table at `ctp` (§9.1): present, with
/// the context-table pointer in bits 63:12.
pub fn root_entry(ctp: u64) -> (e: Entry128)
    requires
        ctp & 0xfff == 0,
    ensures
        e == spec::spec_root_entry(ctp),
{
    Entry128 { lo: ctp | 1, hi: 0 }
}

/// The context entry of requesters in domain `did` whose DMA goes through the 4-level
/// second-stage table at `slptp` (§9.3): present, with fault reporting on (FPD = 0) and
/// translation type 00b, which translates untranslated requests and blocks translated ones, so
/// devices can't bypass hv's tables through ATS.
pub fn context_entry(slptp: u64, did: u64) -> (e: Entry128)
    requires
        slptp & 0xfff == 0,
        did < 16,
    ensures
        e == spec::spec_context_entry(slptp, did),
{
    Entry128 { lo: slptp | 1, hi: (did << 8u64) | AW_4_LEVEL }
}

} // verus!
