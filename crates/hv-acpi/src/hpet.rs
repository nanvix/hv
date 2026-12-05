// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The High Precision Event Timer table (IA-PC HPET Specification 1.0a §3.2.4).
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u16, read_u32};
use crate::gas::{GenericAddress, SYSTEM_MEMORY, read_gas};
use crate::sdt::{self, SdtHeader};
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"HPET";

pub const LEN: usize = 56;

/// An HPET block: where its registers are, and its capabilities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hpet {
    pub header: SdtHeader,
    /// `Event Timer Block ID`: the low 32 bits of the block's capabilities register.
    pub event_timer_block_id: u32,
    pub base_address: GenericAddress,
    pub hpet_number: u8,
    /// `Main Counter Minimum Clock_tick in Periodic Mode`.
    pub min_clock_tick: u16,
    /// `Page Protection and OEM Attribute`.
    pub page_protection: u8,
}

impl Hpet {
    pub fn parse(bytes: &[u8]) -> (r: Result<Hpet, Error>)
        ensures
            r is Ok <==> sdt::spec::has_table(bytes@, SIGNATURE@, LEN as int),
            r matches Ok(h) ==> sdt::spec::table_at(bytes@) matches Some(t) && h == spec::spec_hpet(
                t,
            ),
    {
        let t = sdt::validate(bytes, SIGNATURE, LEN)?;
        Ok(
            Hpet {
                header: sdt::header(t),
                event_timer_block_id: read_u32(t, 36),
                base_address: read_gas(t, 40),
                hpet_number: t[52],
                min_clock_tick: read_u16(t, 53),
                page_protection: t[55],
            },
        )
    }

    /// The address of the HPET's registers, if the table puts them in system memory at a nonzero
    /// address that's 64-bit aligned, as the 64-bit registers need (IA-PC HPET Specification 1.0a
    /// §2.3).
    pub fn registers(&self) -> (r: Option<u64>)
        ensures
            r is Some <==> {
                &&& self.base_address.space_id == SYSTEM_MEMORY
                &&& self.base_address.address != 0
                &&& self.base_address.address % 8 == 0
            },
            r matches Some(address) ==> address == self.base_address.address,
    {
        let base = self.base_address;
        if base.space_id == SYSTEM_MEMORY && base.address != 0 && base.address.is_multiple_of(8) {
            Some(base.address)
        } else {
            None
        }
    }
}

} // verus!
