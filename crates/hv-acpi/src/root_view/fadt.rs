// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The tables that the FADT points at: the DSDT, which holds the AML, and the FACS.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use super::{AcpiMemory, table};
use crate::Error;
use crate::bytes::{read_u32, starts_with};
use crate::fadt::Fadt;
use vstd::prelude::*;

verus! {

pub const DSDT_SIGNATURE: [u8; 4] = *b"DSDT";

pub const FACS_SIGNATURE: [u8; 4] = *b"FACS";

/// The smallest FACS (ACPI 6.5 §5.2.10).
pub const FACS_LEN: usize = 64;

/// Checks the tables that the FADT `t` points at: each nonzero DSDT address, 32-bit or 64-bit,
/// must hold a valid DSDT, and each nonzero FACS address a FACS. Fails if `t` isn't a valid FADT.
pub fn check<M: AcpiMemory>(mem: &M, t: &[u8]) -> (r: Result<(), Error>)
    ensures
        r is Ok <==> spec::targets(mem, t@),
{
    let f = Fadt::parse(t)?;
    dsdt(mem, f.dsdt as u64)?;
    dsdt(mem, f.x_dsdt.unwrap_or(0))?;
    facs(mem, f.firmware_ctrl as u64)?;
    facs(mem, f.x_firmware_ctrl.unwrap_or(0))
}

fn dsdt<M: AcpiMemory>(mem: &M, address: u64) -> (r: Result<(), Error>)
    ensures
        r is Ok <==> spec::dsdt_at(mem, address),
{
    if address == 0 {
        return Ok(());
    }
    let t = table(mem, address)?;
    if !starts_with(t, 0, &DSDT_SIGNATURE) {
        return Err(Error::Signature);
    }
    Ok(())
}

fn facs<M: AcpiMemory>(mem: &M, address: u64) -> (r: Result<(), Error>)
    ensures
        r is Ok <==> spec::facs_at(mem, address),
{
    if address == 0 {
        return Ok(());
    }
    let bytes = match mem.bytes_at(address) {
        Some(bytes) => bytes,
        None => return Err(Error::Address),
    };
    if bytes.len() < FACS_LEN {
        return Err(Error::Truncated);
    }
    if !starts_with(bytes, 0, &FACS_SIGNATURE) {
        return Err(Error::Signature);
    }
    let len = read_u32(bytes, 4) as usize;
    if len < FACS_LEN {
        return Err(Error::Length);
    }
    if len > bytes.len() {
        return Err(Error::Truncated);
    }
    Ok(())
}

} // verus!
