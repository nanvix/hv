// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The tables that hv uses at boot, which it finds through the firmware's RSDP: the MADT and the
//! FADT, which it needs, and the HPET, the DMAR, the IVRS, the MCFG, and the WSMT, where the
//! firmware lists them. hv reads one of each but the WSMT. A second FADT could name sleep registers
//! that hv doesn't police, and a second DMAR or IVRS IOMMUs that it doesn't drive, so hv refuses to
//! start where the firmware lists one (`root_view::single`). It also refuses a second MCFG beside
//! an IVRS, since it hides AMD's IOMMUs from the root in the ECAM ranges of the one that it reads.
//! Of the others, it takes the first (`root_view::find`): some machines' firmware lists two MADTs,
//! HPETs, or MCFGs. Some list two WSMTs, of which hv takes what both promise (`wsmt::promises`).
//! Every table that the root table lists must be valid, too, and hv refuses to start otherwise
//! (owner, 2026-12-02).
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use core::fmt;

use crate::Error;
use crate::dmar;
use crate::fadt::{self, Fadt};
use crate::hpet::{self, Hpet};
use crate::ivrs;
use crate::madt::{self, Madt};
use crate::mcfg;
use crate::root_view::{self, AcpiMemory};
use crate::rsdp::Rsdp;
#[cfg(verus_only)]
use crate::rsdp::spec::{spec_rsdp, valid_rsdp};
use crate::wsmt::{self, Wsmt};
use vstd::prelude::*;

verus! {

/// The tables that hv uses.
pub struct Tables<'a> {
    /// The processors and the interrupt controllers.
    pub madt: Madt<'a>,
    /// The fixed ACPI hardware, among it the PM timer and the sleep registers.
    pub fadt: Fadt,
    /// The HPET, if the firmware lists one.
    pub hpet: Option<Hpet>,
    /// The DMAR, which VT-d parses, if the firmware lists one.
    pub dmar: Option<&'a [u8]>,
    /// The IVRS, which AMD-Vi parses, if the firmware lists one.
    pub ivrs: Option<&'a [u8]>,
    /// The MCFG, which gives the PCI segments' ECAM ranges, if the firmware lists one.
    pub mcfg: Option<&'a [u8]>,
    /// The WSMT, the firmware's word on its SMI handlers, if it lists one: the flags that each one
    /// has, if it lists more.
    pub wsmt: Option<Wsmt>,
}

/// Finds the tables that hv uses through the RSDP at `rsdp` in `mem`, in this order: the MADT, the
/// FADT, the HPET, the DMAR, the IVRS, the MCFG, and the WSMT. It parses the first three and the
/// WSMT, and leaves the others to their users: the DMAR and the IVRS to the IOMMUs' drivers, and
/// the MCFG to AMD-Vi's bring-up and the hv-ctl device. It leaves one out only if the root table
/// lists none (`spec::all`). Fails if the RSDP, the root table, or a table that the root table
/// lists isn't valid, if a table that it parses doesn't parse, if the firmware lists no MADT or no
/// FADT, or if it lists a second FADT, DMAR, or IVRS, or a second MCFG beside an IVRS.
pub fn tables<M: AcpiMemory>(mem: &M, rsdp: u64) -> (r: Result<Tables<'_>, Error>)
    ensures
        r matches Ok(tables) ==> mem.spec_bytes_at(rsdp) matches Some(bytes) && valid_rsdp(bytes)
            && spec::all(mem, spec_rsdp(bytes), tables),
{
    let rsdp = match mem.bytes_at(rsdp) {
        Some(bytes) => Rsdp::parse(bytes)?,
        None => return Err(Error::Address),
    };
    let madt = match optional(root_view::find(mem, &rsdp, &madt::SIGNATURE))? {
        Some(t) => Madt::parse(t)?,
        None => return Err(Error::NoMadt),
    };
    let fadt = match optional(root_view::single(mem, &rsdp, &fadt::SIGNATURE, Error::SecondFadt))? {
        Some(t) => Fadt::parse(t)?,
        None => return Err(Error::NoFadt),
    };
    let hpet = match optional(root_view::find(mem, &rsdp, &hpet::SIGNATURE))? {
        Some(t) => Some(Hpet::parse(t)?),
        None => None,
    };
    let dmar = optional(root_view::single(mem, &rsdp, &dmar::SIGNATURE, Error::SecondDmar))?;
    let ivrs = optional(root_view::single(mem, &rsdp, &ivrs::SIGNATURE, Error::SecondIvrs))?;
    let mcfg = if ivrs.is_some() {
        root_view::single(mem, &rsdp, &mcfg::SIGNATURE, Error::SecondMcfg)
    } else {
        root_view::find(mem, &rsdp, &mcfg::SIGNATURE)
    };
    let mcfg = optional(mcfg)?;
    let wsmt = wsmt::promises(mem, &rsdp)?;
    Ok(Tables { madt, fadt, hpet, dmar, ivrs, mcfg, wsmt })
}

/// A table that the firmware may leave out: `None` if it does.
fn optional(table: Result<&[u8], Error>) -> (r: Result<Option<&[u8]>, Error>)
    ensures
        r == match table {
            Ok(t) => Ok(Some(t)),
            Err(Error::Missing) => Ok(None),
            Err(error) => Err(error),
        },
{
    match table {
        Ok(t) => Ok(Some(t)),
        Err(Error::Missing) => Ok(None),
        Err(error) => Err(error),
    }
}

/// Why hv can't use the firmware's ACPI tables, which stops it: it refuses to start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refusal(pub Error);

/// The line that hv logs, and that the bare-metal probe's predictions must match. Verus has no
/// model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "hv refuses to start: the firmware's ACPI tables: {:?}", self.0)
    }
}

} // verus!
