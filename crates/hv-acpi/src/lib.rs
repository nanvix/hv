// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Verified parsers for the ACPI tables that hv reads at boot.
//!
//! Every parser is a pure function over a byte slice that the caller maps from physical memory. Verus
//! proves that the parsers never read outside the slice and can't panic or overflow, and the `spec`
//! submodule of each table describes the table's layout (ACPI 6.5, the VT-d specification for the
//! DMAR, AMD's IOMMU specification for the IVRS, and Microsoft's for the WSMT): every parser
//! returns exactly the values that layout places in the bytes. Decoding isn't validation, though,
//! and each parser's documentation says what it checks: `SdtHeader::parse`, for one, decodes the
//! header of any slice that holds one, whatever its `Length` and checksum say.
#![cfg_attr(not(test), no_std)]

pub mod bytes;
pub mod dmar;
pub mod entries;
pub mod fadt;
pub mod gas;
pub mod hpet;
pub mod ivrs;
pub mod lookup;
pub mod madt;
pub mod mcfg;
pub mod records;
pub mod root_view;
pub mod rsdp;
pub mod rsdt;
pub mod sdt;
pub mod sleep;
pub mod srat;
#[cfg(test)]
mod testing;
mod write;
pub mod wsmt;
pub mod xsdt;

use vstd::prelude::*;

verus! {

/// Why a table or structure was rejected, or why hv couldn't build the root's copies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bytes end before the structure does.
    Truncated,
    /// The signature isn't the expected one.
    Signature,
    /// The length field is smaller than the structure's fixed part.
    Length,
    /// The bytes don't sum to zero.
    Checksum,
    /// An entry's length is out of range, or the entries don't exactly cover their part of the table.
    Entry,
    /// An address that a table holds lies outside the firmware's ACPI memory.
    Address,
    /// A table that hv looks for isn't listed.
    Missing,
    /// The firmware lists no MADT, which lists the processors.
    NoMadt,
    /// The firmware lists no FADT, which names the sleep registers that hv polices.
    NoFadt,
    /// The firmware lists a second FADT, whose sleep registers hv wouldn't police.
    SecondFadt,
    /// The firmware lists a second DMAR, whose IOMMUs hv wouldn't drive.
    SecondDmar,
    /// The firmware lists a second IVRS, whose IOMMUs hv wouldn't drive.
    SecondIvrs,
    /// The firmware lists a second MCFG beside an IVRS: hv wouldn't hide the IOMMUs, which are PCI
    /// functions on AMD's platforms, in its ECAM ranges.
    SecondMcfg,
    /// A memory range that a table reports isn't aligned to pages.
    Alignment,
    /// A memory range that a table reports runs into the address space's last page, or past it.
    Range,
    /// The memory for the root's copies is too small to hold them.
    Space,
    /// A root vCPU's x2APIC ID is one that device interrupts can't reach without interrupt
    /// remapping.
    ApicId,
}

} // verus!
