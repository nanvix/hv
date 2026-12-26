// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's driver for AMD's IOMMU, AMD-Vi (docs/architecture/boot.md, "AMD-Vi first"). It comes in
//! M8, beside the VT-d driver, and refines hv-hwspec's `amdvi` model.
//!
//! Sections and tables are those of AMD's I/O Virtualization Technology (IOMMU) Specification,
//! publication 48882, revision 3.11 (April 2026), whose license allows citing it but not copying
//! it.

#[cfg(verus_keep_ghost)]
pub mod cache;
pub mod command;
pub mod dte;
pub mod events;
pub mod identity;
pub mod io_table;
pub mod ivrs;
pub mod mmio;
pub mod pci;
pub mod platform;
pub mod port;
pub mod queue;
pub mod regs;
#[cfg(test)]
pub mod sim;
pub mod start;
pub mod sysmgt;
pub mod unit;
pub mod viommu;
