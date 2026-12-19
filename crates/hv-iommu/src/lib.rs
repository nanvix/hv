// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's VT-d driver (docs/PLAN.md §4.2, §4.5): it finds the DMA-remapping hardware units,
//! takes them over from firmware, and confines the root's devices to the root's identity
//! domain, which leaves out hv's frames.
//!
//! The proofs refine the trusted VT-d models of hv-hwspec (`hv_hwspec::vtd`,
//! `hv_hwspec::iotlb`). Section numbers refer to the Intel Virtualization Technology for
//! Directed I/O Architecture Specification (VT-d), revision 5.20 (April 2026), except in
//! `amdvi`, the driver for AMD's IOMMU (M8), which cites AMD's specification.
#![cfg_attr(not(test), no_std)]

extern crate alloc;

// Only ghost code uses hv-hwspec, and plain builds erase it.
use hv_hwspec as _;

pub mod amdvi;
pub mod boot;
#[cfg(verus_keep_ghost)]
pub mod cache;
pub mod caps;
pub mod command;
pub mod context;
pub mod descriptor;
pub mod dma;
pub mod dmar;
pub mod domain;
pub mod drhd;
pub mod fault;
pub mod iommu;
pub mod mem;
pub mod qi;
pub mod refusal;
pub mod regs;
pub mod second_stage;
pub mod tables;
pub mod unit;
