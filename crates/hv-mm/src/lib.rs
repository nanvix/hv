// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frame ownership table and its pool allocator (docs/PLAN.md §4.5).
//!
//! The table records who owns each physical frame, and hv derives every EPT and IOMMU mapping
//! from it. hv builds it at boot from the [`region`]s that hv-boot reads from the firmware's
//! memory map.
#![no_std]

extern crate alloc;

// Only ghost code uses hv-spec, and plain builds erase it.
use hv_spec as _;

pub mod frames;
pub mod region;
pub mod table;

// The static assertion's expansion has braces that rustc flags as unnecessary.
#[allow(unused_braces)]
mod layout;
