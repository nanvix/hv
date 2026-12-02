// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The paging controls that translation depends on.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The controls of 4-level and 5-level paging (SDM Vol. 3A §5.1.3): CR4.LA57, IA32_EFER.NXE,
/// CR0.WP, CR4.SMEP, and CR4.SMAP, with the processor's MAXPHYADDR and support for 1-GByte pages.
/// The last four controls also determine access rights in 32-bit and PAE paging.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Controls {
    pub la57: bool,
    pub nxe: bool,
    pub wp: bool,
    pub smep: bool,
    pub smap: bool,
    pub maxphyaddr: u64,
    pub page_1g: bool,
}

} // verus!
