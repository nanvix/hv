// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's SVM backend (docs/PLAN.md §9.4 `svm-backend`), AMD-V's analog of hv-vmx: it will offer
//! hv's arch-neutral interface (hv-virt) what the processor's SVM implementation supports, and
//! run hv-virt's control blocks with VMRUN. For now, it discovers the processor's capabilities and
//! enables SVM on it, keeps the mitigations around the processor's guest runs, and holds what it
//! offers hv-virt, the VMCB's layout, how the VMCB encodes hv-virt's view of a block, the control
//! block's registers and its entry checks, its intercept vectors, the intercept filters, whose
//! permission maps decide which port I/O and which MSR accesses exit, each CPU's guest ASIDs, the
//! fetch and the decoder of the instructions whose intercepts it completes, the single step with
//! which the run path finds the NMI window, the run path itself, and the processor's operations
//! on control blocks.
//!
//! Section, table, and appendix numbers refer to the AMD64 Architecture Programmer's Manual,
//! Volume 2 (APM), as in hv-hwspec's SVM model (`hv_hwspec::svm`).

#![no_std]

// The proofs use hv-paging, and plain builds erase them.
use hv_paging as _;

pub mod asid;
mod bits;
pub mod block;
pub mod caps;
pub mod checks;
pub mod cpu;
pub mod decode;
pub mod exits;
pub mod fetch;
pub mod filter;
#[cfg(test)]
mod fixtures;
pub mod intercepts;
pub mod offer;
pub mod processor;
pub mod step;
pub mod view;
pub mod vmcb;
