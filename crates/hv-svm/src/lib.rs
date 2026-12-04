// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's SVM backend (docs/PLAN.md §9.4 `svm-backend`), AMD-V's analog of hv-vmx: it will offer
//! hv's arch-neutral interface (hv-virt) what the processor's SVM implementation supports, and
//! run hv-virt's control blocks with VMRUN. For now, it holds the VMCB's layout, the permission
//! maps, which intercept port I/O and MSR accesses, and each CPU's guest ASIDs.
//!
//! Section, table, and appendix numbers refer to the AMD64 Architecture Programmer's Manual,
//! Volume 2 (APM), as in hv-hwspec's SVM model (`hv_hwspec::svm`).

#![no_std]

pub mod asid;
pub mod filter;
pub mod vmcb;
