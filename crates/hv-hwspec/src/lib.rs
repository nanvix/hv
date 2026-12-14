// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Trusted models of the x86-64 hardware that hv relies on.
//!
//! Every definition in the models specifies hardware behavior. The definitions are trusted, not
//! proven, so hv's proofs are only as good as their fidelity; each model is listed in
//! `docs/TRUSTED.md`. The `proofs` modules hold the lemmas, which are verified, and a few
//! definitions derived from the models to state them, such as the words that each walk reads. The
//! crate has no executable code. One module holds no model: `iommu` names, without bodies, the
//! hardware's steps that hv-partition's IOMMU port names, which hv-iommu's instances bind to the
//! `vtd`, `iotlb`, and `amdvi` models' relations.
//!
//! Section numbers refer to the Intel 64 and IA-32 Architectures Software Developer's Manual
//! (SDM), order number 325462-092US (June 2026), and to the Intel Virtualization Technology for
//! Directed I/O Architecture Specification (VT-d), revision 5.20 (April 2026). The `svm` models
//! cite AMD's manuals instead, the AMD64 Architecture Programmer's Manual (APM), with their volume
//! numbers, and `amdvi` cites the AMD I/O Virtualization Technology (IOMMU) Specification.

#![no_std]

pub mod addr;
pub mod amdvi;
pub mod apic;
pub mod bits;
pub mod cr;
pub mod ept;
pub mod fetch;
pub mod init;
pub mod insn;
pub mod iommu;
pub mod iotlb;
pub mod lapic;
pub mod linear;
pub mod memtype;
pub mod msr;
pub mod pae;
pub mod paging;
pub mod paging32;
pub mod pkeys;
pub mod regs;
pub mod svm;
pub mod table;
pub mod tlb;
pub mod vmx;
pub mod vtd;
