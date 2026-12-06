// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! AMD's Secure Virtual Machine (SVM) architecture (APM Vol. 2 Chapter 15), for hv's SVM backend.
//!
//! `caps` holds what CPUID and the processor's supported features say about SVM, which the other
//! models check against, `enable` what enabling SVM on a processor takes, `vmcb` the fields of the
//! VMCB that the models read and write, `event` the format of the events that VMRUN injects,
//! `delivery` how events reach a guest, `vmrun` the conditions under which VMRUN enters the guest,
//! `exit` what #VMEXIT reports of its cause, `intercepts` what the VMCB's intercepts catch, `regs`
//! which registers VMRUN, #VMEXIT, VMLOAD, and VMSAVE switch, `state` the values that they move,
//! `npt` nested paging's translation of guest-physical addresses, `guest_paging` a guest's own
//! paging under nested paging, `memtype` the memory types of guest accesses under nested paging,
//! `tlb` the translations that a processor caches under ASIDs and what TLB_CONTROL flushes, `cr`
//! which of a guest's CR0, CR4, and XCR0 writes fault and flush the TLB, `efer` which of a guest's
//! WRMSRs to EFER fault, what they leave there, and which changes oblige a flush, `ipi` what IPIs
//! do to a processor in host mode and in a guest, and `predict` which earlier branches may steer an
//! indirect branch's prediction under IBRS. The models describe a processor that hv runs
//! on in 64-bit mode at CPL 0, with guests that use neither SEV, SEV-ES, nor SEV-SNP, and without
//! relying on the optional features that hv's SVM backend does without: next-RIP saving, decode
//! assists, flush by ASID, and NMI virtualization, which QEMU's TCG lacks.
//!
//! `mtrr` gives AMD's override of the MTRRs' default type below TOP_MEM2.
//!
//! Section numbers in these modules refer to the AMD64 Architecture Programmer's Manual (APM):
//! Volume 2, System Programming, publication 24593, revision 3.46 (October 2026); Volume 3,
//! General-Purpose and System Instructions, publication 24594, revision 3.39 (October 2026); and
//! Volume 4, 128-Bit, 256-Bit, and 512-Bit Media Instructions, publication 26568, revision 3.27
//! (July 2026).

pub mod caps;
pub mod cr;
pub mod delivery;
pub mod efer;
pub mod enable;
pub mod event;
pub mod exit;
pub mod guest_paging;
pub mod intercepts;
pub mod ipi;
pub mod memtype;
pub mod mtrr;
pub mod npt;
pub mod predict;
pub mod regs;
pub mod state;
pub mod tlb;
pub mod vmcb;
pub mod vmrun;
