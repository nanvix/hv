// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VM entry (SDM Vol. 3C Chapter 29): the checks that a VM entry performs on the VMCS, for the
//! VMCS configurations that hv uses.
//!
//! A VM entry that passes the checks enters the guest; one that fails either continues with the
//! next instruction or exits with a VM-entry failure (§29.8). `entry::vm_entry_checks_pass`
//! states the checks, so T8 can say that hv only enters guests whose VMCS passes them. The model
//! is sound in one direction: a VMCS that passes the modeled checks passes the hardware's.
//!
//! It covers VM entries from 64-bit mode, outside SMM and SEAM, with EPT enabled. VMCS settings
//! whose checks it doesn't transcribe, such as APIC virtualization or the VM-entry MSR-load
//! list, are outside it: `controls::controls_modeled` and `guest::guest_modeled` exclude them,
//! and hv keeps them off until they're modeled. Guest state that guest software can set, such
//! as CR3 or IA32_EFER, is checked as the hardware checks it, so that a VMCS saved by a VM exit
//! can pass.
//!
//! `exits` models which instructions cause VM exits in VMX non-root operation (Chapter 28), and
//! `exit_info` what a VM exit reports about its cause (§27.9, §30.2).

pub mod caps;
pub mod controls;
pub mod entry;
pub mod exit_info;
pub mod exits;
pub mod guest;
pub mod host;
