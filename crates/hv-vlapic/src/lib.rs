// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's virtual local APIC for children (docs/PLAN.md §4.6, stage B): a state machine per VP,
//! verified against hv-hwspec's local-APIC models, that hv drives from a child's APIC
//! accesses, its VMM's interrupts, IPIs within the partition, and timers. So far: sets of
//! interrupt vectors, the fixed interrupts' priorities, dispatch, and EOIs, the register
//! interface's decoding, register reads and writes, the IPI send path, and IA32_APIC_BASE with its
//! modes and INIT.

#![no_std]

// The specs and proofs use hv-hwspec, and plain builds erase them.
use hv_hwspec as _;

pub mod fixed;
pub mod ipi;
pub mod registers;
pub mod regs;
pub mod vectors;
pub mod vlapic;
