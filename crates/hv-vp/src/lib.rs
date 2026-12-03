// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's virtual processors (docs/PLAN.md §5): so far, the emulation of the root's x2APIC ICR
//! writes, which turns INIT and SIPI into hv-level signals for the root's vCPUs.

#![no_std]

// The specs and proofs use hv-hwspec, and plain builds erase them.
use hv_hwspec as _;

pub mod icr;
