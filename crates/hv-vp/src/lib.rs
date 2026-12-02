// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's virtual processors (docs/PLAN.md §5): so far, the root's INIT and SIPI signals and the
//! emulation of its x2APIC ICR writes, which turns INIT and SIPI into those signals.

#![no_std]

// The specs and proofs use hv-hwspec, and plain builds erase them.
use hv_hwspec as _;

pub mod icr;
pub mod signal;
