// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's virtual processors (docs/PLAN.md §5): so far, the root's INIT and SIPI signals, the
//! emulation of its x2APIC ICR writes, which turns INIT and SIPI into those signals, the root's
//! exits that hv completes in place (`root`), the directory of the children's VPs, with their
//! run-owner protocol (`directory`), their records (`record`), and their runs (`child`).

#![no_std]

extern crate alloc;

// The specs and proofs use hv-hwspec and hv-spec, and plain builds erase them.
use hv_hwspec as _;
use hv_spec as _;

pub mod child;
pub mod directory;
pub mod icr;
pub mod record;
pub mod root;
pub mod signal;
