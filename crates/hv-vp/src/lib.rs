// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's virtual processors (docs/PLAN.md §5): so far, the root's INIT and SIPI signals, the
//! emulation of its x2APIC ICR writes, which turns INIT and SIPI into those signals, the root's
//! exits that hv completes in place (`root`), the directory of the children's VPs, with their
//! run-owner protocol (`directory`), their records (`record`), their runs (`child`), the
//! decisions behind those of their exits that reach past their registers (`exits`),
//! DispatchVp's hold, run, and park of one (`dispatch`), with the register-page fields that its
//! VMM changed (`inputs`), the VP tags under which CPUs cache their translations (`tags`), the
//! state that hv switches between
//! partitions (`switch`), the speculation mitigations that it applies then (`mitigation`), the
//! partition table's EPT generations over hv-shootdown's protocol (`shootdown`), the partition
//! table's port to the children's VPs (`vps`), where hv's exit statistics count SVM's exits
//! (`stats`), a stage B VP's APIC side, which other CPUs reach under its slot's lock (`apic`), and
//! reference time's arithmetic, for the enlightenments' fast path 4 (`time`).

#![no_std]

extern crate alloc;

// The specs and proofs use hv-hwspec and hv-spec, and plain builds erase them.
use hv_hwspec as _;
use hv_spec as _;

pub mod apic;
pub mod child;
pub mod directory;
pub mod dispatch;
pub mod exits;
pub mod icr;
pub mod inputs;
pub mod mitigation;
pub mod record;
pub mod root;
pub mod shootdown;
pub mod signal;
pub mod stats;
pub mod switch;
pub mod tags;
pub mod time;
pub mod vps;
