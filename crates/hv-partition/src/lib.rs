// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's partitions and their policies (docs/PLAN.md §5).
//!
//! The partition table (`partition`) holds the children that the root creates, and carries out
//! the partition and memory hypercalls on them. Each call refines its hv-spec transition: the
//! table, hv-mm's frame table, and the components behind the `ports` refine hv-spec's state, and
//! a call takes them from a state to the state after the call's transition. hv's dispatcher hands
//! the calls over through its interfaces (`dispatch`), which report each failure with its ABI
//! status.
//!
//! A child's memory (`guest`) is what hv-guest's page-table walker reads through the child's
//! address space, from host RAM: `TranslateGva` walks a VP's page tables in it.
//!
//! The root partition's policies (`root`) say what the root sees and what hv does when the root
//! touches a resource that hv owns. They're pure functions, independent of VMX and SVM, which
//! hv's exit handlers call.
//!
//! The hv-ctl device (`hvctl`) is the virtual PCI function through which hv interrupts the root:
//! its configuration space, its MSI-X table, and which messages hv sends, as a verified model of
//! the root's accesses.

#![no_std]

extern crate alloc;

// The specs and proofs use hv-hwspec, hv-paging, hv-shootdown, and hv-smp, and plain builds erase
// them.
use hv_hwspec as _;
use hv_paging as _;
use hv_shootdown as _;
use hv_smp as _;

pub mod dispatch;
// The host tests' doubles of the ports, which fuzz/ compiles too: they sit outside src/, and name
// this crate `hv_partition`, as fuzz/ does.
#[cfg(test)]
extern crate self as hv_partition;
#[cfg(test)]
#[path = "../doubles/mod.rs"]
pub mod doubles;
pub mod guest;
pub mod hvctl;
pub mod partition;
pub mod ports;
pub mod root;
