// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's partitions and their policies (docs/PLAN.md §5).
//!
//! The root partition's policies (`root`) say what the root sees and what hv does when the root
//! touches a resource that hv owns. They're pure functions, independent of VMX and SVM, which
//! hv's exit handlers call.
//!
//! The partition and memory hypercalls change what hv-mm's frame table records and what other
//! components own, through the `ports`: a child's address space (its EPT), and what the CPUs
//! cache of the address spaces. Each port's view is hv-spec's, so that the calls can refine
//! hv-spec's transitions.

#![no_std]

pub mod ports;
pub mod root;
