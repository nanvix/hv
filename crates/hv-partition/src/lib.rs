// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's partitions and their policies (docs/PLAN.md §5).
//!
//! The partition and memory hypercalls change what hv-mm's frame table records and what other
//! components own, through the `ports`: a child's address space (its EPT), and what the CPUs
//! cache of the address spaces. Each port's view is hv-spec's, so that the calls can refine
//! hv-spec's transitions.
#![no_std]

pub mod ports;
