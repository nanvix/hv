// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's partitions and their policies (docs/PLAN.md §5).
//!
//! The root partition's policies (`root`) say what the root sees and what hv does when the root
//! touches a resource that hv owns. They're pure functions, independent of VMX and SVM, which
//! hv's exit handlers call.

#![no_std]

// The specs and proofs use hv-hwspec, and plain builds erase them.
use hv_hwspec as _;

pub mod root;
