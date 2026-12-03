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
//! The root partition's policies (`root`) say what the root sees and what hv does when the root
//! touches a resource that hv owns. They're pure functions, independent of VMX and SVM, which
//! hv's exit handlers call.

#![no_std]

extern crate alloc;

// The specs and proofs use hv-hwspec, hv-paging, and hv-shootdown, and plain builds erase them.
use hv_hwspec as _;
use hv_paging as _;
use hv_shootdown as _;

pub mod dispatch;
<<<<<<< HEAD
||||||| merged common ancestors
>>>>>>>>> Temporary merge branch 2
=======
// The host tests' doubles of the ports, which fuzz/ compiles too: they sit outside src/, and name
// this crate `hv_partition`, as fuzz/ does.
#[cfg(test)]
extern crate self as hv_partition;
#[cfg(test)]
#[path = "../doubles/mod.rs"]
pub mod doubles;
>>>>>>> origin/main
pub mod partition;
pub mod ports;
pub mod root;
