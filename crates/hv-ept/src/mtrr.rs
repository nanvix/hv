// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory types that the MTRRs give the host's frames, and the memory type of the root's
//! mapping of each frame: the host physical-type map (docs/PLAN.md §4.3).

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
