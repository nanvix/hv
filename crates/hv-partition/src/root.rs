// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root partition's policies (docs/architecture/root-partition.md).

pub mod cpuid;
pub mod cpus;
pub mod cr;
pub mod exits;
pub mod io;
pub mod msr;
pub mod mtrr;
#[cfg(verus_keep_ghost)]
pub mod proofs;
