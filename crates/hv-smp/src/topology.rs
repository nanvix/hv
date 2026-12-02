// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which CPUs run root vCPUs while SMT is off, hv's default (docs/architecture/boot.md). A CPU's
//! x2APIC ID numbers its hardware thread within its core in its low bits, as many as CPUID leaf
//! 0x0B's SMT level gives, and its core in the bits above (SDM Vol. 3A §10.9). The bootstrap
//! processor runs a root vCPU, and so does the first thread of every other core. So each core runs
//! at most one root vCPU, and the other threads stay parked in hv.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Whether the CPU whose x2APIC ID is `id` runs a root vCPU, where the bootstrap processor's ID is
/// `bsp` and the low `thread_bits` bits of an ID number a core's threads. If it does, no other
/// thread of its core does.
pub fn runs_root(id: u32, bsp: u32, thread_bits: u32) -> (root: bool)
    requires
        thread_bits < 32,
    ensures
        root == spec::runs_root(id, bsp, thread_bits),
        root ==> forall|other: u32|
            #![trigger spec::runs_root(other, bsp, thread_bits)]
            spec::runs_root(other, bsp, thread_bits) && spec::core(other, thread_bits)
                == spec::core(id, thread_bits) ==> other == id,
{
    let core = id >> thread_bits;
    id == bsp || (core << thread_bits == id && core != bsp >> thread_bits)
}

} // verus!
