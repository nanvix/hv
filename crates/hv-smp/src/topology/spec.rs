// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The role rule, on x2APIC IDs.

use vstd::prelude::*;

verus! {

/// The core of the CPU whose x2APIC ID is `id`: the bits above the `thread_bits` that number its
/// thread.
pub open spec fn core(id: u32, thread_bits: u32) -> u32 {
    id >> thread_bits
}

/// Whether the CPU whose x2APIC ID is `id` is its core's first thread: its thread bits are zero.
pub open spec fn first_thread(id: u32, thread_bits: u32) -> bool {
    core(id, thread_bits) << thread_bits == id
}

/// Whether the CPU whose x2APIC ID is `id` runs a root vCPU: it's the bootstrap processor, whose ID
/// is `bsp`, or the first thread of another core.
pub open spec fn runs_root(id: u32, bsp: u32, thread_bits: u32) -> bool {
    id == bsp || (first_thread(id, thread_bits) && core(id, thread_bits) != core(bsp, thread_bits))
}

} // verus!
