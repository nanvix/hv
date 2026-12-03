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

/// The thread bits that CPUID gives, if it gives them: leaf 0x0B exists by the maximum leaf
/// `max_leaf`, and the first level of leaf 0x0B's `eax`, `ebx`, and `ecx` is valid and the SMT
/// level.
pub open spec fn thread_bits_from_cpuid(max_leaf: u32, eax: u32, ebx: u32, ecx: u32) -> Option<
    u32,
> {
    if max_leaf >= 0xb && ebx & 0xffff != 0 && (ecx >> 8) & 0xff == 1 {
        Some(eax & 0x1f)
    } else {
        None
    }
}

/// Whether the CPUs whose x2APIC IDs are `a` and `b` may be threads of one core: their cores are
/// the same, or the topology is unknown.
pub open spec fn may_share_core(a: u32, b: u32, thread_bits: Option<u32>) -> bool {
    match thread_bits {
        Some(bits) => core(a, bits) == core(b, bits),
        None => true,
    }
}

/// Whether the CPU whose x2APIC ID is `id` runs a root vCPU, where the topology may be unknown:
/// then only the bootstrap processor does.
pub open spec fn runs_root_with(id: u32, bsp: u32, thread_bits: Option<u32>) -> bool {
    match thread_bits {
        Some(bits) => runs_root(id, bsp, bits),
        None => id == bsp,
    }
}

} // verus!
