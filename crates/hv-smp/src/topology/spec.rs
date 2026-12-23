// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The role rule, on x2APIC IDs, and the list of the CPUs that hv runs on.

use vstd::prelude::*;

use super::{Leaves, Level, UnknownTopology};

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

/// The thread bits that a topology leaf's first level, `l`, gives: its shift, where it's the SMT
/// level and counts at least one thread in a core, and no more than the bits number.
pub open spec fn level_bits(l: Level) -> Option<u32> {
    let (bits, threads) = (l.eax & 0x1f, l.ebx & 0xffff);
    if (l.ecx >> 8) & 0xff == 1 && threads != 0 && threads <= 1u32 << bits {
        Some(bits)
    } else {
        None
    }
}

/// Whether a topology leaf whose first level is `l` leaves the thread bits at `bits`: the leaf is
/// empty, with neither a count nor a level type, or gives the same.
pub open spec fn agrees(l: Level, bits: u32) -> bool {
    (l.ebx & 0xffff == 0 && (l.ecx >> 8) & 0xff == 0) || level_bits(l) == Some(bits)
}

/// The thread bits that CPUID's topology leaves give, if leaf 0x0B exists and gives them, and leaves
/// 0x1F and 0x8000_0026, where they exist, agree.
pub open spec fn thread_bits_from_cpuid(c: Leaves) -> Option<u32> {
    match level_bits(c.leaf_0b) {
        Some(bits) => if c.max_basic >= 0xb && (c.max_basic >= 0x1f ==> agrees(c.leaf_1f, bits))
            && (c.max_extended >= 0x8000_0026 ==> agrees(c.leaf_8000_0026, bits)) {
            Some(bits)
        } else {
            None
        },
        None => None,
    }
}

/// Whether a topology leaf's first level, `l`, is the SMT level and counts at least one thread in a
/// core, whether its shift numbers them or not.
pub open spec fn is_smt(l: Level) -> bool {
    (l.ecx >> 8) & 0xff == 1 && l.ebx & 0xffff != 0
}

/// Why CPUID's topology leaves give no thread bits, where they give none: no leaf that exists gives
/// the SMT level, or one does, and CPUID contradicts itself on it.
pub open spec fn unknown_topology(c: Leaves) -> UnknownTopology {
    if (c.max_basic >= 0xb && is_smt(c.leaf_0b)) || (c.max_basic >= 0x1f && is_smt(c.leaf_1f)) || (
    c.max_extended >= 0x8000_0026 && is_smt(c.leaf_8000_0026)) {
        UnknownTopology::Contradiction
    } else {
        UnknownTopology::NoSmtLevel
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

/// Whether the CPU whose x2APIC ID is `id` runs a root vCPU, where SMT may be on (`smt`), which
/// takes an explicit opt-in: with SMT off, one thread per core does (`runs_root_with`), and with
/// SMT on, every CPU does, whatever the topology.
pub open spec fn runs_root_smt(id: u32, bsp: u32, thread_bits: Option<u32>, smt: bool) -> bool {
    smt || runs_root_with(id, bsp, thread_bits)
}

/// The x2APIC ID that CPUID gives: leaf 0x0B's `edx` where the leaf exists by the maximum leaf
/// `max_leaf` and its first level is valid (its `ebx`), else leaf 1's initial APIC ID.
pub open spec fn apic_id_from_cpuid(max_leaf: u32, ebx: u32, edx: u32, leaf_1_ebx: u32) -> u32 {
    if max_leaf >= 0xb && ebx & 0xffff != 0 {
        edx
    } else {
        leaf_1_ebx >> 24
    }
}

/// The CPUs that hv runs on, by x2APIC ID, and how many more processors there were, after a pass
/// over `processors` from `state` for the CPUs whose role (`runs_root_with`) is `root`, with room
/// for `cap` CPUs. Each ID that the pass reaches joins the list once while the list has room; once
/// it's full, each that the list doesn't hold counts once, at its first place in `processors`.
pub open spec fn pass(
    processors: Seq<u32>,
    root: bool,
    bsp: u32,
    thread_bits: Option<u32>,
    cap: nat,
    state: (Seq<u32>, nat),
) -> (Seq<u32>, nat)
    decreases processors.len(),
{
    if processors.len() == 0 {
        state
    } else {
        let (list, more) = pass(processors.drop_last(), root, bsp, thread_bits, cap, state);
        let id = processors.last();
        if runs_root_with(id, bsp, thread_bits) != root || list.contains(id) {
            (list, more)
        } else if list.len() < cap {
            (list.push(id), more)
        } else if processors.drop_last().contains(id) {
            (list, more)
        } else {
            (list, more + 1)
        }
    }
}

/// The CPUs that hv runs on, with room for `cap`, by x2APIC ID, and how many more processors there
/// were: the bootstrap processor, `bsp`, then those of `processors` that run root vCPUs, then the
/// others.
pub open spec fn listing(processors: Seq<u32>, bsp: u32, thread_bits: Option<u32>, cap: nat) -> (
    Seq<u32>,
    nat,
) {
    let roots = pass(processors, true, bsp, thread_bits, cap, (seq![bsp], 0));
    pass(processors, false, bsp, thread_bits, cap, roots)
}

/// What a list of the CPUs that hv runs on, by x2APIC ID, as `listing` gives it, is: the bootstrap
/// processor, `bsp`, first, each ID once, and those that run root vCPUs before the others.
pub open spec fn listed(ids: Seq<u32>, bsp: u32, thread_bits: Option<u32>) -> bool {
    &&& ids.len() >= 1
    &&& ids[0] == bsp
    &&& ids.no_duplicates()
    &&& forall|i: int, j: int|
        #![trigger ids[i], ids[j]]
        0 <= i < j < ids.len() && runs_root_with(ids[j], bsp, thread_bits) ==> runs_root_with(
            ids[i],
            bsp,
            thread_bits,
        )
}

} // verus!
