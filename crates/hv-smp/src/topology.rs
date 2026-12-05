// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which CPUs run root vCPUs while SMT is off, hv's default (docs/architecture/boot.md). A CPU's
//! x2APIC ID numbers its hardware thread within its core in its low bits, as many as CPUID leaf
//! 0x0B's SMT level gives, and its core in the bits above (SDM Vol. 3A §11.9). The bootstrap
//! processor runs a root vCPU, and so does the first thread of every other core. So each core runs
//! at most one root vCPU, and the other threads stay parked in hv.
//!
//! Where CPUID doesn't give the SMT level, which threads share a core is unknown, which isn't the
//! same as no SMT. Then only the bootstrap processor runs a root vCPU, and every other CPU stays
//! parked: the rule fails closed.

use core::fmt;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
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

/// The low x2APIC ID bits that number a core's threads, if CPUID gives them (SDM Vol. 2A, CPUID):
/// `max_leaf` is leaf 0's EAX, and `eax`, `ebx`, and `ecx` are leaf 0x0B's, for subleaf 0. Leaf
/// 0x0B must exist, and its first level must be valid (EBX[15:0] isn't 0) and the SMT level
/// (ECX[15:8] is 1); the bits are that level's shift, EAX[4:0]. Otherwise the topology is unknown,
/// and leaf 0x0B's registers don't count: above `max_leaf`, they hold another leaf's values.
pub fn thread_bits_from_cpuid(max_leaf: u32, eax: u32, ebx: u32, ecx: u32) -> (thread_bits: Option<
    u32,
>)
    ensures
        thread_bits == spec::thread_bits_from_cpuid(max_leaf, eax, ebx, ecx),
        thread_bits matches Some(bits) ==> bits < 32,
{
    if max_leaf >= 0xb && ebx & 0xffff != 0 && (ecx >> 8) & 0xff == 1 {
        proof {
            proofs::lemma_shift_field(eax);
        }
        Some(eax & 0x1f)
    } else {
        None
    }
}

/// Whether the CPU whose x2APIC ID is `id` runs a root vCPU, where the bootstrap processor's ID is
/// `bsp` and `thread_bits` are [`thread_bits_from_cpuid`]'s, if CPUID gives them: [`runs_root`]'s
/// rule, or, without them, only the bootstrap processor. Either way, no two CPUs that may be
/// threads of one core both run one.
pub fn runs_root_with(id: u32, bsp: u32, thread_bits: Option<u32>) -> (root: bool)
    requires
        thread_bits matches Some(bits) ==> bits < 32,
    ensures
        root == spec::runs_root_with(id, bsp, thread_bits),
        root ==> forall|other: u32|
            #![trigger spec::runs_root_with(other, bsp, thread_bits)]
            spec::runs_root_with(other, bsp, thread_bits) && spec::may_share_core(
                other,
                id,
                thread_bits,
            ) ==> other == id,
{
    match thread_bits {
        Some(bits) => runs_root(id, bsp, bits),
        None => id == bsp,
    }
}

/// CPUID doesn't give the SMT level, so only the bootstrap processor runs a root vCPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoSmtLevel;

/// The line that hv logs, which the bare-metal probe's predictions must match. Verus has no model
/// of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for NoSmtLevel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(
            "CPUID doesn't give the SMT level: only the bootstrap processor runs a root vCPU",
        )
    }
}

/// The MADT lists `more` processors past the `max` that hv runs on, and they stay off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct More {
    pub more: usize,
    pub max: usize,
}

/// The line that hv logs, which the bare-metal probe's predictions must match. Verus has no model
/// of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for More {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} more processors than the {} that hv runs on", self.more, self.max)
    }
}

} // verus!
