// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUs that hv started (docs/architecture/boot.md, "Starting hv's CPUs"). Every CPU that runs
//! a root vCPU must come online, or hv refuses to start: the root's MADT lists it, but it would
//! never run its vCPU, so the root's INIT and SIPI to it would start nothing. With SMT off, an SMT
//! sibling runs no root vCPU, and parks in hv whether it came online or not, so it may stay
//! offline; with SMT on, it runs one, so it may not. `offline_root` decides that, once the
//! bootstrap processor has started the APs.

use vstd::prelude::*;

#[cfg(test)]
mod tests;

verus! {

/// A listed CPU, as the bootstrap processor finds it once it has started the APs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Started {
    /// Whether it runs a root vCPU: it's the bootstrap processor, or the first thread of another
    /// core, or, with SMT on, any CPU.
    pub root: bool,
    /// Whether it came online.
    pub online: bool,
}

/// The index of the first CPU in `cpus`, by CPU index, that runs a root vCPU but didn't come
/// online, if any: hv refuses to start then. `None` exactly where every CPU that runs a root vCPU
/// came online.
pub fn offline_root(cpus: &[Started]) -> (r: Option<usize>)
    ensures
        r is None <==> forall|i: int|
            #![trigger cpus@[i]]
            0 <= i < cpus@.len() ==> (cpus@[i].root ==> cpus@[i].online),
        r matches Some(i) ==> i < cpus@.len() && cpus@[i as int].root && !cpus@[i as int].online,
{
    let mut i = 0;
    while i < cpus.len()
        invariant
            i <= cpus@.len(),
            forall|j: int| #![trigger cpus@[j]] 0 <= j < i ==> (cpus@[j].root ==> cpus@[j].online),
        decreases cpus@.len() - i,
    {
        if cpus[i].root && !cpus[i].online {
            return Some(i);
        }
        i += 1;
    }
    None
}

} // verus!
