// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's vCPUs and the CPUs they run on. Root vCPU i runs on CPU i for good, and a CPU
//! without a root vCPU, such as a parked SMT sibling, has none: the root's MADT hides it, and the
//! root's IPIs never reach it. hv builds the table from its CPU list at boot.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use spec::*;

verus! {

/// The x2APIC ID that addresses every processor rather than one (SDM Vol. 3A §13.12.9), which no
/// root vCPU has.
pub const BROADCAST: u32 = 0xffff_ffff;

/// The root's vCPUs by CPU index: the x2APIC ID of the root vCPU that runs on each CPU, or `None`
/// for a CPU without one. The IDs are distinct, and none is `BROADCAST`, which is never an x2APIC
/// ID.
pub struct RootCpus<'a> {
    ids: &'a [Option<u32>],
}

impl View for RootCpus<'_> {
    type V = Seq<Option<u32>>;

    closed spec fn view(&self) -> Seq<Option<u32>> {
        self.ids@
    }
}

impl<'a> RootCpus<'a> {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        wf(self.ids@)
    }

    /// The table `ids`, or `None` if two of its root vCPUs share an x2APIC ID or one has
    /// `BROADCAST`. Any number of CPUs may lack a root vCPU (`None`), and an empty table is valid.
    pub fn new(ids: &'a [Option<u32>]) -> (r: Option<Self>)
        ensures
            r is Some == wf(ids@),
            r matches Some(c) ==> c@ == ids@,
    {
        // Each entry is checked against every other one, which is quadratic: hv builds the table
        // once, at boot, from its CPU list of at most 64 CPUs, and has no allocator for a set of
        // the IDs seen so far.
        let mut i = 0;
        while i < ids.len()
            invariant
                i <= ids.len(),
                wf_prefix(ids@, i as int),
            decreases ids.len() - i,
        {
            if clashes(ids, i) {
                return None;
            }
            i += 1;
        }
        Some(RootCpus { ids })
    }

    /// The table, by CPU index.
    pub fn ids(&self) -> (r: &'a [Option<u32>])
        ensures
            r@ == self@,
            wf(r@),
    {
        proof {
            use_type_invariant(self);
        }
        self.ids
    }
}

/// Whether CPU `cpu` has a root vCPU whose x2APIC ID is `BROADCAST` or another CPU's root vCPU's.
fn clashes(ids: &[Option<u32>], cpu: usize) -> (r: bool)
    requires
        cpu < ids.len(),
    ensures
        !r == (ids@[cpu as int] != Some(BROADCAST) && forall|b: int|
            0 <= b < ids.len() && b != cpu as int && ids@[cpu as int] is Some ==> ids@[cpu as int]
                != ids@[b]),
{
    let id = match ids[cpu] {
        Some(id) => id,
        None => return false,
    };
    if id == BROADCAST {
        return true;
    }
    let mut j = 0;
    while j < ids.len()
        invariant
            cpu < ids.len(),
            j <= ids.len(),
            ids@[cpu as int] == Some(id),
            forall|b: int| 0 <= b < j && b != cpu as int ==> ids@[b] != Some(id),
        decreases ids.len() - j,
    {
        if j != cpu && ids[j] == Some(id) {
            return true;
        }
        j += 1;
    }
    false
}

} // verus!
