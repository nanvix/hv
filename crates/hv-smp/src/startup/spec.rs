// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What it takes for every processor to run hv.

use vstd::prelude::*;

use super::Cpu;

verus! {

/// Whether one of `cpus` has x2APIC ID `id`.
pub open spec fn on_list(cpus: Seq<Cpu>, id: u32) -> bool {
    exists|i: int| 0 <= i < cpus.len() && (#[trigger] cpus[i]).id == id
}

/// Every one of `processors`, by x2APIC ID, is one of `cpus`, all of these are online, and no other
/// processor comes `later`.
pub open spec fn all_online(processors: Seq<u32>, later: bool, cpus: Seq<Cpu>) -> bool {
    &&& !later
    &&& forall|p: int| 0 <= p < processors.len() ==> on_list(cpus, #[trigger] processors[p])
    &&& forall|i: int| 0 <= i < cpus.len() ==> (#[trigger] cpus[i]).online
}

/// Every one of `processors` runs hv, no other one comes `later`, and no INIT takes one of `cpus`
/// out of hv.
pub open spec fn all_in_hv(processors: Seq<u32>, later: bool, cpus: Seq<Cpu>) -> bool {
    &&& all_online(processors, later, cpus)
    &&& forall|i: int| 0 <= i < cpus.len() ==> (#[trigger] cpus[i]).guarded
}

} // verus!
