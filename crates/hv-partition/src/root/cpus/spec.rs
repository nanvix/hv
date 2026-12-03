// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::BROADCAST;

verus! {

/// Whether `ids`, the x2APIC IDs of the root vCPUs by CPU index (`None` for a CPU without one), is
/// a valid table: no two CPUs that have a root vCPU share its ID (CPUs without one may repeat
/// `None`), and no ID is `BROADCAST`.
pub open spec fn wf(ids: Seq<Option<u32>>) -> bool {
    wf_prefix(ids, ids.len() as int)
}

/// Whether the first `n` entries of `ids` pass `wf`'s checks: none of them is `BROADCAST`, and none
/// that has a root vCPU shares its ID with any other entry.
pub open spec fn wf_prefix(ids: Seq<Option<u32>>, n: int) -> bool {
    &&& forall|i: int| 0 <= i < n ==> ids[i] != Some(BROADCAST)
    &&& forall|i: int, j: int|
        0 <= i < n && 0 <= j < ids.len() && i != j && ids[i] is Some ==> ids[i] != ids[j]
}

} // verus!
