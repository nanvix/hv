// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

/// Whether `ids`, the x2APIC IDs of the root vCPUs by CPU index (`None` for a CPU without one), is
/// a valid table: the IDs are distinct, and none is FFFF_FFFFH.
pub open spec fn wf(ids: Seq<Option<u32>>) -> bool {
    &&& forall|i: int| 0 <= i < ids.len() ==> ids[i] != Some(0xffff_ffffu32)
    &&& forall|i: int, j: int|
        0 <= i < ids.len() && 0 <= j < ids.len() && i != j && ids[i] is Some ==> ids[i] != ids[j]
}

} // verus!
