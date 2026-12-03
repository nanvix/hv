// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The invalidation queue's descriptors and waits.

use crate::descriptor::Descriptor;
use crate::descriptor::spec::{Desc, decode};
use crate::regs::SLOTS;
use crate::regs::spec::slot;
use vstd::prelude::*;

verus! {

/// Descriptor `d` invalidates the context-cache or the IOTLB.
pub open spec fn invalidation(d: Descriptor) -> bool {
    match decode(d) {
        Some(Desc::Context(_)) | Some(Desc::Iotlb(_, _)) => true,
        _ => false,
    }
}

/// Every wait in `submitted` that writes the status word at `addr` wrote data below `next`.
pub open spec fn fresh(submitted: Seq<Descriptor>, addr: u64, next: u32) -> bool {
    forall|k: int|
        #![trigger decode(submitted[k])]
        0 <= k < submitted.len() ==> match decode(submitted[k]) {
            Some(Desc::Wait { addr: a, data }) => a == addr ==> data < next,
            _ => true,
        }
}

/// The queue's frame, `frame`, holds the first `n` of `descs` in the slots from slot `start`.
pub open spec fn holds_from(frame: Seq<u64>, start: u64, descs: Seq<Descriptor>, n: int) -> bool {
    &&& frame.len() == 2 * SLOTS
    &&& forall|j: int|
        #![trigger descs[j]]
        0 <= j < n ==> slot(frame, ((start + j) % SLOTS as int) as u64) == descs[j]
}

} // verus!
