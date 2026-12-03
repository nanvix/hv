// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::*;
use hv_spec::state::Cpu;
use vstd::prelude::*;

use crate::ports::spec::invalidated;

verus! {

/// `cpus` once the invalidation in `pending`, if it's of a partition other than `p`, is done.
pub open spec fn others_flushed(cpus: Map<CpuId, Cpu>, pending: Option<(u16, u64)>, p: u16) -> Map<
    CpuId,
    Cpu,
> {
    match pending {
        Some((q, g)) => if q != p {
            invalidated(cpus, q as nat, g as nat)
        } else {
            cpus
        },
        None => cpus,
    }
}

} // verus!
