// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::prim::PartitionId;
use hv_spec::state::{Cpu, TlbEntry};

use super::*;

verus! {

impl Flush {
    /// The flush drops what a CPU caches under nested-table tag `tag`. hv-spec doesn't model
    /// guest-linear translations, which only change what a guest sees of its own memory
    /// (`drops_linear`).
    pub open spec fn drops(self, tag: u64) -> bool {
        match self {
            Flush::Partition(t) => t == tag,
            Flush::Vp(_) => false,
            Flush::All => true,
        }
    }

    /// The flush drops the guest-linear translations that a CPU caches under VP tag `tag` (VMX:
    /// the combined mappings under that VPID). A partition's flush may drop some too (VMX: INVEPT
    /// drops its EPTRTA's combined mappings under every VPID), but keeping their tags is a bound.
    pub open spec fn drops_linear(self, tag: u64) -> bool {
        match self {
            Flush::Partition(_) => false,
            Flush::Vp(t) => t == tag,
            Flush::All => true,
        }
    }
}

/// The tags under which a CPU may cache translations after flush `f`, if it could under `tags`
/// before.
pub open spec fn flushed(tags: Set<u64>, f: Flush) -> Set<u64> {
    tags.filter(|t: u64| !f.drops(t))
}

/// The VP tags under which a CPU may cache guest-linear translations after flush `f`, if it could
/// under `tags` before.
pub open spec fn linear_flushed(tags: Set<u64>, f: Flush) -> Set<u64> {
    tags.filter(|t: u64| !f.drops_linear(t))
}

/// hv-spec's view of a CPU, `cpu`, stays within the tags under which the CPU may cache
/// translations: each translation in its TLB belongs to a partition that `bind` binds one of
/// `tags` to.
pub open spec fn covers(cpu: Cpu, tags: Set<u64>, bind: Map<u64, PartitionId>) -> bool {
    forall|e: TlbEntry| #[trigger]
        cpu.tlb.contains(e) ==> exists|t: u64|
            #![trigger tags.contains(t)]
            tags.contains(t) && bind.contains_key(t) && bind[t] == e.partition
}

} // verus!
