// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TLB invalidation (VMX: INVEPT and INVVPID; SVM: fresh ASIDs, and TLB_CONTROL): how hv makes a
//! CPU drop the translations that it caches, so that none is used after an unmap returns (T4,
//! docs/architecture/memory.md).
//!
//! CPUs cache a partition's translations under its tag, and a flush names the tag. hv tracks the
//! tags under which each CPU may cache translations: entering a guest adds the guest's tag, and a
//! flush removes the tags that it names (`spec::flushed`). hv-spec's view of the CPU holds only
//! translations of the partitions bound to those tags (`spec::covers`). hv binds tags to
//! partitions one to one and reuses a tag only once no CPU may cache under it (T4), so flushing a
//! partition's tag is hv-spec's flush of that partition (`proofs::lemma_flush_partition`).
//!
//! hv tracks the VP tags under which each CPU may cache guest-linear translations the same way
//! (`spec::linear_flushed`), so that hv-vp can show that a VP enters with its tag's translations
//! dropped where it must.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The translations that a flush drops on the CPU that executes it, before that CPU next enters
/// a guest. A CPU may drop others too, at any time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flush {
    /// Every translation of the partition with this tag (VMX: INVEPT single-context with its
    /// EPTP; SVM: fresh ASIDs for those that ran under its nested root).
    Partition(u64),
    /// The guest-linear translations of the VP with this tag (VMX: INVVPID single-context with
    /// its VPID; SVM: fresh ASIDs for those of its tag).
    Vp(u64),
    /// Every guest-physical and combined translation (VMX: INVEPT all-context; SVM: a flush of
    /// every ASID). Every guest runs with nested paging, under which a CPU caches no other kind
    /// for a guest (VMX: no linear mappings are created or used while EPT is in use), so this
    /// drops every translation of every guest, its VPs' guest-linear ones included.
    All,
}

} // verus!
