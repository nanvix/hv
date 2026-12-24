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
//!
//! Before each entry, the CPU checks that what it caches of the partition is current, and drops it
//! where it isn't. The check gives a token (`Refreshed`), which the entry uses up
//! (`Processor::enter`), so that no guest is entered twice on one check: hv-svm asks for one more
//! before each VMRUN that it makes again by itself. Until then, the check borrows the CPU's slot for
//! its checks (`CheckSlot`), so that the CPU can't check another partition in between.

use core::marker::PhantomData;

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

/// The slot of CPU `cpu` for its checks (`Refreshed`), of which each CPU has one (T4). While a CPU
/// checks and enters one partition, no unmap in another waits for it, so a check is only good until
/// the CPU makes its next one. A check borrows the slot, and its token keeps the borrow. So a CPU's
/// token is always of its latest check, and an older one doesn't compile, not even in hv's glue.
/// Only `check_slot` makes a slot, for that glue, once for each CPU. The slot isn't a `Tracked` value,
/// which plain Rust can make out of nothing (`Tracked::assume_new`): its field is private, so the
/// glue has no other way to make one.
pub struct CheckSlot {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    cpu: Ghost<nat>,
}

impl CheckSlot {
    /// The CPU whose checks take it.
    pub closed spec fn cpu(&self) -> nat {
        self.cpu@
    }
}

/// Makes the slot of CPU `cpu` for its checks. It can't tell whether the CPU has one already, so its
/// name is restricted (docs/TRUSTED.md, "Restricted names"): only hv's run loop calls it, once for
/// its own CPU, before the CPU's first check, and the smoke tests do, before that loop starts.
pub fn check_slot(cpu: Ghost<nat>) -> (slot: CheckSlot)
    ensures
        slot.cpu() == cpu@,
{
    CheckSlot { cpu }
}

/// The check of CPU `cpu`, right before it enters a guest once, that what it caches under nested
/// root `root` is current: nothing there is from before a flush that hv has waited for (hv's
/// shootdown protocol, hv-shootdown's `Dispatcher::refresh`), and the partition isn't closing. One
/// check buys one entry, and borrows the CPU's slot (`CheckSlot`) until then. Only hv's trusted glue
/// makes one, where the check passed, or where nothing can be out of date, as before the protocol
/// starts, and in the smoke tests, whose tables no CPU changes. Verified code can't make one, since
/// its fields are private.
pub tracked struct Refreshed<'a> {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost root: u64,
    #[allow(dead_code)]
    ghost cpu: nat,
    #[allow(dead_code)]
    ghost slot: PhantomData<&'a mut CheckSlot>,
}

impl<'a> Refreshed<'a> {
    /// The nested root whose translations the CPU checked.
    pub closed spec fn root(self) -> u64 {
        self.root
    }

    /// The CPU that checked them.
    pub closed spec fn cpu(self) -> nat {
        self.cpu
    }
}

} // verus!
