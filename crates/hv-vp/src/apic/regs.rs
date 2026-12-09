// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers that a stage B VP's APIC side holds, as the VP register calls read them
//! (docs/abi.md, "Stage B"): IA32_APIC_BASE and `InitialApicId`, which hv-spec's VP stores, and
//! CR8, IA32_TSC_DEADLINE, and the internal activity state, which hv-spec's `abi::apic::derived`
//! derives (`proofs::lemma_read`). The internal activity state is the side's activity, the one that
//! hv's halt decision reads and writes (`halt`), so a stage B VP's activity has one home.
//! GetVpRegisters reads all five in one hold, its one linearization point.

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use hv_abi_verus::register::register_name as name;

use super::history::LocalHistory;
#[cfg(verus_only)]
use super::view_of;
use super::{Activity, Local, LocalCell, LocalPred};

#[cfg(verus_keep_ghost)]
use spec::{held, read as read_value};

verus! {

/// Whether register `n` is one that a stage B VP's APIC side holds (`spec::held`).
pub fn holds(n: u32) -> (r: bool)
    ensures
        r == held(n as nat),
{
    n == name::APIC_BASE.0 || n == name::INITIAL_APIC_ID.0 || n == name::TSC_DEADLINE.0 || n
        == name::CR8.0 || n == name::INTERNAL_ACTIVITY_STATE.0
}

/// The registers that a stage B VP's APIC side holds, as GetVpRegisters reads them
/// (`Local::values`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Values {
    pub apic_base: u64,
    pub initial_apic_id: u64,
    pub tsc_deadline: u64,
    pub cr8: u64,
    pub activity: u64,
}

impl Values {
    /// Register `n`, one that the APIC side holds.
    pub fn get(&self, n: u32) -> (r: u64)
        requires
            held(n as nat),
        ensures
            r as int == self.value(n as nat),
    {
        if n == name::APIC_BASE.0 {
            self.apic_base
        } else if n == name::INITIAL_APIC_ID.0 {
            self.initial_apic_id
        } else if n == name::TSC_DEADLINE.0 {
            self.tsc_deadline
        } else if n == name::CR8.0 {
            self.cr8
        } else {
            self.activity
        }
    }
}

impl Local {
    /// The registers that the side holds, as GetVpRegisters reads them (`spec::read`).
    pub fn values(&self) -> (v: Values)
        ensures
            forall|n: nat| #[trigger]
                held(n) ==> v.value(n) == read_value(view_of(Some(*self))->Some_0, n),
    {
        Values {
            apic_base: self.vlapic.apic_base(),
            initial_apic_id: self.vlapic.id() as u64,
            tsc_deadline: self.vlapic.tsc_deadline(),
            cr8: self.vlapic.cr8(),
            activity: match self.activity {
                Activity::Active => 0,
                Activity::WaitForSipi => 1,
                Activity::Halted => 2,
            },
        }
    }
}

/// Reads the registers that a stage B VP's APIC side holds, which `lock` holds, with history
/// `instance`, in one read hold (`Local::values`): `None` for a slot that holds no APIC side. It
/// returns the history's entry for the side that it read.
// Only ghost code reads `instance`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn read(lock: &RwLock<LocalCell, LocalPred>, instance: Tracked<&LocalHistory::Instance>) -> (r:
    (Option<Values>, Tracked<LocalHistory::history>))
    requires
        lock.pred().inst == instance@.id(),
    ensures
        r.1@.instance_id() == instance@.id(),
        r.0 is None <==> r.1@.value() is None,
        r.0 matches Some(v) ==> forall|n: nat| #[trigger]
            held(n) ==> v.value(n) == read_value(r.1@.value()->Some_0, n),
{
    let handle = lock.acquire_read();
    let cell = handle.borrow();
    let tracked found = instance.borrow().observe(cell.clock.borrow());
    if let Some(l) = &cell.local {
        let values = l.values();
        handle.release_read();
        return (Some(values), Tracked(found));
    }
    handle.release_read();
    (None, Tracked(found))
}

} // verus!
