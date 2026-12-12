// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP that shut down (docs/architecture/vlapic.md, "Halts and wakes"): only its record
//! holds the shutdown, which hv-spec's model of the VP takes as its activity, so its APIC side,
//! whose activity is never a shutdown, mustn't say that it's halted. Otherwise a destination-based
//! interrupt that the VP takes would put it in the call's wake set (`directory::slot::Received`),
//! which hv-spec's leaves a shut-down VP out of (`hypercall::interrupt::scan::spec::wakes`). The
//! dispatch whose VP shut down leaves the side not halted, in one hold of the VP's lock, as one
//! write of its APIC history (`unhalt`).

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use super::history::LocalHistory;
use super::send::Entries;
#[cfg(verus_only)]
use super::view_of;
use super::{Activity, LocalCell, LocalPred};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use spec::unhalted;

verus! {

/// Leaves the APIC side that `lock` holds, with history `instance`, not halted, in one write hold
/// (`spec::unhalted`): a halted side becomes active, and any other stays as it is. The write marks
/// the side dirty (`super::Local::dirty`), as every write but a delivery does. A slot that holds no
/// APIC side keeps none, and the write is a stutter. It returns the entries that the hold found and
/// wrote.
// Only ghost code reads `instance`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn unhalt(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
) -> (r: Tracked<Entries>)
    requires
        lock.pred().inst == instance@.id(),
    ensures
        r@.0.instance_id() == instance@.id(),
        r@.1.instance_id() == instance@.id(),
        r@.1.key() == r@.0.key() + 1,
        r@.0.value() is None <==> r@.1.value() is None,
        r@.0.value() is Some ==> r@.1.value()->Some_0 == unhalted(r@.0.value()->Some_0),
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked found = instance.borrow().observe(&clock);
    let mut l = match held {
        Some(l) => l,
        None => {
            let tracked written = instance.borrow().write(None, &mut clock);
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return Tracked((found, written));
        },
    };
    l.dirty = true;
    if let Activity::Halted = l.activity {
        l.activity = Activity::Active;
    }
    let tracked written = instance.borrow().write(view_of(Some(l)), &mut clock);
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    Tracked((found, written))
}

} // verus!
