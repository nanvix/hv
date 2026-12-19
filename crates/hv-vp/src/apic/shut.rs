// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP that shut down (docs/architecture/vlapic.md, "Halts and wakes"): only its record
//! holds the shutdown, which hv-spec's model of the VP takes as its activity, so its APIC side,
//! whose activity is never a shutdown, mustn't say that it's halted. Otherwise a destination-based
//! interrupt that the VP takes would put it in the call's wake set (`directory::slot::Received`),
//! which hv-spec's leaves a shut-down VP out of (`hypercall::interrupt::scan::spec::wakes`). The
//! dispatch whose VP shut down leaves the side not halted, in one hold of the VP's lock, as one
//! write of its APIC history (`unhalt`). The VP port's first hold of the VP, which refreshes its
//! view from the side and marks the side, leaves it not halted too (`refresh`), so the mark that
//! the port keeps for a VP that it holds shut down, or parked shut, isn't halted, and nor is the
//! side while it keeps the mark (`history::keeps`).

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use super::history::LocalHistory;
#[cfg(verus_only)]
use super::history::marks;
use super::regs::Cached;
#[cfg(verus_only)]
use super::regs::spec::cached;
use super::send::Entries;
use super::{Activity, LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{sourced, view_of};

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
    Tracked(seal): Tracked<&LocalHistory::sealed>,
) -> (r: Tracked<Entries>)
    requires
        lock.pred().inst == instance@.id(),
        seal.instance_id() == instance@.id(),
        !seal.value(),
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
            let tracked written = instance.borrow().write(None, &mut clock, seal);
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return Tracked((found, written));
        },
    };
    l.dirty = true;
    if let Activity::Halted = l.activity {
        l.activity = Activity::Active;
    }
    let tracked written = instance.borrow().write(view_of(Some(l)), &mut clock, seal);
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    Tracked((found, written))
}

/// The VP port's hold of the APIC side of a stage B VP that shut down, which `lock` holds, with
/// history `instance`, as the port refreshes its view of the VP from the side: as `unhalt` does, it
/// leaves the side not halted (`spec::unhalted`), with a write that a side that isn't halted needs
/// none of, and then it marks the side with the VP port's `mark` (`history::LocalHistory::clean`),
/// without checking the dirty bit, which the VP's run left set. It returns `None` for a slot that
/// holds no APIC side, which it leaves as it is, and otherwise IA32_TSC_DEADLINE and CR8 as the
/// port keeps them (`regs::Cached`), and the history's entries for the side that it found, whose
/// activity is never a shutdown and whose events come from sources that hv-spec permits at the VP,
/// and for the side that it left, which the mark takes. It writes the side with the port's `seal`
/// of it, which it unseals first, and seals the side once it marks it.
// Only ghost code reads `instance`, `mark` and `seal`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn refresh(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    Tracked(seal): Tracked<&mut LocalHistory::sealed>,
) -> (r: (Option<Cached>, Tracked<Entries>))
    requires
        lock.pred().inst == instance@.id(),
        old(mark).instance_id() == instance@.id(),
        old(seal).instance_id() == instance@.id(),
    ensures
        r.1@.0.instance_id() == instance@.id(),
        r.1@.1.instance_id() == instance@.id(),
        final(mark).instance_id() == instance@.id(),
        final(seal).instance_id() == instance@.id(),
        r.0 is None <==> r.1@.0.value() is None,
        r.1@.0.value() is None ==> r.1@.1 == r.1@.0,
        r.1@.0.value() matches Some(b) ==> {
            &&& r.1@.1.value() == Some(unhalted(b))
            &&& r.0 == Some(cached(unhalted(b)))
            &&& !(b.activity is Shutdown)
            &&& sourced(b.events, lock.pred().vp.partition)
            &&& final(mark).value() == marks(unhalted(b))
            &&& final(seal).value()
        },
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: side, clock: Tracked(mut clock) } = cell;
    let tracked found = instance.borrow().observe(&clock);
    let mut l = match side {
        Some(l) => l,
        None => {
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return (None, Tracked((found, found)));
        },
    };
    let tracked mut left = found;
    if let Activity::Halted = l.activity {
        l.activity = Activity::Active;
        l.dirty = true;
        proof {
            instance.borrow().unseal(&mut *seal);
            left = instance.borrow().write(view_of(Some(l)), &mut clock, &*seal);
        }
    }
    proof {
        instance.borrow().clean(&mut clock, &mut *mark);
        instance.borrow().seal(&clock, &mut *seal);
    }
    l.dirty = false;
    let cached = l.cached();
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (Some(cached), Tracked((found, left)))
}

} // verus!
