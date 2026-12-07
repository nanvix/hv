// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A sender's delivery to a stage B VP's APIC side (docs/architecture/vlapic.md, "IPIs and
//! kicks"): an interrupt or an NMI, through another VP's IPI or from the VMM, in one hold of the
//! receiver's lock, as one write of the receiver's APIC history. The sender reads where the
//! receiver runs, to kick its CPU, only once the hold ended (`directory::slot::Slot::deliver`), as
//! `apic`'s rule 2 has it.

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_spec::exit::written_events;
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::Event;
use hv_spec::state::IrqSource;

use super::history::LocalHistory;
use super::{LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{tied, view_of};

#[cfg(verus_keep_ghost)]
pub(super) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use spec::{arrival, pends, takes_fixed};

verus! {

/// What a sender delivers to a stage B VP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pend {
    /// A fixed interrupt with `vector`, level-triggered if `level`: a fixed or lowest-priority
    /// IPI's, which is edge-triggered whatever its ICR says, or one that the VMM asserts.
    Fixed { vector: u8, level: bool },
    /// An NMI, which pends whatever the vLAPIC's state, as the VMM's does. An IPI's NMI never
    /// reaches a globally disabled vLAPIC, which is off the APIC bus, so the IPI's path delivers
    /// none to it.
    Nmi,
}

/// The entries of a stage B VP's APIC history that a delivery found and wrote (`pend`).
pub type Entries = (LocalHistory::history, LocalHistory::history);

/// Delivers `p` from `source` to stage B VP `vp`, whose APIC side and history are `lock`'s and
/// `instance`'s, in one hold of the lock (`spec::pends`): the vLAPIC takes a fixed interrupt as
/// hv-vlapic's `assert_fixed` takes it, which drops it while the vLAPIC is globally or software
/// disabled and raises the error interrupt for an illegal vector, and an NMI pends. The hold's one
/// write of the history is unchanged, a stutter, when the vLAPIC drops the interrupt or the slot
/// holds no APIC side. It returns the entries that the hold found and wrote. `vp` is the VP whose
/// slot holds `lock` (`LocalPred::vp`): the error interrupt pends its events from it.
// Only ghost code reads `instance`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn pend(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Ghost(vp): Ghost<VpRef>,
    Ghost(source): Ghost<IrqSource>,
    p: Pend,
) -> (r: Tracked<Entries>)
    requires
        lock.pred().inst == instance@.id(),
        vp == lock.pred().vp,
        !(source is Pic),
    ensures
        r@.0.instance_id() == instance@.id(),
        r@.1.instance_id() == instance@.id(),
        r@.1.key() == r@.0.key() + 1,
        r@.0.value() is None <==> r@.1.value() is None,
        r@.0.value() is Some ==> pends(r@.0.value()->Some_0, r@.1.value()->Some_0, vp, source, p),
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
    let ghost before = view_of(Some(l))->Some_0;
    match p {
        Pend::Fixed { vector, level } => {
            l.vlapic.assert_fixed(vector, level);
            l.events = Ghost(
                written_events(
                    arrival(l.events@, source, vector, takes_fixed(before)),
                    l.vlapic@.1,
                    vp,
                ),
            );
            proof {
                proofs::lemma_fixed_tied(
                    before,
                    view_of(Some(l))->Some_0,
                    vp,
                    source,
                    vector,
                    level,
                    takes_fixed(before),
                );
            }
        },
        Pend::Nmi => {
            l.nmi = true;
            l.events = Ghost(l.events@.insert(Event { source, vector: 2 }));
            proof {
                proofs::lemma_nmi_tied(before, source);
            }
        },
    }
    let tracked written = instance.borrow().write(view_of(Some(l)), &mut clock);
    proof {
        assert(tied(l));
    }
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    Tracked((found, written))
}

} // verus!
