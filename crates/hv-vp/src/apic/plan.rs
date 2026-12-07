// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A dispatch's plan for a stage B VP's next entry, from the VP's APIC side, and its take of what
//! the plan injects, in one hold of the VP's lock (docs/architecture/vlapic.md, "Running a stage B
//! VP"). A sender between a plan and its take could add a higher vector, which the take would then
//! pass over, so the two share the hold, which ends before the entry (`apic`'s rules).
//!
//! The plan reads the APIC side, and the take is the hold's write (hv-spec's `Step::Inject`), an
//! unchanged one, a stutter, when the plan injects nothing fresh. A hold that finds no APIC side,
//! which a dispatch never does (`apic`), changes nothing and writes its `None` back unchanged, a
//! stutter, and the dispatch ends the run as for an entry that the gate held back, with the VP as it
//! was (hv-spec's `Exit::Yield`).

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_spec::exit::untaken;
#[cfg(verus_only)]
use hv_spec::state::{Event, IrqSource};
use hv_virt::event::{Injection, Interruptibility, Plan, plan};

use super::history::LocalHistory;
use super::{LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{tied, view_of};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use spec::plans;

verus! {

/// The entries of a stage B VP's APIC history that a plan read and wrote (`plan_take`): the APIC
/// side that the plan read, and the hold's write.
pub type Entries = (LocalHistory::history, LocalHistory::history);

/// Plans the next entry of a stage B VP, whose APIC side and history are `lock`'s and
/// `instance`'s, and takes what the plan injects fresh, in one hold. `redo` is the VP's delivery
/// to redo, `state` what blocks its events, `debug` whether its entry delivers a debug exception
/// first, and `pic` the PIC's vector in its run page, if any. The plan injects what hv-virt's
/// `plan` chooses from the delivery to redo, the VP's NMI, and the interrupt that its APIC side
/// gives (`spec::interrupt`), and the take leaves the side as `spec::taken` says. The plan's
/// windows are `plan`'s, but the PIC's vector, injected fresh, leaves the interrupt window open for
/// the vLAPIC's pending vector, if any. It returns the plan, with whether it injects the PIC's
/// vector fresh, which the caller takes from the run page, or `None` for a slot that holds no APIC
/// side, which it leaves as it is.
// Only ghost code reads `instance`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn plan_take(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    redo: Option<Injection>,
    state: Interruptibility,
    debug: bool,
    pic: Option<u8>,
) -> (r: (Option<(Plan, bool)>, Tracked<Entries>))
    requires
        lock.pred().inst == instance@.id(),
    ensures
        r.1@.0.instance_id() == instance@.id() && r.1@.1.instance_id() == instance@.id(),
        r.1@.1.key() == r.1@.0.key() + 1,
        r.0 is None ==> r.1@.0.value() is None && r.1@.1.value() is None,
        r.0 matches Some((p, from)) ==> {
            &&& r.1@.0.value() is Some
            &&& r.1@.1.value() is Some
            &&& plans(
                r.1@.0.value()->Some_0,
                r.1@.1.value()->Some_0,
                redo,
                state,
                debug,
                pic,
                p,
                from,
            )
        },
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked before = instance.borrow().observe(&clock);
    let mut l = match held {
        Some(l) => l,
        None => {
            let tracked after = instance.borrow().write(None, &mut clock);
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return (None, Tracked((before, after)));
        },
    };
    let ghost read = view_of(Some(l))->Some_0;
    let accepted = l.vlapic.accepts_pic();
    let interrupt = if accepted && pic.is_some() {
        pic
    } else {
        l.vlapic.pending()
    };
    let mut p = plan(redo, l.nmi, interrupt, state, debug);
    let mut from = false;
    if redo.is_none() {
        match p.inject {
            Some(Injection::Nmi) => {
                l.nmi = false;
                l.events = Ghost(untaken(l.events@, Event { source: IrqSource::Vmm, vector: 2 }));
                proof {
                    proofs::lemma_nmi_taken(read);
                }
            },
            Some(Injection::Interrupt { vector }) => {
                let pics = match pic {
                    Some(v) => accepted && v == vector,
                    None => false,
                };
                if pics {
                    from = true;
                    // The PIC's vector went ahead of the vLAPIC's, which the VP can take as soon
                    // as it can take the PIC's: its window brings the VP back for it.
                    p.interrupt_window = l.vlapic.pending().is_some();
                } else {
                    proof {
                        proofs::lemma_vector_taken(read, vector);
                    }
                    l.vlapic.dispatch(vector);
                    l.events = Ghost(
                        untaken(l.events@, Event { source: IrqSource::Vmm, vector: vector as nat }),
                    );
                }
            },
            _ => {},
        }
    }
    let ghost left = view_of(Some(l));
    let tracked after = instance.borrow().write(left, &mut clock);
    proof {
        assert(tied(l));
    }
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (Some((p, from)), Tracked((before, after)))
}

} // verus!
