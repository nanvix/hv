// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's `APIC` state, as GetVpState and SetVpState read and write it (docs/abi.md, "The
//! `APIC` state type"): TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 dwords, each of the vLAPIC's
//! registers as its mode reads them, with IRR bit 2 for the VP's pending NMI (hv-vlapic's
//! `Vlapic::state` and `Vlapic::set_state`), and the timer's as its count reads at the root's TSC.
//! GetVpState reads the vLAPIC, the count and the pending NMI from the same side: the claimed
//! record's in setup, or the slot's in one lock hold after finalization.
//!
//! SetVpState takes a state that the vLAPIC can hold in its mode, or, while IA32_APIC_BASE's EN is
//! clear, the state that the VP reports then, with IRR bit 2 either way, and changes nothing
//! otherwise. The claimed setup side is restored directly; a finalized restore writes the side's
//! history once in one lock hold. In either case the vLAPIC loads the state, the timer's count goes
//! on with what the state's had left (hv-vlapic's `Counter::restore`), IRR bit 2 assigns the
//! pending NMI, so that a state without it drops the one pending, and the IRR's vectors pend as the
//! VMM's events, as hv-spec's `abi::apic::set_irr` takes the IRR's words. The write also drops the
//! VP's latched INIT and SIPI, as hv-spec's `hypercall::vp::set_state` drops them for the `APIC`
//! state (`abi::latched::write`). SetVpState can also check a state without taking it, in the same
//! kind of hold, so that it refuses a call whose other inputs fail before it changes anything.
//!
//! `model` states the read in hv-spec's terms: the state that the side reports is the one that
//! hv-spec's GetVpState writes for a VP whose registers and events are the side's.

#[cfg(verus_keep_ghost)]
pub mod model;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_hwspec::lapic::access::{Apic, lvt_index};
#[cfg(verus_only)]
use hv_hwspec::lapic::regs::Lvt;
#[cfg(verus_only)]
use hv_hwspec::msr::apic_mode;
#[cfg(verus_only)]
use hv_spec::abi::apic::nmi_pending;
#[cfg(verus_only)]
use hv_spec::abi::apic::state::{
    TimerWords, restored, timer_of, timer_valid, timer_words, with_timer,
};
use hv_vlapic::count::Counter;
use hv_vlapic::registers::state::STATE_DWORDS;
#[cfg(verus_keep_ghost)]
use hv_vlapic::registers::state::spec::state_allows;
use hv_vlapic::regs::Reg;

use super::history::LocalHistory;
#[cfg(verus_only)]
use super::history::{keeps, marks};
#[cfg(verus_only)]
use super::plan::spec::tied_view;
use super::regs::Cached;
#[cfg(verus_only)]
use super::regs::spec::cached;
use super::send::Entries;
#[cfg(verus_only)]
use super::timer::spec::{clock_of, clock_view};
use super::{Local, LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{sourced, tied, view_of};

#[cfg(verus_keep_ghost)]
use model::vlapic_wf;
#[cfg(verus_keep_ghost)]
use spec::{nmi_of, reported, set as set_spec, state_events};

verus! {

/// `APIC` state `s` with 0 for the timer's registers (`spec::untimed`), as the vLAPIC takes it.
fn untimed(s: &[u32; STATE_DWORDS]) -> (r: [u32; STATE_DWORDS])
    ensures
        r@ == spec::untimed(s@),
{
    let mut r = *s;
    r[40] = 0;
    r[41] = 0;
    r[42] = 0;
    r
}

impl Local {
    /// What the timer's registers read with the timer's clock at `now` (`Local::clock`): the
    /// initial count, the current count, and the divide configuration (hv-spec's
    /// `abi::apic::state::timer_words`), all 0 without a clock.
    fn timer(&self, now: Option<u64>) -> (t: (u32, u32, u32))
        requires
            tied(*self),
        ensures
            ({
                let v = view_of(Some(*self))->Some_0;
                timer_words(v.apic, v.count, clock_view(now)) == (TimerWords {
                    initial: t.0,
                    current: t.1,
                    divide: t.2,
                })
            }),
    {
        proof {
            super::proofs::lemma_counted(self.count, self.vlapic@.1, self.rate);
        }
        let regs = self.vlapic.registers();
        match now {
            Some(now) => (
                self.count.read(regs, Reg::InitialCount, now),
                self.count.read(regs, Reg::CurrentCount, now),
                self.count.read(regs, Reg::Dcr, now),
            ),
            None => (0, 0, 0),
        }
    }

    /// The side's `APIC` state when the root's TSC reads `tsc`, as GetVpState reads it
    /// (`spec::reported`): the vLAPIC's registers, with IRR bit 2 for the pending NMI, and the
    /// timer's (`timer`).
    pub fn state(&self, tsc: u64) -> (s: [u32; STATE_DWORDS])
        requires
            tied(*self),
        ensures
            reported(view_of(Some(*self))->Some_0, s@, tsc),
    {
        let (initial, current, divide) = self.timer(self.clock(tsc));
        let mut s = self.vlapic.state(self.nmi);
        let ghost w = s@;
        s[40] = initial;
        s[41] = current;
        s[42] = divide;
        proof {
            let v = view_of(Some(*self))->Some_0;
            assert(state_allows(v.apic, apic_mode(v.base) is X2Apic, nmi_pending(v.events), w));
            assert(s@ == with_timer(w, timer_words(v.apic, v.count, clock_of(v.rate, tsc))));
        }
        s
    }

    /// The timer's count that the side has once it takes `APIC` state `s` with the timer's clock at
    /// `now` (`Local::clock`), as `spec::set` says: it goes on with what the state's had left, and
    /// a globally disabled vLAPIC, which takes only what its timer reads, keeps its own. `None` if
    /// the side doesn't take the state's timer registers.
    fn next_count(&self, s: &[u32; STATE_DWORDS], now: Option<u64>) -> (r: Option<Counter>)
        requires
            tied(*self),
        ensures
            ({
                let v = view_of(Some(*self))->Some_0;
                let (mode, t, clock) = (apic_mode(v.base), timer_of(s@), clock_view(now));
                if mode is XApic || mode is X2Apic {
                    &&& r is Some == timer_valid(t, s@[32], clock is Some)
                    &&& r matches Some(c) ==> {
                        &&& c@ == restored(t, clock)
                        &&& c.held() == 0
                        &&& forall|a: Apic|
                            a.lvt[lvt_index(Lvt::Timer)] == s@[32] ==> #[trigger] c.wf(a)
                    }
                } else {
                    &&& r is Some == (t == timer_words(v.apic, v.count, clock))
                    &&& r matches Some(c) ==> c == self.count
                }
            }),
    {
        if !self.vlapic.on_bus() {
            let (initial, current, divide) = self.timer(now);
            return if s[40] == initial && s[41] == current && s[42] == divide {
                Some(self.count)
            } else {
                None
            };
        }
        match now {
            Some(now) => Counter::restore(s[40], s[41], s[42], s[32], now),
            None => if s[40] == 0 && s[41] == 0 && s[42] == 0 {
                Some(Counter::power_up())
            } else {
                None
            },
        }
    }

    /// Takes `APIC` state `s` when the root's TSC reads `tsc`, as SetVpState sets it (`spec::set`):
    /// it returns whether the side takes it, and changes nothing if it doesn't. A state that it
    /// takes also assigns the pending NMI, from IRR bit 2, and drops the latched INIT and SIPI.
    pub fn set_state(&mut self, s: &[u32; STATE_DWORDS], tsc: u64) -> (ok: bool)
        requires
            tied(*old(self)),
        ensures
            tied(*final(self)),
            ok == set_spec(view_of(Some(*old(self)))->Some_0, s@, tsc) is Some,
            !ok ==> view_of(Some(*final(self))) == view_of(Some(*old(self))),
            !ok ==> *final(self) == (Local { vlapic: final(self).vlapic, ..*old(self) }),
            ok ==> view_of(Some(*final(self))) == set_spec(
                view_of(Some(*old(self)))->Some_0,
                s@,
                tsc,
            ),
            ok ==> !final(self).init && final(self).sipi is None,
    {
        let ghost from = self.vlapic@;
        let count = match self.next_count(s, self.clock(tsc)) {
            Some(count) => count,
            None => return false,
        };
        let plain = untimed(s);
        if self.vlapic.set_state(&plain).is_none() {
            return false;
        }
        proof {
            super::proofs::lemma_counted(self.count, from.1, self.rate);
        }
        self.count = count;
        let nmi = s[21] & 4 != 0;
        proof {
            let x2apic = apic_mode(from.0) is X2Apic;
            proofs::lemma_loaded_untimed(from.1, x2apic, s@);
            super::proofs::lemma_counted(self.count, self.vlapic@.1, self.rate);
            if apic_mode(from.0) is XApic || x2apic {
                proofs::lemma_loaded_irr(from.1, x2apic, plain@);
            }
            proofs::lemma_state_events(self.events@, self.vlapic@.1, nmi);
        }
        self.nmi = nmi;
        self.events = Ghost(state_events(self.events@, self.vlapic@.1, nmi));
        self.init = false;
        self.sipi = None;
        true
    }

    /// Whether the side takes `APIC` state `s` when the root's TSC reads `tsc` (`set_state`),
    /// checked without changing anything.
    pub fn takes_state(&self, s: &[u32; STATE_DWORDS], tsc: u64) -> (ok: bool)
        requires
            tied(*self),
        ensures
            ok == set_spec(view_of(Some(*self))->Some_0, s@, tsc) is Some,
    {
        self.next_count(s, self.clock(tsc)).is_some() && self.vlapic.takes_state(&untimed(s))
    }

    /// Validate without writing when the register page was rejected. Both ownership paths apply
    /// the same restore and keep every pending event sourced to this child.
    pub(crate) fn restore_state(
        &mut self,
        s: &[u32; STATE_DWORDS],
        take: bool,
        tsc: u64,
        Ghost(p): Ghost<nat>,
    ) -> (ok: bool)
        requires
            tied(*old(self)),
            sourced(old(self).events@, p),
        ensures
            tied(*final(self)),
            sourced(final(self).events@, p),
            ({
                let b = view_of(Some(*old(self)))->Some_0;
                &&& tied_view(b)
                &&& vlapic_wf(b.apic)
                &&& ok == set_spec(b, s@, tsc) is Some
                &&& view_of(Some(*final(self))) == if take && ok {
                    set_spec(b, s@, tsc)
                } else {
                    Some(b)
                }
            }),
    {
        let ghost start = self.events@;
        proof {
            self.vlapic.lemma_wf();
            self.vlapic.lemma_ids();
            super::proofs::lemma_tied_view(*self);
        }
        if !take {
            return self.takes_state(s, tsc);
        }
        let ok = self.set_state(s, tsc);
        proof {
            if ok {
                proofs::lemma_state_sources(start, self.vlapic@.1, nmi_of(s@));
                super::lemma_sourced(start, self.events@, p);
            }
        }
        ok
    }
}

/// What a hold that reads the `APIC` state gives: the state, the deadline and CR8 as the VP port
/// keeps them (`regs::Cached`), and whether the side was dirty (`Local::dirty`).
pub type StateRead = ([u32; STATE_DWORDS], Cached, bool);

/// Reads the `APIC` state of the stage B VP's APIC side that `lock` holds, with history `instance`,
/// in one hold, with the timer's registers as they read at root TSC `tsc` (`Local::state`), and
/// with IA32_TSC_DEADLINE as the vLAPIC keeps it: `None` for a slot that holds no APIC side. It
/// returns the history's entry for the side that it read, whose activity is never a shutdown, whose
/// events are tied to its vLAPIC, whose registers are as hv-vlapic's always are
/// (`model::vlapic_wf`), and whose events come from sources that hv-spec permits at the VP, and
/// whether the side was dirty (`Local::dirty`). The deadline comes with CR8, the TPR's class, as
/// the VP port keeps both (`regs::Cached`). As `regs::read` does, the hold marks the side with the
/// VP port's `mark`, and is a write hold for it, and seals it with the port's `seal` of it: a side
/// that the hold found sealed kept the mark.
// Only ghost code reads `instance`, `mark` and `seal`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn read(
    lock: &RwLock<LocalCell, LocalPred>,
    tsc: u64,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    Tracked(seal): Tracked<&mut LocalHistory::sealed>,
) -> (r: (Option<StateRead>, Tracked<LocalHistory::history>))
    requires
        lock.pred().inst == instance@.id(),
        old(mark).instance_id() == instance@.id(),
        old(seal).instance_id() == instance@.id(),
    ensures
        r.1@.instance_id() == instance@.id(),
        final(mark).instance_id() == instance@.id(),
        final(seal).instance_id() == instance@.id(),
        r.0 is None <==> r.1@.value() is None,
        r.0 matches Some((s, d, dirty)) ==> {
            &&& reported(r.1@.value()->Some_0, s@, tsc)
            &&& d == cached(r.1@.value()->Some_0)
            &&& !dirty || old(seal).value() ==> keeps(old(mark).value(), r.1@.value()->Some_0)
            &&& final(seal).value()
        },
        r.1@.value() matches Some(found) ==> {
            &&& !(found.activity is Shutdown)
            &&& tied_view(found)
            &&& vlapic_wf(found.apic)
            &&& sourced(found.events, lock.pred().vp.partition)
            &&& final(mark).value() == marks(found)
        },
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: side, clock: Tracked(mut clock) } = cell;
    let tracked found = instance.borrow().observe(&clock);
    let mut l = match side {
        Some(l) => l,
        None => {
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return (None, Tracked(found));
        },
    };
    let s = l.state(tsc);
    let d = l.cached();
    let dirty = l.dirty;
    proof {
        l.vlapic.lemma_wf();
        l.vlapic.lemma_ids();
        if seal.value() {
            instance.borrow().sealed_clean(&clock, &*seal);
        }
        if !dirty || seal.value() {
            instance.borrow().kept(&clock, &*mark);
        }
        instance.borrow().clean(&mut clock, &mut *mark);
        instance.borrow().seal(&clock, &mut *seal);
    }
    l.dirty = false;
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (Some((s, d, dirty)), Tracked(found))
}

/// Writes `APIC` state `s` to the stage B VP's APIC side that `lock` holds, with history
/// `instance`, in one write hold, as `Local::set_state` takes it at root TSC `tsc`, if `take`;
/// otherwise it only checks whether the side takes the state (`Local::takes_state`), and writes
/// nothing. It returns `None` for a slot that holds no APIC side, which it leaves as it is, and
/// otherwise whether the side takes the state, with IA32_TSC_DEADLINE as the vLAPIC keeps it after
/// the hold, and the history's entries for the side that the hold found, whose activity is never a
/// shutdown, whose events are tied to its vLAPIC and come from sources that hv-spec permits at the
/// VP, and whose registers are as hv-vlapic's always are (`model::vlapic_wf`), and for the one that
/// it left: one write if the side took it, and none if it didn't. The history's view holds the
/// latched INIT and SIPI as events, which a state that the side takes drops with its `init` and
/// `sipi` fields. The deadline comes with CR8, the TPR's class, as the VP port keeps both
/// (`regs::Cached`). As `regs::write` does, it also returns whether the side was dirty as the hold
/// found it, and marks the side that it leaves with the VP port's `mark`, and writes it with the
/// port's `seal` of it, which it unseals first and seals again once it marks the side.
// Only ghost code reads `instance`, `mark` and `seal`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn write(
    lock: &RwLock<LocalCell, LocalPred>,
    tsc: u64,
    instance: Tracked<&LocalHistory::Instance>,
    s: &[u32; STATE_DWORDS],
    take: bool,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    Tracked(seal): Tracked<&mut LocalHistory::sealed>,
) -> (r: (Option<(bool, Cached, bool)>, Tracked<Entries>))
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
        (take && r.0 matches Some((true, _, _))) ==> r.1@.1.key() == r.1@.0.key() + 1,
        !(take && r.0 matches Some((true, _, _))) ==> r.1@.1 == r.1@.0,
        r.0 matches Some((_, d, _)) ==> d == cached(r.1@.1.value()->Some_0),
        r.0 matches Some((_, _, dirty)) ==> !dirty || old(seal).value() ==> keeps(
            old(mark).value(),
            r.1@.0.value()->Some_0,
        ),
        r.0 is Some ==> final(seal).value(),
        r.1@.1.value() matches Some(after) ==> {
            &&& !(after.activity is Shutdown)
            &&& sourced(after.events, lock.pred().vp.partition)
            &&& final(mark).value() == marks(after)
        },
        r.1@.0.value() matches Some(found) ==> {
            &&& r.0->Some_0.0 == (set_spec(found, s@, tsc) is Some)
            &&& take && r.0->Some_0.0 ==> r.1@.1.value() == set_spec(found, s@, tsc)
            &&& !(found.activity is Shutdown)
            &&& tied_view(found)
            &&& vlapic_wf(found.apic)
            &&& sourced(found.events, lock.pred().vp.partition)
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
    let dirty = l.dirty;
    proof {
        if seal.value() {
            instance.borrow().sealed_clean(&clock, &*seal);
        }
        if !dirty || seal.value() {
            instance.borrow().kept(&clock, &*mark);
        }
    }
    let ok = l.restore_state(s, take, tsc, Ghost(lock.pred().vp.partition));
    let d = l.cached();
    let tracked after = if take && ok {
        instance.borrow().unseal(&mut *seal);
        instance.borrow().write(view_of(Some(l)), &mut clock, &*seal)
    } else {
        found
    };
    proof {
        instance.borrow().clean(&mut clock, &mut *mark);
        instance.borrow().seal(&clock, &mut *seal);
    }
    l.dirty = false;
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (Some((ok, d, dirty)), Tracked((found, after)))
}

} // verus!
