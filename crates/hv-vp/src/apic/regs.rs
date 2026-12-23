// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers that a stage B VP's APIC side holds, as the VP register calls read and write
//! them (docs/abi.md, "Stage B"): IA32_APIC_BASE and `InitialApicId`, which hv-spec's VP stores,
//! and CR8, IA32_TSC_DEADLINE, the latched INIT and SIPI, and the internal activity state, which
//! hv-spec's `abi::apic::derived` derives (`proofs::lemma_read`). The internal activity state is
//! the side's activity, the one that hv's halt decision reads and writes (`halt`), so a stage B
//! VP's activity has one home. GetVpRegisters reads all six in one hold, its one linearization
//! point.
//!
//! SetVpRegisters' entries apply to the side in their order, each to the side as the earlier ones
//! left it, all or none, as hv-spec's `decode::vp::folded` takes them: hv checks every entry
//! before it writes any, in one write hold, which writes the side's history once. A write of the
//! internal activity state, even of the activity that the VP has, also drops the VP's latched
//! INIT and SIPI in that write, as hv-spec's `hypercall::vp::set_state` drops them
//! (`abi::latched::write`): a VP that the VMM leaves waiting for a SIPI then waits for a new one. A
//! write of the latches' own register, after it, puts the VMM's in place of them. A write of
//! neither keeps them.

#[cfg(verus_keep_ghost)]
pub mod fold;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod setup;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use vstd::pervasive::unreached;
use vstd::prelude::*;
use vstd::rwlock::RwLock;

use hv_abi_verus::register::register_name as name;
#[cfg(verus_keep_ghost)]
use hv_hwspec::lapic::cr8_from_tpr;
use hv_vlapic::count::Counter;
use hv_vlapic::vlapic::Vlapic;

use super::history::LocalHistory;
#[cfg(verus_only)]
use super::history::{keeps, marks};
use super::send::Entries;
use super::{Activity, Local, LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{sourced, tied, view_of};
#[cfg(verus_keep_ghost)]
use hv_spec::abi::latched;
#[cfg(verus_only)]
use hv_spec::state::Event;

#[cfg(verus_keep_ghost)]
use spec::{
    cached, held, read as read_value, relatched, reset_events, resets, sets_activity, unlatched,
    vector_of, written,
};

verus! {

/// Whether register `n` is one that a stage B VP's APIC side holds (`spec::held`).
pub fn holds(n: u32) -> (r: bool)
    ensures
        r == held(n as nat),
{
    n == name::APIC_BASE.0 || n == name::INITIAL_APIC_ID.0 || n == name::TSC_DEADLINE.0 || n
        == name::CR8.0 || n == name::LATCHED_INIT_SIPI.0 || n == name::INTERNAL_ACTIVITY_STATE.0
}

/// The value of the register of a latched INIT, if `init`, and a latched SIPI, with `sipi`'s
/// vector (hv-spec's `abi::latched::value_of`).
fn latches_value(init: bool, sipi: Option<u8>) -> (r: u64)
    ensures
        r as int == latched::value_of(init, vector_of(sipi)),
{
    let low: u64 = if init {
        1
    } else {
        0
    };
    match sipi {
        Some(vector) => low + 2 + 0x100 * vector as u64,
        None => low,
    }
}

/// Whether the latched INIT is set in `value` of the latches' register, and the vector of its SIPI,
/// or `None` if the register doesn't take `value` (hv-spec's `abi::latched::valid`).
fn latches_of(value: u128) -> (r: Option<(bool, Option<u8>)>)
    ensures
        r is Some == latched::valid(value as int),
        r matches Some((init, sipi)) ==> init == latched::sets_init(value as int) && vector_of(sipi)
            == latched::sets_sipi(value as int),
{
    if value >= 0x1_0000 {
        return None;
    }
    let init = value % 2 == 1;
    let sipi = if value / 2 % 2 == 1 {
        Some((value / 0x100) as u8)
    } else {
        None
    };
    if latches_value(init, sipi) as u128 == value {
        Some((init, sipi))
    } else {
        None
    }
}

/// Whether SetVpRegisters' `entries` write the internal activity state (`spec::sets_activity`).
pub fn writes_activity(entries: &[(u32, u128)]) -> (r: bool)
    ensures
        r == sets_activity(entries@),
{
    let mut k: usize = 0;
    while k < entries.len()
        invariant
            k <= entries@.len(),
            forall|j: int|
                0 <= j < k ==> #[trigger] entries@[j].0 != name::INTERNAL_ACTIVITY_STATE.0,
        decreases entries@.len() - k,
    {
        if entries[k].0 == name::INTERNAL_ACTIVITY_STATE.0 {
            return true;
        }
        k += 1;
    }
    false
}

/// The registers that a stage B VP's APIC side holds, as GetVpRegisters reads them
/// (`Local::values`): the VP port's (`hv_partition::ports::vps::ApicRegs`), through which
/// hv-partition reads them.
pub use hv_partition::ports::vps::ApicRegs as Values;

/// What the VP port keeps of a stage B VP's APIC side beside the VP's view (`spec::cached`):
/// IA32_TSC_DEADLINE as the vLAPIC keeps it, whatever the timer's mode, and CR8, the TPR's class.
pub type Cached = (u64, u64);

impl Local {
    /// The registers that the side holds, as GetVpRegisters reads them (`spec::read`).
    pub fn values(&self) -> (v: Values)
        requires
            tied(*self),
        ensures
            forall|n: nat| #[trigger]
                held(n) ==> v.value(n) == read_value(view_of(Some(*self))->Some_0, n),
    {
        proof {
            proofs::lemma_latches_read(*self);
        }
        Values {
            apic_base: self.vlapic.apic_base(),
            initial_apic_id: self.vlapic.id() as u64,
            tsc_deadline: self.vlapic.tsc_deadline(),
            cr8: self.vlapic.cr8(),
            latched: latches_value(self.init, self.sipi),
            activity: match self.activity {
                Activity::Active => 0,
                Activity::WaitForSipi => 1,
                Activity::Halted => 2,
            },
        }
    }

    /// What the VP port keeps of the side beside a held VP's view (`Cached`).
    pub fn cached(&self) -> (c: Cached)
        ensures
            c == cached(view_of(Some(*self))->Some_0),
    {
        (self.vlapic.deadline(), self.vlapic.cr8())
    }

    /// Takes SetVpRegisters' `entries`, by name and value, in their order, each to the side as the
    /// earlier ones left it, on a VP whose physical addresses have `width` bits (`spec::written`):
    /// the entries for the registers that the side doesn't hold are the VP's record's, which the
    /// side leaves as they are. All or none: it returns whether the side takes every entry, and
    /// changes nothing if it doesn't. A write of the internal activity state drops the latched
    /// INIT and SIPI, whatever its value, and a write of their register replaces them: the side's
    /// fields, and the events that stand for them (`spec::unlatched`, `spec::relatched`).
    pub fn set_registers(&mut self, entries: &[(u32, u128)], width: u64) -> (ok: bool)
        requires
            tied(*old(self)),
            width < 64,
        ensures
            tied(*final(self)),
            ok == written(
                view_of(Some(*old(self)))->Some_0,
                width,
                entries@,
                entries@.len(),
            ) is Some,
            !ok ==> *final(self) == *old(self),
            ok ==> view_of(Some(*final(self))) == written(
                view_of(Some(*old(self)))->Some_0,
                width,
                entries@,
                entries@.len(),
            ),
    {
        let ghost start = view_of(Some(*self))->Some_0;
        // Every entry's value, against the IA32_APIC_BASE that the earlier ones leave, before any
        // write: whether the side takes an entry depends on nothing else of it.
        let mut base = self.vlapic.apic_base();
        let mut k: usize = 0;
        while k < entries.len()
            invariant
                k <= entries@.len(),
                width < 64,
                *self == *old(self),
                tied(*self),
                start == view_of(Some(*self))->Some_0,
                written(start, width, entries@, k as nat) is Some,
                base == written(start, width, entries@, k as nat)->Some_0.base,
            decreases entries@.len() - k,
        {
            let (n, value) = entries[k];
            let ok = if n == name::APIC_BASE.0 {
                value <= u64::MAX as u128 && !Vlapic::base_write_faults(base, value as u64, width)
            } else if n == name::INITIAL_APIC_ID.0 {
                value < 0xffff_ffff
            } else if n == name::INTERNAL_ACTIVITY_STATE.0 {
                value <= 2
            } else if n == name::LATCHED_INIT_SIPI.0 {
                latches_of(value).is_some()
            } else if n == name::TSC_DEADLINE.0 {
                value <= u64::MAX as u128
            } else if n == name::CR8.0 {
                value < 0x10
            } else {
                true
            };
            if !ok {
                proof {
                    proofs::lemma_refused(start, width, entries@, (k + 1) as nat, entries@.len());
                }
                return false;
            }
            if n == name::APIC_BASE.0 {
                base = value as u64;
            }
            k += 1;
        }
        let mut k: usize = 0;
        while k < entries.len()
            invariant
                k <= entries@.len(),
                width < 64,
                written(start, width, entries@, entries@.len()) is Some,
                view_of(Some(*self)) == written(start, width, entries@, k as nat),
                tied(*self),
            decreases entries@.len() - k,
        {
            proof {
                proofs::lemma_taken(start, width, entries@, (k + 1) as nat, entries@.len());
            }
            let (n, value) = entries[k];
            let ghost prior = *self;
            if n == name::APIC_BASE.0 {
                let ghost events = self.events@;
                let from = self.vlapic.apic_base();
                let _taken = self.vlapic.set_apic_base(value as u64, width);
                if Vlapic::base_write_resets(from, value as u64) {
                    self.count = Counter::power_up();
                    proof {
                        super::proofs::lemma_stopped(self.vlapic@.1.lvt, self.rate);
                    }
                }
                self.events = Ghost(
                    if resets(from, value as u64) {
                        reset_events(events)
                    } else {
                        events
                    },
                );
                proof {
                    assert(_taken);
                    proofs::lemma_reset_events(events);
                    proofs::lemma_reset_latches(events);
                    super::proofs::lemma_tied_kept(prior, *self);
                }
            } else if n == name::INITIAL_APIC_ID.0 {
                self.vlapic.set_id(value as u32);
            } else if n == name::INTERNAL_ACTIVITY_STATE.0 {
                proof {
                    proofs::lemma_unlatched(prior);
                }
                self.events = Ghost(unlatched(self.events@));
                self.activity = if value == 0 {
                    Activity::Active
                } else if value == 1 {
                    Activity::WaitForSipi
                } else {
                    Activity::Halted
                };
                self.init = false;
                self.sipi = None;
            } else if n == name::LATCHED_INIT_SIPI.0 {
                // The first loop took the value.
                let (init, sipi) = match latches_of(value) {
                    Some(latches) => latches,
                    None => unreached(),
                };
                proof {
                    proofs::lemma_relatched(prior, value as int);
                }
                self.events = Ghost(relatched(self.events@, value as int));
                self.init = init;
                self.sipi = sipi;
            } else if n == name::TSC_DEADLINE.0 {
                self.vlapic.set_tsc_deadline(value as u64);
            } else if n == name::CR8.0 {
                let cr8 = value as u64;
                proof {
                    assert(cr8 >> 4u64 == 0) by (bit_vector)
                        requires
                            cr8 < 0x10,
                    ;
                }
                self.vlapic.set_cr8(cr8);
            }
            k += 1;
        }
        true
    }
}

/// Reads the registers that a stage B VP's APIC side holds, which `lock` holds, with history
/// `instance`, in one hold (`Local::values`), and IA32_TSC_DEADLINE as the vLAPIC keeps it,
/// whatever the timer's mode: `None` for a slot that holds no APIC side. It returns the history's
/// entry for the side that it read, whose activity is an APIC side's, never a shutdown, and whose
/// events come from sources that hv-spec permits at the VP (`apic::sourced`), and whether the
/// side was dirty (`Local::dirty`). The VP port's GetVpRegisters refreshes the VP's view from that
/// side, as does its hold of the VP, so the hold marks the side with the port's `mark`
/// (`history::LocalHistory::clean`), and is a write hold for it: the mark takes the side's events
/// and activity, which kept the mark (`history::keeps`) if the side wasn't dirty. The port holds
/// the VP, so it then seals the side with its `seal` of it (`history::LocalHistory::seal`): a
/// side that the hold found sealed took no write but deliveries since, so it kept the mark too.
// Only ghost code reads `instance`, `mark` and `seal`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn read(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    Tracked(seal): Tracked<&mut LocalHistory::sealed>,
) -> (r: (Option<(Values, u64, bool)>, Tracked<LocalHistory::history>))
    requires
        lock.pred().inst == instance@.id(),
        old(mark).instance_id() == instance@.id(),
        old(seal).instance_id() == instance@.id(),
    ensures
        r.1@.instance_id() == instance@.id(),
        final(mark).instance_id() == instance@.id(),
        final(seal).instance_id() == instance@.id(),
        r.0 is None <==> r.1@.value() is None,
        r.0 matches Some((v, d, dirty)) ==> {
            &&& d == r.1@.value()->Some_0.deadline
            &&& forall|n: nat| #[trigger]
                held(n) ==> v.value(n) == read_value(r.1@.value()->Some_0, n)
            &&& !dirty || old(seal).value() ==> keeps(old(mark).value(), r.1@.value()->Some_0)
            &&& final(seal).value()
        },
        r.1@.value() matches Some(l) ==> {
            &&& !(l.activity is Shutdown)
            &&& sourced(l.events, lock.pred().vp.partition)
            &&& final(mark).value() == marks(l)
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
    let values = l.values();
    let d = l.vlapic.deadline();
    let dirty = l.dirty;
    proof {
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
    (Some((values, d, dirty)), Tracked(found))
}

/// Reads CR8, the class of the TPR, of the stage B VP's APIC side that `lock` holds, with history
/// `instance`, in one read hold: `None` for a slot that holds no APIC side. It returns the
/// history's entry for the side that it read, which is `after`'s, if any, or a later one: `after`
/// is an entry of the same history that the caller holds. DispatchVp reads it after the run, for
/// the VP's register page and exit message, with the last entry of its holds of the side before it
/// (`child::Host::shown`).
// Only ghost code reads `instance` and `after`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn cr8(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(after): Tracked<&Option<LocalHistory::history>>,
) -> (r: (Option<u8>, Tracked<LocalHistory::history>))
    requires
        lock.pred().inst == instance@.id(),
        after matches Some(e) ==> e.instance_id() == instance@.id(),
    ensures
        r.1@.instance_id() == instance@.id(),
        after matches Some(e) ==> e.key() <= r.1@.key(),
        r.0 is None <==> r.1@.value() is None,
        r.0 matches Some(c) ==> c < 16 && c as u64 == cr8_from_tpr(
            r.1@.value()->Some_0.apic.ints.tpr,
        ),
{
    let handle = lock.acquire_read();
    let cell = handle.borrow();
    let tracked found = instance.borrow().observe(cell.clock.borrow());
    proof {
        if after is Some {
            instance.borrow().latest(
                after->Some_0.key(),
                cell.clock.borrow(),
                after.tracked_borrow(),
            );
        }
    }
    let r = match &cell.local {
        Some(l) => {
            let (_, c) = l.cached();
            proof {
                let tpr = view_of(Some(*l))->Some_0.apic.ints.tpr;
                assert(tpr >> 4u8 < 16u8) by (bit_vector);
            }
            Some(c as u8)
        },
        None => None,
    };
    handle.release_read();
    (r, Tracked(found))
}

/// Writes SetVpRegisters' `entries` to the registers that a stage B VP's APIC side holds, which
/// `lock` holds, with history `instance`, in one write hold, as `Local::set_registers` takes them,
/// on a VP whose physical addresses have `width` bits. It returns `None` for a slot that holds no
/// APIC side, which it leaves as it is, and otherwise whether the side took every entry, with
/// IA32_TSC_DEADLINE as the vLAPIC keeps it after the hold, and the history's entries for the side
/// that the hold found, whose activity is never a shutdown and whose events are tied and come
/// from sources that hv-spec permits at the VP, and for the one that it left: one write if the
/// side took them, and none if it didn't. The deadline comes with CR8, the TPR's class, as the VP
/// port keeps both (`Cached`).
///
/// The side checks only its own registers, so its caller keeps the call all or none, and
/// hv-spec's (`decode::vp::registers_call`):
/// - it checks the entries for the VP's record (hv-spec's `abi::value_valid`) before this write,
///   which takes the side's entries as soon as they all pass, and writes the record only once the
///   side took them;
/// - it refuses a call that names `InitialApicId` outside setup, as hv-spec's decoding does;
/// - `width` is the VP's physical-address width, from its CPUID table (hv-spec's
///   `abi::registers::physical_width`), not the host's.
///
/// The history's view holds the latched INIT and SIPI as events, which a write of the internal
/// activity state drops with the side's `init` and `sipi` fields (`spec::unlatched`), and one of
/// their register replaces with them (`spec::relatched`).
///
/// It also returns whether the side was dirty as the hold found it (`Local::dirty`), and marks the
/// side that it leaves with the VP port's `mark` (`history::LocalHistory::clean`), which then takes
/// that side's events and activity: the found side kept the mark (`history::keeps`) if it wasn't
/// dirty. It writes the side with the VP port's `seal` of it, which it unseals first, and seals the
/// side again once it marks it, as `read` does: a side that the hold found sealed kept the mark.
// Only ghost code reads `instance`, `mark` and `seal`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn write(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    entries: &[(u32, u128)],
    width: u64,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    Tracked(seal): Tracked<&mut LocalHistory::sealed>,
) -> (r: (Option<(bool, Cached, bool)>, Tracked<Entries>))
    requires
        lock.pred().inst == instance@.id(),
        width < 64,
        old(mark).instance_id() == instance@.id(),
        old(seal).instance_id() == instance@.id(),
    ensures
        r.1@.0.instance_id() == instance@.id(),
        r.1@.1.instance_id() == instance@.id(),
        final(mark).instance_id() == instance@.id(),
        final(seal).instance_id() == instance@.id(),
        r.0 is None <==> r.1@.0.value() is None,
        r.0 matches Some((true, _, _)) ==> r.1@.1.key() == r.1@.0.key() + 1,
        !(r.0 matches Some((true, _, _))) ==> r.1@.1 == r.1@.0,
        r.0 matches Some((_, d, _)) ==> d == cached(r.1@.1.value()->Some_0),
        r.0 matches Some((_, _, dirty)) ==> !dirty || old(seal).value() ==> keeps(
            old(mark).value(),
            r.1@.0.value()->Some_0,
        ),
        r.0 is Some ==> final(seal).value(),
        r.1@.1.value() matches Some(after) ==> {
            &&& !(after.activity is Shutdown)
            &&& final(mark).value() == marks(after)
        },
        r.1@.0.value() matches Some(found) ==> {
            &&& r.0->Some_0.0 == (written(found, width, entries@, entries@.len()) is Some)
            &&& r.0->Some_0.0 ==> r.1@.1.value() == written(found, width, entries@, entries@.len())
            &&& !(found.activity is Shutdown)
            &&& sourced(found.events, lock.pred().vp.partition)
            &&& forall|e: Event| #[trigger] found.events.contains(e) ==> !(e.source is Pic)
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
    let ghost start = view_of(Some(l))->Some_0;
    if !l.set_registers(entries, width) {
        let d = l.cached();
        proof {
            instance.borrow().clean(&mut clock, &mut *mark);
            instance.borrow().seal(&clock, &mut *seal);
        }
        l.dirty = false;
        handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
        return (Some((false, d, dirty)), Tracked((found, found)));
    }
    proof {
        proofs::lemma_entries_sourced(start, width, entries@, lock.pred().vp.partition);
    }
    let d = l.cached();
    proof {
        instance.borrow().unseal(&mut *seal);
    }
    let tracked after = instance.borrow().write(view_of(Some(l)), &mut clock, &*seal);
    proof {
        instance.borrow().clean(&mut clock, &mut *mark);
        instance.borrow().seal(&clock, &mut *seal);
    }
    l.dirty = false;
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (Some((true, d, dirty)), Tracked((found, after)))
}

} // verus!
