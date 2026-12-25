// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC timer's deadline as a stage B VP's run page reports it, in the root's TSC
//! (docs/abi.md, the run page's deadline and `armed`): what a dispatch writes there as it returns,
//! and when a run ends before an entry, as hv's own return, so that hvdrv re-arms its timer for the
//! VP at a deadline that moved earlier, or that it hasn't armed. And the clock that the timer
//! counts on in its one-shot and periodic modes, which follows the root's TSC (`Local::clock`).

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_hwspec::lapic::access::Apic;
#[cfg(verus_only)]
use hv_hwspec::lapic::local::error_allows;
#[cfg(verus_only)]
use hv_hwspec::lapic::timer::{count_due, due};
#[cfg(verus_only)]
use hv_spec::exit::time::scaled as spec_scaled;
#[cfg(verus_only)]
use hv_spec::exit::written_events;
use hv_spec::prim::VpRef;

#[cfg(verus_keep_ghost)]
use super::plan::spec::expires;
use super::{Local, LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{sourced, tied, view_of};
use crate::time::{reached_at, scaled, scaled_up};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// When a hold looks at a stage B VP's timer: the root's TSC (`tsc`), which the timer's clock
/// follows (`Local::clock`), and the partition's TSC offset (`offset`), whose sum is the VP's own
/// TSC (`Now::guest`), in which the timer's deadline is. And the floor between two interrupts of a
/// periodic count (`floor`), in cycles of the root's TSC: a guest starts such a count once, however
/// short its period, so the floor bounds what its interrupts cost the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Now {
    pub tsc: u64,
    pub offset: u64,
    pub floor: u64,
}

impl Now {
    /// The VP's TSC (`spec::guest_tsc`).
    pub open spec fn spec_guest(self) -> u64 {
        spec::guest_tsc(self.tsc, self.offset)
    }

    /// The VP's TSC, the root's plus the partition's offset, wrapping.
    #[verifier::when_used_as_spec(spec_guest)]
    pub fn guest(self) -> (tsc: u64)
        ensures
            tsc == self.spec_guest(),
    {
        self.tsc.wrapping_add(self.offset)
    }
}

/// The floor between two interrupts of a periodic count (`Now::floor`) on a root's TSC of `hz` Hz:
/// 0.2 ms, or 5 ms if `nested`, where hv itself runs under another hypervisor (`spec::floor_of`).
pub fn floor(hz: u64, nested: bool) -> (r: u64)
    ensures
        r == spec::floor_of(hz, nested),
{
    let (whole, rest) = if nested {
        (hz / 200, hz % 200)
    } else {
        (hz / 5_000, hz % 5_000)
    };
    if rest == 0 {
        whole
    } else {
        whole + 1
    }
}

/// On a clock that stands still, of rate 0, the timer of side `l` is never due in its one-shot and
/// periodic modes, so it raises no interrupt there (docs/abi.md): every count ends above 0
/// (hv-vlapic's `Counter::wf`), where the clock stays.
pub proof fn lemma_still(l: Local, tsc: u64)
    requires
        tied(l),
        l.rate == 0,
    ensures
        spec::clock_of(l.rate, tsc) == 0,
        !spec::count_due_at(view_of(Some(l))->Some_0, tsc),
{
    super::proofs::lemma_counted(l.count, l.vlapic@.1);
    assert(tsc as nat * l.rate as nat == 0) by (nonlinear_arith)
        requires
            l.rate == 0,
    ;
}

impl Local {
    /// Expires the timer of VP `vp`, whose APIC side this is, if it's due at `now`
    /// (`spec::due_at`), as hv-spec's `Step::Expire` does (`plan::spec::expires`): the vLAPIC takes
    /// the timer's vector, and what that adds to the IRR pends from the VP itself. It returns
    /// whether the timer was due, and leaves the side as it was if it wasn't. A count's next
    /// interrupt then waits for the floor (`spec::floor_exact`). An expiry is a write of its own,
    /// so the caller then writes the history.
    pub fn expire(&mut self, now: Now, Ghost(vp): Ghost<VpRef>) -> (expired: bool)
        requires
            tied(*old(self)),
            sourced(old(self).events@, vp.partition),
        ensures
            tied(*final(self)),
            sourced(final(self).events@, vp.partition),
            expired == spec::due_at(view_of(Some(*old(self)))->Some_0, now),
            !expired ==> view_of(Some(*final(self))) == view_of(Some(*old(self))),
            expired ==> expires(
                view_of(Some(*old(self)))->Some_0,
                vp,
                now,
                view_of(Some(*final(self)))->Some_0,
            ),
            expired ==> spec::floor_exact(view_of(Some(*final(self)))->Some_0, now),
            *final(self) == (Local {
                vlapic: final(self).vlapic,
                count: final(self).count,
                events: final(self).events,
                ..*old(self)
            }),
    {
        let ghost (first, start) = (*self, view_of(Some(*self))->Some_0);
        proof {
            super::proofs::lemma_counted(self.count, self.vlapic@.1);
        }
        let clock = self.clock(now.tsc);
        let expired = self.vlapic.expire(now.guest()) || {
            let held = scaled_up(now.tsc.saturating_add(now.floor), self.rate);
            self.vlapic.expire_count(&mut self.count, clock, held - clock)
        };
        if !expired {
            return false;
        }
        self.events = Ghost(written_events(self.events@, self.vlapic@.1, vp));
        proof {
            let after = view_of(Some(*self))->Some_0;
            // The vLAPIC's step at the expiry, as `Vlapic::expire` or `expire_count` gives it.
            let mid = choose|mid: Apic|
                #![trigger error_allows(first.vlapic@.1.ints.errors, mid, self.vlapic@.1)]
                spec::ends(start, now, mid, after) && error_allows(
                    first.vlapic@.1.ints.errors,
                    mid,
                    self.vlapic@.1,
                );
            assert(spec::ends(start, now, mid, after));
            super::proofs::lemma_counted(self.count, self.vlapic@.1);
            super::proofs::lemma_tied_view(first);
            super::proofs::lemma_written_sourced(start.events, after.apic, vp);
            super::proofs::lemma_written_latches(start.events, after.apic, vp);
            super::plan::proofs::lemma_expiry_tied(start, vp, now, after);
            super::proofs::lemma_tied_kept(first, *self);
            if self.rate == 0 {
                assert forall|tsc: u64| #[trigger]
                    spec::clock_of(after.rate, tsc) == 0 && !spec::count_due_at(after, tsc) by {
                    lemma_still(*self, tsc);
                }
            }
        }
        true
    }

    /// The run page's deadline for the side's timer at `now`, in the root's TSC (`spec::reports`):
    /// what's left of an armed TSC deadline (`reported`), or the TSC value at which the timer's
    /// clock reaches the end of its count, or the floor after its last interrupt if that's later
    /// (`Counter::next`). A clock that stands still never gets there (`lemma_still`), so hvdrv needs
    /// no timer for it.
    pub fn deadline(&self, now: Now) -> (r: u64)
        requires
            tied(*self),
        ensures
            spec::reports(view_of(Some(*self))->Some_0, now, r),
    {
        proof {
            super::proofs::lemma_counted(self.count, self.vlapic@.1);
        }
        let ghost v = view_of(Some(*self))->Some_0;
        let armed = self.vlapic.armed_deadline();
        if armed.is_some() {
            return reported(armed, now.tsc, now.offset);
        }
        assert(!due(v.apic, v.deadline, u64::MAX));
        match self.count.next(self.vlapic.registers()) {
            Some(_) if self.rate == 0 => {
                assert forall|tsc: u64| !#[trigger] spec::count_due_at(v, tsc) by {
                    lemma_still(*self, tsc);
                }
                0
            },
            Some(next) => if next <= self.clock(now.tsc) as u128 {
                1
            } else {
                assert(count_due(v.apic, v.count, next as nat));
                let first = reached_at(next, self.rate);
                assert forall|tsc: u64| #[trigger]
                    spec::count_due_at(v, tsc) == (next <= spec_scaled(
                        tsc as nat,
                        self.rate as nat,
                    )) by {
                    let t = spec_scaled(tsc as nat, self.rate as nat);
                    assert(spec::clock_of(v.rate, tsc) == t);
                    assert((count_due(v.apic, v.count, t) && v.held <= t) == (next <= t));
                }
                match first {
                    Some(first) => {
                        assert(!(first <= now.tsc));
                        first
                    },
                    None => u64::MAX,
                }
            },
            None => 0,
        }
    }

    /// The value of the timer's clock when the root's TSC is `tsc` (`spec::clock_of`).
    pub fn clock(&self, tsc: u64) -> (now: u64)
        ensures
            now as nat == spec::clock_of(self.rate, tsc),
    {
        scaled(tsc, self.rate)
    }
}

/// The run page's deadline for the vLAPIC's armed deadline `armed`, in the guest's TSC, when the
/// root's TSC is `tsc` and the partition's TSC offset `offset` (`spec::reported`).
pub fn reported(armed: Option<u64>, tsc: u64, offset: u64) -> (r: u64)
    ensures
        r == spec::reported(armed, tsc, offset),
{
    match armed {
        None => 0,
        Some(d) => {
            let guest = tsc.wrapping_add(offset);
            if d <= guest {
                1
            } else {
                tsc.saturating_add(d - guest)
            }
        },
    }
}

/// Whether a run ends before an entry, as hv's own return, so that hvdrv re-arms its timer for the
/// VP: the deadline that the run page would report, `reported`, is set, and hvdrv's timer, armed at
/// `armed`, isn't armed, or is armed later (`spec::rearms`). The return doesn't repeat for one
/// deadline, since the deadline reported doesn't move with the root's TSC, so once hvdrv arms its
/// timer there, this no longer holds: within the TSC's reach, it's the guest's deadline less the
/// partition's offset, or the value at which the timer's clock gets to a count's end; beyond it,
/// both are `u64::MAX`. A periodic count's deadline does move on, to its next end, once it has passed
/// and a dispatch expires the timer. So this holds again for each end, before the entry with its
/// interrupt, unless hvdrv has armed its timer for the next one by then (docs/hvdrv.md, "VPs and the
/// run loop").
pub fn rearms(reported: u64, armed: u64) -> (r: bool)
    ensures
        r == spec::rearms(reported, armed),
{
    reported != 0 && (armed == 0 || reported < armed)
}

/// The run page's deadline for the timer of the APIC side that `lock` holds at `now`
/// (`Local::deadline`), read in one hold of the lock, or 0 for a slot that holds no APIC side.
pub fn deadline(lock: &RwLock<LocalCell, LocalPred>, now: Now) -> u64 {
    let handle = lock.acquire_read();
    let r = match &handle.borrow().local {
        Some(l) => l.deadline(now),
        None => 0,
    };
    handle.release_read();
    r
}

} // verus!
