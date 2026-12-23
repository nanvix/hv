// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The count of the timer's one-shot and periodic modes, verified against hv-hwspec's
//! `lapic::timer::Count`: the initial-count and divide configuration registers, and when a running
//! count ends. It counts on the timer's clock, whose value the caller gives with each access, and
//! holds the end in that clock's ticks, so nothing drifts, however long it runs. The clock may go
//! back between two accesses, as a TSC may between two CPUs: the count then reads at most its
//! initial count.

use hv_hwspec::lapic::access::Apic;
use vstd::prelude::*;

use crate::registers::Registers;
use crate::regs::Reg;

#[cfg(verus_only)]
use hv_hwspec::lapic::timer::{
    after_ends, count_after_allows, count_due, count_power_up, count_read_allows,
    count_write_allows, counts_from, counts_left, divide_value, proofs::lemma_counts_from,
    settled, timer_mode,
};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::TICKS_MAX;

verus! {

/// The count. Its view is hv-hwspec's `lapic::timer::Count`.
#[derive(Clone, Copy)]
pub struct Counter {
    initial: u32,
    dcr: u32,
    /// The clock value at which the running count ends, or `None` while the timer is stopped. It
    /// can lie beyond the clock's 64 bits.
    end: Option<u128>,
}

/// What the LVT timer entry says of the count: in which mode it runs, and whether its interrupt is
/// masked. A write to a register other than the timer's can change it: the caller takes this
/// before the write, for `Counter::follow` after it.
#[derive(Clone, Copy)]
pub struct Entry {
    mode: u64,
    masked: bool,
}

/// By what DCR value `dcr` divides the timer's clock, from its bits 3, 1, and 0.
fn divisor(dcr: u32) -> (r: u64)
    ensures
        r == divide_value(dcr),
        1 <= r <= 128,
{
    proof {
        lemma_divisor(dcr);
    }
    let v = ((dcr >> 1u32) & 4 | dcr & 3) as u64;
    if v == 7 {
        1
    } else {
        2u64 << v
    }
}

impl Entry {
    /// The LVT timer entry of `regs`.
    pub fn of(regs: &Registers) -> (r: Self)
        ensures
            r.describes(regs@),
    {
        Entry { mode: regs.timer_mode(), masked: regs.timer_masked() }
    }

    /// Whether the entry selects one of the two modes that count.
    fn counts(&self) -> bool
        returns
            self.mode < 2,
    {
        self.mode < 2
    }
}

impl Counter {
    /// The count after power-up, reset, or INIT, and after a change to or from the globally
    /// disabled state: stopped, with both registers 0.
    pub fn power_up() -> (r: Self)
        ensures
            r@ == count_power_up(),
            forall|a: Apic| r.wf(a),
    {
        Counter { initial: 0, dcr: 0, end: None }
    }

    /// The current count at clock value `now`, at most the initial count.
    #[allow(clippy::manual_div_ceil, reason = "Verus has no specification for u128::div_ceil")]
    fn current(&self, now: u64) -> (r: u32)
        requires
            self.end matches Some(end) ==> end <= TICKS_MAX && self.initial != 0,
        ensures
            r == counts_left(self@, now as nat),
    {
        match self.end {
            None => 0,
            Some(end) => {
                let now = now as u128;
                if end <= now {
                    return 1;
                }
                let divide = divisor(self.dcr) as u128;
                let left = (end - now + (divide - 1)) / divide;
                if left <= self.initial as u128 {
                    left as u32
                } else {
                    self.initial
                }
            },
        }
    }

    /// What the count's ends up to clock value `now` leave of it, in the periodic mode if
    /// `periodic`, and otherwise in the one-shot mode (`after_ends`).
    fn over(&self, periodic: bool, now: u64) -> (r: Self)
        requires
            self.end matches Some(end) && end <= now,
            self.initial != 0,
        ensures
            forall|a: Apic|
                (timer_mode(a) == 1) == periodic ==> r@ == #[trigger] after_ends(
                    a,
                    self@,
                    now as nat,
                ),
            r.initial == self.initial,
            r.end is Some ==> periodic,
            r.end matches Some(end) ==> end <= TICKS_MAX,
    {
        let end = match self.end {
            Some(end) if periodic => {
                let divide = divisor(self.dcr);
                proof {
                    lemma_period_fits(self.initial, divide);
                }
                let period = self.initial as u64 * divide;
                let past = (now - end as u64) % period;
                Some(now as u128 + (period - past) as u128)
            },
            _ => None,
        };
        Counter { initial: self.initial, dcr: self.dcr, end }
    }

    /// The count as an access at clock value `now` finds it (`settled`): the ends of a count whose
    /// entry is masked have taken effect.
    fn settle(&self, entry: Entry, Ghost(a): Ghost<Apic>, now: u64) -> (r: Self)
        requires
            entry.describes(a),
            self.wf(a),
        ensures
            r@ == settled(a, self@, now as nat),
            r.wf(a),
    {
        match self.end {
            Some(end) if entry.masked && end <= now as u128 => self.over(entry.mode == 1, now),
            _ => *self,
        }
    }

    /// Reads one of the timer's registers at clock value `now`. Both counts read 0 in the modes
    /// that don't count.
    pub fn read(&self, regs: &Registers, r: Reg, now: u64) -> (v: u32)
        requires
            self.wf(regs@),
            r is InitialCount || r is CurrentCount || r is Dcr,
        ensures
            count_read_allows(regs@, self@, r@, now as nat, v as u64),
            timer_mode(regs@) >= 2 && !(r is Dcr) ==> v == 0,
    {
        match r {
            Reg::Dcr => self.dcr,
            Reg::InitialCount => self.initial,
            _ => self.settle(Entry::of(regs), Ghost(regs@), now).current(now),
        }
    }

    /// Writes `value`, without reserved bits, to the initial count or the DCR at clock value `now`
    /// (`Effect::Timer`). A count starts with a whole first step, and goes on with one after a DCR
    /// write. The modes that don't count ignore a write to the initial count.
    pub fn write(&mut self, regs: &Registers, r: Reg, value: u32, now: u64)
        requires
            old(self).wf(regs@),
            r is InitialCount || r is Dcr,
        ensures
            count_write_allows(regs@, old(self)@, r@, now as nat, value, final(self)@),
            final(self).wf(regs@),
    {
        let entry = Entry::of(regs);
        let s = self.settle(entry, Ghost(regs@), now);
        match r {
            Reg::InitialCount => {
                if entry.counts() {
                    self.initial = value;
                    self.dcr = s.dcr;
                    self.end = from(value, Ghost(value), s.dcr, now);
                }
            },
            _ => {
                self.initial = s.initial;
                self.dcr = value;
                self.end = match s.end {
                    Some(end) if end <= now as u128 => Some(end),
                    _ => from(s.current(now), Ghost(s.initial), value, now),
                };
            },
        }
    }

    /// Follows a write at clock value `now` to a register other than the timer's, which found the
    /// LVT timer entry as `entry` and left the registers as `regs`: a change to or from the modes
    /// that count stops the count, and clears the initial count.
    pub fn follow(&mut self, entry: Entry, Ghost(pre): Ghost<Apic>, regs: &Registers, now: u64)
        requires
            entry.describes(pre),
            old(self).wf(pre),
        ensures
            count_after_allows(pre, regs@, old(self)@, now as nat, final(self)@),
            final(self).wf(regs@),
    {
        let s = self.settle(entry, Ghost(pre), now);
        if entry.counts() == Entry::of(regs).counts() {
            *self = s;
        } else {
            *self = Counter { initial: 0, dcr: s.dcr, end: None };
        }
    }

    /// The clock value from which the interrupt of an end is due, if one is or will be.
    pub fn next(&self, regs: &Registers) -> (r: Option<u128>)
        requires
            self.wf(regs@),
        ensures
            r matches Some(next) ==> forall|now: nat|
                next <= now <==> #[trigger] count_due(regs@, self@, now),
            r is None ==> forall|now: nat| !#[trigger] count_due(regs@, self@, now),
    {
        if regs.timer_masked() {
            None
        } else {
            self.end
        }
    }
}

/// Where a count with `n` counts to go, of `initial`, ends if it starts at clock value `now` with
/// divide configuration `dcr`: nowhere for none, and otherwise after `n` whole steps.
fn from(n: u32, Ghost(initial): Ghost<u32>, dcr: u32, now: u64) -> (r: Option<u128>)
    requires
        n <= initial,
    ensures
        counts_from(Counter { initial, dcr, end: r }@, now as nat, n as nat),
        r is Some <==> n != 0,
        r matches Some(end) ==> end <= TICKS_MAX,
{
    if n == 0 {
        return None;
    }
    let divide = divisor(dcr);
    proof {
        lemma_period_fits(n, divide);
    }
    let end = Some(now as u128 + (n as u64 * divide) as u128);
    proof {
        lemma_counts_from(Counter { initial, dcr, end }@, now as nat, n as nat);
    }
    end
}

} // verus!
