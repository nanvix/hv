// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the local APIC timer: its TSC-deadline mode, and the count of its one-shot and
//! periodic modes, which starts at the value written, steps down by one per divide value, stops in
//! one-shot mode, and is loaded again in periodic mode, as the manuals say in words. They also show
//! what every count keeps from power-up on, that an unmask brings no interrupt back, and that a
//! masked count may be settled at any time.

use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_mod_adds, lemma_mod_bound,
    lemma_mod_multiples_basic,
};
use vstd::prelude::*;

use crate::lapic::access::{Apic, LVT_MASK, lvt_index};
use crate::lapic::regs::{Lvt, Reg};
use crate::lapic::{lapic_wf, receive_fixed};

use super::*;

verus! {

/// In TSC-deadline mode, IA32_TSC_DEADLINE reads back what was last written.
pub proof fn lemma_deadline_reads_back(a: Apic, pre: u64, value: u64, post: u64)
    requires
        timer_mode(a) == 2,
        deadline_write_allows(a, pre, value, post),
    ensures
        deadline_read_allows(a, post, value),
{
}

/// An unmasked expiry disarms the timer, so it isn't due again until software arms it.
pub proof fn lemma_expiry_disarms(pre: Apic, deadline: u64, post: Apic, after: u64, tsc: u64)
    requires
        pre.lvt[lvt_index(Lvt::Timer)] & LVT_MASK == 0,
        expire_allows(pre, deadline, post, after),
    ensures
        !due(post, after, tsc),
{
}

/// `ticks` ticks are `n` steps of `divide` ticks, rounded up, exactly if they're more than `n - 1`
/// steps and at most `n`.
pub proof fn lemma_steps(ticks: int, divide: int, n: int)
    requires
        divide > 0,
    ensures
        (ticks + divide - 1) / divide == n <==> (n - 1) * divide < ticks <= n * divide,
{
    let x = ticks + divide - 1;
    let q = x / divide;
    lemma_fundamental_div_mod(x, divide);
    lemma_mod_bound(x, divide);
    assert(divide * q == q * divide) by (nonlinear_arith);
    assert((q - 1) * divide == q * divide - divide) by (nonlinear_arith);
    assert((n - 1) * divide == n * divide - divide) by (nonlinear_arith);
    if (n - 1) * divide < ticks <= n * divide {
        lemma_fundamental_div_mod_converse(x, divide, n, x - n * divide);
    }
}

/// The count that a write at clock value `now` starts with `n` counts to go ends after more than
/// `n - 1` of the divide value's worth of ticks, and at most `n`; hv starts it with a whole first
/// step, `n` in all.
pub proof fn lemma_counts_from(c: Count, now: nat, n: nat)
    requires
        n > 0,
    ensures
        counts_from(c, now, n) <==> (c.end matches Some(end) && now + (n - 1) * divide_value(c.dcr)
            < end <= now + n * divide_value(c.dcr)),
        c.end == Some(now + n * divide_value(c.dcr)) ==> counts_from(c, now, n),
{
    let divide = divide_value(c.dcr) as int;
    assert((n - 1) * divide >= 0) by (nonlinear_arith)
        requires
            n > 0,
            divide > 0,
    ;
    assert((n - 1) * divide < n * divide) by (nonlinear_arith)
        requires
            divide > 0,
    ;
    if let Some(end) = c.end {
        lemma_steps(end - now, divide, n as int);
    }
}

/// A nonzero write to the initial count, in the one-shot and periodic modes, starts the count: both
/// registers read the value written, and no interrupt is due yet.
pub proof fn lemma_count_starts(a: Apic, pre: Count, now: nat, value: u32, post: Count)
    requires
        timer_mode(a) < 2,
        value != 0,
        count_write_allows(a, pre, Reg::InitialCount, now, value, post),
    ensures
        post.end is Some,
        !count_due(a, post, now),
        count_read_allows(a, post, Reg::InitialCount, now, value as u64),
        forall|v: u64| count_read_allows(a, post, Reg::CurrentCount, now, v) <==> v == value,
{
}

/// A running count is above 0, so the current count is 0 exactly while the timer is stopped.
pub proof fn lemma_zero_is_stopped(c: Count, now: nat)
    ensures
        current_count(c, now) == 0 <==> c.end is None,
{
    if let Some(end) = c.end {
        if now < end {
            lemma_steps(end - now, divide_value(c.dcr) as int, 0);
        }
    }
}

/// A write of 0 stops the count: both registers read 0 from then on, and no interrupt is ever due.
pub proof fn lemma_count_stops(a: Apic, pre: Count, now: nat, later: nat, post: Count)
    requires
        timer_mode(a) < 2,
        count_write_allows(a, pre, Reg::InitialCount, now, 0, post),
    ensures
        forall|v: u64| count_read_allows(a, post, Reg::InitialCount, later, v) <==> v == 0,
        forall|v: u64| count_read_allows(a, post, Reg::CurrentCount, later, v) <==> v == 0,
        !count_due(a, post, later),
{
    lemma_zero_is_stopped(post, now);
}

/// A running count steps down by one each time the clock ticks as often as the divide value says,
/// until its last step.
pub proof fn lemma_counts_down(c: Count, now: nat)
    requires
        current_count(c, now) > 1,
    ensures
        current_count(c, now + divide_value(c.dcr)) == current_count(c, now) - 1,
{
    let divide = divide_value(c.dcr) as int;
    let n = current_count(c, now) as int;
    let ticks = c.end->0 - now;
    lemma_steps(ticks, divide, n);
    assert((n - 1) * divide == n * divide - divide) by (nonlinear_arith);
    assert((n - 1 - 1) * divide == n * divide - 2 * divide) by (nonlinear_arith);
    assert((n - 1) * divide >= divide) by (nonlinear_arith)
        requires
            n > 1,
            divide > 0,
    ;
    lemma_steps(ticks - divide, divide, n - 1);
}

/// In one-shot mode, a count that has ended stays at 0, and no other interrupt is due, until
/// software writes the initial count.
pub proof fn lemma_one_shot_stops(a: Apic, c: Count, now: nat, later: nat)
    requires
        timer_mode(a) == 0,
    ensures
        current_count(after_ends(a, c, now), later) == 0,
        !count_due(a, after_ends(a, c, now), later),
{
}

/// A nonzero initial count gives a period above 0.
pub proof fn lemma_period(c: Count)
    requires
        c.initial != 0,
    ensures
        0 < c.initial * divide_value(c.dcr),
{
    assert(0 < c.initial * divide_value(c.dcr)) by (nonlinear_arith)
        requires
            0 < c.initial,
            0 < divide_value(c.dcr),
    ;
}

/// In periodic mode, a count that reaches 0 is loaded from the initial count at once, and ends
/// again one period later.
pub proof fn lemma_periodic_reloads(a: Apic, c: Count)
    requires
        timer_mode(a) == 1,
        c.initial != 0,
        c.end is Some,
    ensures
        ({
            let (end, after) = (c.end->0, after_ends(a, c, c.end->0));
            &&& after.end == Some(end + c.initial as nat * divide_value(c.dcr))
            &&& current_count(after, end) == c.initial
        }),
{
    lemma_period(c);
    lemma_mod_multiples_basic(0, c.initial * divide_value(c.dcr));
    lemma_counts_from(after_ends(a, c, c.end->0), c.end->0, c.initial as nat);
}

/// In periodic mode, the end that `after_ends` gives is the first one after `now` among those that
/// come once per period.
pub proof fn lemma_next_end(a: Apic, c: Count, now: nat)
    requires
        timer_mode(a) == 1,
        c.initial != 0,
        c.end matches Some(end) && end <= now,
    ensures
        ({
            let period = c.initial * divide_value(c.dcr);
            after_ends(a, c, now).end matches Some(next) && {
                &&& now < next <= now + period
                &&& (next - c.end->0) % period == 0
            }
        }),
{
    let period = c.initial * divide_value(c.dcr);
    let ticks = now - c.end->0;
    let q = ticks / period;
    lemma_period(c);
    lemma_fundamental_div_mod(ticks, period);
    lemma_mod_bound(ticks, period);
    assert((q + 1) * period == period * q + period) by (nonlinear_arith);
    lemma_mod_multiples_basic(q + 1, period);
}

/// In periodic mode, the ends up to `second` leave the same whether those up to `first` took effect
/// before or not.
pub proof fn lemma_ends_twice(a: Apic, c: Count, first: nat, second: nat)
    requires
        timer_mode(a) == 1,
        c.initial != 0,
        c.end matches Some(end) && end <= first,
        first <= second,
    ensures
        ({
            let once = after_ends(a, c, first);
            after_ends(a, c, second) == if once.end->0 <= second {
                after_ends(a, once, second)
            } else {
                once
            }
        }),
{
    let (end, period) = (c.end->0 as int, c.initial * divide_value(c.dcr));
    let next = after_ends(a, c, first).end->0 as int;
    lemma_period(c);
    lemma_next_end(a, c, first);
    if next <= second {
        lemma_mod_bound(second - next, period);
        lemma_mod_adds(next - end, second - next, period);
    } else {
        let (q, r) = ((first - end) / period, (first - end) % period);
        lemma_fundamental_div_mod(first - end, period);
        lemma_mod_bound(first - end, period);
        assert(q * period == period * q) by (nonlinear_arith);
        lemma_fundamental_div_mod_converse(second - end, period, q, r + second - first);
    }
}

/// A masked count may be settled at any time: an access finds the same count whether an earlier one
/// settled it or not. So hv needn't follow the ends of a masked count.
pub proof fn lemma_settled_later(a: Apic, c: Count, first: nat, second: nat)
    requires
        c.end is Some ==> c.initial != 0,
        first <= second,
    ensures
        settled(a, settled(a, c, first), second) == settled(a, c, second),
{
    if timer_mode(a) == 1 && c.end is Some && c.end->0 <= first {
        lemma_ends_twice(a, c, first, second);
        lemma_next_end(a, c, first);
    }
}

/// An unmask brings no interrupt back: after a write that finds the entry masked, none is due,
/// however many ends have come (§13.5.1).
pub proof fn lemma_unmask_raises_nothing(pre: Apic, post: Apic, c: Count, now: nat, after: Count)
    requires
        pre.lvt[lvt_index(Lvt::Timer)] & LVT_MASK != 0,
        c.end is Some ==> c.initial != 0,
        count_after_allows(pre, post, c, now, after),
    ensures
        !count_due(post, after, now),
{
    if timer_mode(pre) == 1 && c.end is Some && c.end->0 <= now {
        lemma_next_end(pre, c, now);
    }
}

/// Two expiries in periodic mode, with nothing between them, leave what one at the later clock
/// value leaves. So an expiry that comes late, after several ends, loses no interrupt while the
/// processor takes none: the IRR would hold one for all of them (§13.8.4). A processor that's ready
/// takes one for each end, and loses all but one to a late expiry.
pub proof fn lemma_expiries_collapse(
    pre: Apic,
    c: Count,
    first: nat,
    mid: Apic,
    between: Count,
    second: nat,
    post: Apic,
    after: Count,
)
    requires
        lapic_wf(pre.ints),
        timer_mode(pre) == 1,
        c.initial != 0,
        count_expire_allows(pre, c, first, mid, between),
        count_expire_allows(mid, between, second, post, after),
    ensures
        count_expire_allows(pre, c, second, post, after),
{
    let vector = (pre.lvt[lvt_index(Lvt::Timer)] & 0xff) as u8;
    let errors = pre.ints.errors;
    assert((errors | 0x40) | 0x40 == errors | 0x40) by (bit_vector);
    assert(pre.ints.irr.update(vector as int, true).update(vector as int, true)
        =~= pre.ints.irr.update(vector as int, true));
    assert(pre.ints.tmr.update(vector as int, false).update(vector as int, false)
        =~= pre.ints.tmr.update(vector as int, false));
    assert(receive_fixed(pre.ints, post.ints, vector, false));
    lemma_next_end(pre, c, first);
    lemma_ends_twice(pre, c, first, second);
}

/// What every count that the model gives keeps at clock value `now`, from power-up on and as long
/// as the clock doesn't go back: it runs only in the one-shot and periodic modes, from an initial
/// count above 0, and has at most that many counts to go.
pub open spec fn count_ok(a: Apic, c: Count, now: nat) -> bool {
    c.end matches Some(end) ==> {
        &&& timer_mode(a) < 2
        &&& c.initial != 0
        &&& end <= now + c.initial * divide_value(c.dcr)
    }
}

/// So a read of the current count in the one-shot and periodic modes returns `current_count`: only
/// a clock that went back meets the bound of `counts_left`.
pub proof fn lemma_ok_reads(a: Apic, c: Count, now: nat, later: nat)
    requires
        count_ok(a, c, now),
        now <= later,
    ensures
        count_ok(a, settled(a, c, later), later),
        counts_left(settled(a, c, later), later) == current_count(settled(a, c, later), later),
{
    let s = settled(a, c, later);
    if c.end is Some {
        lemma_period(c);
        if timer_mode(a) == 1 && c.end->0 <= later {
            lemma_next_end(a, c, later);
        }
    }
    if s.end is Some && later < s.end->0 {
        let (ticks, divide) = (s.end->0 - later, divide_value(c.dcr) as int);
        let q = (ticks + divide - 1) / divide;
        lemma_steps(ticks, divide, q);
        assert(q <= c.initial) by (nonlinear_arith)
            requires
                0 < divide,
                (q - 1) * divide < ticks,
                ticks <= c.initial * divide,
        ;
    }
}

/// A write to one of the timer's registers keeps `count_ok`.
pub proof fn lemma_ok_write(a: Apic, pre: Count, r: Reg, now: nat, value: u32, post: Count)
    requires
        count_ok(a, pre, now),
        count_write_allows(a, pre, r, now, value, post),
    ensures
        count_ok(a, post, now),
{
    let s = settled(a, pre, now);
    let n = counts_left(s, now);
    lemma_ok_reads(a, pre, now, now);
    lemma_zero_is_stopped(s, now);
    lemma_zero_is_stopped(post, now);
    if post.end is Some {
        if r == Reg::InitialCount && timer_mode(a) < 2 {
            lemma_counts_from(post, now, value as nat);
        }
        if r == Reg::Dcr {
            lemma_period(post);
            if !count_due(a, s, now) {
                lemma_counts_from(post, now, n);
                assert(n * divide_value(value) <= s.initial * divide_value(value))
                    by (nonlinear_arith)
                    requires
                        n <= s.initial,
                ;
            }
        }
    }
}

/// So does a write to any other register, and an expiry.
pub proof fn lemma_ok_after(pre: Apic, post: Apic, c: Count, now: nat, after: Count)
    requires
        count_ok(pre, c, now),
        count_after_allows(pre, post, c, now, after) || count_expire_allows(
            pre,
            c,
            now,
            post,
            after,
        ),
    ensures
        count_ok(post, after, now),
{
    lemma_ok_reads(pre, c, now, now);
    if timer_mode(pre) == 1 && count_due(pre, c, now) {
        lemma_next_end(pre, c, now);
    }
}

} // verus!
