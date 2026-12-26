// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local APIC timer (SDM Vol. 3A §13.5.4, §13.5.4.1, Table 13-2, and Figures 13-8, 13-10, and
//! 13-11), on a processor that supports TSC-deadline mode (CPUID.01H:ECX[24] = 1), and the timer
//! modes that the LVT timer entry selects.
//!
//! - In TSC-deadline mode, the IA32_TSC_DEADLINE MSR arms and disarms the timer, which expires
//!   once the TSC reaches the deadline. Power-up, reset, and INIT leave the deadline 0: INIT keeps
//!   the MSR (Table 12-1), but resets the entry, and so takes the timer out of the mode.
//! - In the one-shot and periodic modes, a write to the initial-count register starts a count that
//!   the timer's clock, divided by the divide configuration register's value, takes down to 0
//!   (`Count`; also APM Vol. 2 §16.4.1 and Tables 16-2 and 16-3). The clock's value is an input:
//!   the manuals name different clocks for it, and it may stop in deep C-states, so the model says
//!   nothing of its rate, nor of how it relates to the TSC. A processor without TSC-deadline mode,
//!   as the APM has it, reserves the entry's bit 18, and bit 17 alone selects the mode (§13.5.4.1),
//!   so these clauses hold there too.
//!
//! Left out: the spurious interrupts that, the SDM warns, races may deliver after software disarms
//! the timer or postpones its deadline.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::lapic::access::{Apic, LVT_MASK, lvt_index};
#[cfg(verus_only)]
use crate::lapic::receive_fixed;
#[cfg(verus_only)]
use crate::lapic::regs::{Lvt, Reg};
#[cfg(verus_only)]
use crate::msr::ApicMode;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The LVT timer entry's timer mode, bits 18:17 (Table 13-2): 00b one-shot, 01b periodic, 10b
/// TSC-deadline, and 11b reserved.
pub open spec fn timer_mode(a: Apic) -> u64 {
    bits(a.lvt[lvt_index(Lvt::Timer)] as u64, 18, 17)
}

/// Whether RDMSR of IA32_TSC_DEADLINE (6E0H) may read `value` when the deadline is `deadline`:
/// the deadline in TSC-deadline mode, and 0 in the one-shot and periodic modes. The SDM doesn't
/// say what the reserved mode reads.
pub open spec fn deadline_read_allows(a: Apic, deadline: u64, value: u64) -> bool {
    if timer_mode(a) == 2 {
        value == deadline
    } else if timer_mode(a) < 2 {
        value == 0
    } else {
        true
    }
}

/// Whether WRMSR of `value` to IA32_TSC_DEADLINE may change the deadline from `pre` to `post`: in
/// TSC-deadline mode, the deadline becomes `value`, which arms the timer, or disarms it if 0; the
/// one-shot and periodic modes ignore the write. The SDM doesn't say what the reserved mode does.
pub open spec fn deadline_write_allows(a: Apic, pre: u64, value: u64, post: u64) -> bool {
    if timer_mode(a) == 2 {
        post == value
    } else if timer_mode(a) < 2 {
        post == pre
    } else {
        true
    }
}

/// The deadline after a change of the registers from `pre` to `post`, such as a write to the LVT
/// timer entry or an INIT, from `deadline`: a change of timer mode disarms the timer.
pub open spec fn deadline_after(pre: Apic, post: Apic, deadline: u64) -> u64 {
    if timer_mode(pre) != timer_mode(post) {
        0
    } else {
        deadline
    }
}

/// Whether the timer expires at TSC value `tsc`: it's armed in TSC-deadline mode, and `tsc` has
/// reached the deadline. Both are 64-bit unsigned integers.
pub open spec fn due(a: Apic, deadline: u64, tsc: u64) -> bool {
    timer_mode(a) == 2 && deadline != 0 && tsc >= deadline
}

/// Whether the timer's expiry may take the APIC from `pre` to `post` and the deadline from
/// `deadline` to `after`: the timer disarms itself, clearing the deadline, and the APIC takes the
/// LVT timer entry's vector as an edge-triggered fixed interrupt (`lapic::receive_fixed`). A
/// masked entry delivers nothing, and the SDM doesn't say whether the timer then disarms.
pub open spec fn expire_allows(pre: Apic, deadline: u64, post: Apic, after: u64) -> bool {
    let entry = pre.lvt[lvt_index(Lvt::Timer)];
    if entry & LVT_MASK != 0 {
        post == pre && (after == 0 || after == deadline)
    } else {
        &&& after == 0
        &&& receive_fixed(pre.ints, post.ints, (entry & 0xff) as u8, false)
        &&& post == Apic { ints: post.ints, ..pre }
    }
}

/// The count of the one-shot and periodic modes (Figures 13-10 and 13-11).
pub struct Count {
    /// The initial-count register.
    pub initial: u32,
    /// The divide configuration register (DCR).
    pub dcr: u32,
    /// The value of the timer's clock at which the running count reaches 0, or `None` while the
    /// timer is stopped, its current count 0.
    pub end: Option<nat>,
}

/// The count after power-up, reset, or INIT, which stop the timer: the initial count, the current
/// count, and the DCR are 0 (§13.4.7.1, §13.4.7.3, §13.12.5.1; APM Table 16-2).
pub open spec fn count_power_up() -> Count {
    Count { initial: 0, dcr: 0, end: None }
}

/// By what DCR value `dcr` divides the timer's clock, from its bits 3, 1, and 0 (Figure 13-10;
/// APM Table 16-3).
pub open spec fn divide_value(dcr: u32) -> nat {
    let v = bits(dcr as u64, 3, 3) << 2u64 | bits(dcr as u64, 1, 0);
    match v {
        0 => 2,
        1 => 4,
        2 => 8,
        3 => 16,
        4 => 32,
        5 => 64,
        6 => 128,
        _ => 1,
    }
}

/// The current count at clock value `now` (§13.5.4; APM §16.4.1): it steps down each time the clock
/// ticks as often as the divide value says. It holds 1 through its last step, and still while the
/// interrupt of its end is due (`count_due`): it reaches 0, or is loaded again, as the timer raises
/// it.
pub open spec fn current_count(c: Count, now: nat) -> nat {
    let divide = divide_value(c.dcr);
    match c.end {
        Some(end) => if now < end {
            (end - now + divide - 1) as nat / divide
        } else {
            1
        },
        None => 0,
    }
}

/// What the current-count register holds at clock value `now`: the current count, and at most the
/// initial count that it counts down from, also where the clock went back.
pub open spec fn counts_left(c: Count, now: nat) -> nat {
    let n = current_count(c, now);
    if n <= c.initial {
        n
    } else {
        c.initial as nat
    }
}

/// Whether the count that a write at clock value `now` leaves has `n` counts to go: the timer is
/// stopped for none, and otherwise it runs, from `n` down. The manuals don't say where in its cycle
/// the divider then stands, so the first step may come early.
pub open spec fn counts_from(c: Count, now: nat, n: nat) -> bool {
    &&& current_count(c, now) == n
    &&& c.end matches Some(end) ==> now < end
}

/// What the ends up to clock value `now` leave of a count that has ended (§13.5.4; APM §16.4.1):
/// - In one-shot mode, the timer stops, its current count 0 until software writes the initial
///   count.
/// - In periodic mode, the current count takes the initial count as it reaches 0, and counts down
///   again. So the count ends once per period, the initial count times the divide value, and its
///   next end is the first one after `now`.
pub open spec fn after_ends(a: Apic, c: Count, now: nat) -> Count {
    let period = c.initial * divide_value(c.dcr);
    let next = now + period - (now - c.end->0) % period;
    Count {
        end: if timer_mode(a) == 1 {
            Some(next as nat)
        } else {
            None
        },
        ..c
    }
}

/// Whether the interrupt of an end is due at clock value `now`: the count has ended, and the entry
/// isn't masked. The timer may raise it at any such value (`count_expire_allows`): the model
/// doesn't bound how late. So a write may come first: the interrupt then comes with the entry's new
/// vector and in its new mode, and a write that stops the count, starts it anew, or masks the entry
/// drops it.
pub open spec fn count_due(a: Apic, c: Count, now: nat) -> bool {
    &&& timer_mode(a) < 2
    &&& a.lvt[lvt_index(Lvt::Timer)] & LVT_MASK == 0
    &&& c.end matches Some(end) && end <= now
}

/// The count as an access at clock value `now` finds it. While the entry is masked, the ends up to
/// then have taken effect: the mask inhibits their interrupts (§13.5.1; APM §16.4), so nothing of
/// them comes late, and an unmask doesn't bring one back.
pub open spec fn settled(a: Apic, c: Count, now: nat) -> Count {
    let masked = a.lvt[lvt_index(Lvt::Timer)] & LVT_MASK != 0;
    if timer_mode(a) < 2 && masked && c.end is Some && c.end->0 <= now {
        after_ends(a, c, now)
    } else {
        c
    }
}

/// Whether a read of timer register `r` at clock value `now` may return `value`:
/// - The DCR reads as last written (Table 13-1; APM Figure 16-11).
/// - The initial count does too in the one-shot and periodic modes (§13.5.4; APM Figure 16-10). The
///   SDM doesn't say what it reads in the others.
/// - The current count reads as `counts_left` says in the one-shot and periodic modes, and 0 in
///   TSC-deadline mode (§13.5.4.1). The SDM doesn't say what it reads in the reserved mode.
pub open spec fn count_read_allows(a: Apic, c: Count, r: Reg, now: nat, value: u64) -> bool {
    match r {
        Reg::Dcr => value == c.dcr as u64,
        Reg::InitialCount => timer_mode(a) < 2 ==> value == c.initial as u64,
        Reg::CurrentCount => if timer_mode(a) < 2 {
            value as nat == counts_left(settled(a, c, now), now)
        } else {
            timer_mode(a) == 2 ==> value == 0
        },
        _ => false,
    }
}

/// Whether a write of `value`, without reserved bits, to timer register `r` at clock value `now`
/// (`access::Effect::Timer`) may take the count from `pre` to `post`:
/// - The initial count, in the one-shot and periodic modes (§13.5.4; APM §16.4.1): the register
///   keeps `value`, which the current count takes too, and the count-down begins, anew if one runs.
///   A write of 0 stops the timer. TSC-deadline mode ignores the write (§13.5.4.1). The SDM doesn't
///   say what the register holds after one in the reserved mode, which runs no count.
/// - The DCR: the register keeps `value`. The manuals don't say what becomes of a running count;
///   the model has it go on from where it stands, at the new rate, and one whose end's interrupt is
///   due keep that end.
///
/// A write raises no interrupt, not even one that leaves the current count 0: the timer raises its
/// interrupt when it counts down to 0 (§13.5.4; APM §16.4.1).
pub open spec fn count_write_allows(
    a: Apic,
    pre: Count,
    r: Reg,
    now: nat,
    value: u32,
    post: Count,
) -> bool {
    let pre = settled(a, pre, now);
    match r {
        Reg::InitialCount => if timer_mode(a) < 2 {
            &&& post == Count { initial: value, end: post.end, ..pre }
            &&& counts_from(post, now, value as nat)
        } else {
            &&& post == Count { initial: post.initial, ..pre }
            &&& timer_mode(a) == 2 ==> post == pre
        },
        Reg::Dcr => {
            &&& post == Count { dcr: value, end: post.end, ..pre }
            &&& if count_due(a, pre, now) {
                post.end == pre.end
            } else {
                counts_from(post, now, counts_left(pre, now))
            }
        },
        _ => false,
    }
}

/// Whether a write at clock value `now` to any other register, which takes the registers from `pre`
/// to `post` (`access::write_allows`), may take the count from `c` to `after`:
/// - A change from one-shot to periodic mode or back doesn't start the timer (§13.5.4). The manuals
///   don't say what becomes of a running count; the model has it go on.
/// - A change to or from TSC-deadline mode stops the timer (§13.5.4.1). The SDM doesn't say what
///   the initial count holds then. The model has the reserved mode, which the SDM doesn't define,
///   run no count either.
/// - Any other write leaves the count as it is, one that masks the entry among them, which inhibits
///   only the interrupt, also as software disables the APIC (§13.4.7.2, §13.5.1). One that leaves
///   the entry as it is may leave a masked count unsettled: the next access finds the same count
///   (`proofs::lemma_settled_later`).
pub open spec fn count_after_allows(
    pre: Apic,
    post: Apic,
    c: Count,
    now: nat,
    after: Count,
) -> bool {
    let timer = lvt_index(Lvt::Timer);
    let s = settled(pre, c, now);
    if post.lvt[timer] == pre.lvt[timer] {
        after == c || after == s
    } else if (timer_mode(pre) < 2) == (timer_mode(post) < 2) {
        after == s
    } else {
        after == Count { initial: after.initial, end: None, ..s }
    }
}

/// Whether a write to IA32_APIC_BASE that changes the APIC's mode from `from` to `to` may take the
/// count from `pre` to `post`, as `mode::transition_allows` has the other registers:
/// - The timer's registers aren't among those that the change from xAPIC to x2APIC mode doesn't
///   preserve (§13.12.5.1; APM §16.9.1).
/// - The changes to and from the disabled state don't preserve them (§13.4.3, §13.12.5.1). The
///   timer stops: a disabled APIC has no LVT interrupts (APM §16.3.1), and once it's enabled again,
///   only a write of the initial count starts the timer (§13.5.4).
pub open spec fn count_transition_allows(
    pre: Count,
    from: ApicMode,
    to: ApicMode,
    post: Count,
) -> bool {
    if from == to || from is XApic && to is X2Apic {
        post == pre
    } else {
        post.end is None
    }
}

/// Whether the timer may raise the interrupt that's due at clock value `now`, which takes the APIC
/// from `pre` to `post` and the count from `c` to `after` (§13.5.4; APM §16.4.1): the APIC takes
/// the LVT timer entry's vector, as at the expiry of a deadline (`expire_allows`, with no deadline
/// before or after), and the ends up to `now` take effect. The one interrupt stands for all of
/// them, so one that comes late loses those that the processor was ready to take meanwhile.
pub open spec fn count_expire_allows(
    pre: Apic,
    c: Count,
    now: nat,
    post: Apic,
    after: Count,
) -> bool {
    &&& count_due(pre, c, now)
    &&& expire_allows(pre, 0, post, 0)
    &&& after == after_ends(pre, c, now)
}

} // verus!
