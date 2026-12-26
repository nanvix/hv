// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The one-shot and periodic modes of VP 1's APIC timer, which counts at the child's
//! `APIC_FREQUENCY` (docs/abi.md, "Stage B: hv's APIC for children"; docs/architecture/vlapic.md,
//! "The timer"). VP 1 makes the accesses to its timer's registers that the BSP lists for it, then
//! halts, and the BSP dispatches it as hvdrv does. The case checks that:
//! - the property keeps the frequency that setup gave it, and takes no other one afterwards;
//! - a one-shot count ends once its ticks have passed at that frequency, as the run page's deadline
//!   says in the root's TSC, and interrupts VP 1 once;
//! - a periodic count interrupts VP 1 again and again, a whole number of periods apart, until VP 1
//!   writes an initial count of 0, and no faster than hv's floor, however short its period;
//! - each of those interrupts takes one dispatch where the BSP says that its timer is armed for the
//!   count's next end, as hvdrv does, and one more, which returns before it enters VP 1, where it
//!   says that none is;
//! - the current count goes down at that frequency, as VP 1 reads it and as GetVpState gives it;
//! - a count goes on from what it had left once SetVpState restores the state that GetVpState
//!   saved, and a new TSC offset doesn't move its end;
//! - a switch between the two modes keeps the count, and one to TSC-deadline mode stops it;
//! - an INIT stops the count, and clears the timer's registers.
//!
//! No interrupt may come early: a one-shot count's before its deadline, a periodic count's n-th one
//! before n periods have passed, or any before hv's floor has passed since the one before. A host
//! that deschedules the BSP's vCPU can make one late, but not early, so it only makes the case take
//! longer: see [`one_shot`], [`periodic`] and [`tick`]. The case's lines count in the timer's
//! ticks, never in the TSC's cycles, which would give a host's TSC rate away.

use core::mem::offset_of;

use hv_abi::diag::StatsScope;
use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::partition::Property;
use hv_abi::register::RegisterName;
use hv_abi::vp::{DispatchOutcome, InterruptControllerState};

use super::guest::{self, FAR, PORT, TIMER};
use super::init::{INIT, SIPI, send};
use super::kicks::{SHIFT, tsc_offset};
use super::{
    CODE, DATA, DEADLINE_US, LEADS, RUN, SHARED, read_state, resume, set_property, slot, started,
    state, tsc_frequency, woke,
};
use crate::cases::dispatch::stats_call;
use crate::child::{dispatch, set_vp_registers, status};
use crate::harness::Harness;
use crate::{cmdline, hypercall, time, x86};

/// The frequency of the child's APIC timers, in Hz: below the TSC's on every processor.
pub(super) const RATE: u64 = 100_000_000;
/// The timer's registers, as x2APIC MSRs: its LVT entry, its initial and current counts, and its
/// divide configuration.
const LVT: u64 = 0x832;
const INITIAL: u64 = 0x838;
const CURRENT: u64 = 0x839;
const DIVIDE: u64 = 0x83e;
/// The LVT entry with [`TIMER`], in each mode, and the divide configurations for 1 and 16.
const ONE_SHOT: u64 = TIMER as u64;
const PERIODIC: u64 = 1 << 17 | TIMER as u64;
const TSC_DEADLINE: u64 = 2 << 17 | TIMER as u64;
const BY_1: u64 = 0b1011;
const BY_16: u64 = 0b0011;
/// An initial count that takes 40 s undivided, so it doesn't end while the case runs.
const LONG: u64 = 4_000_000_000;
/// How many interrupts of a periodic count the case takes at most, and how many of them must come a
/// whole number of periods after the one before.
const TICKS: u32 = 10;
const PACED: u32 = 3;

/// An access that VP 1 makes to an MSR: a write of the value, or a read.
type Access = (u64, Option<u64>);

/// How VP 1's dispatches ended.
#[derive(Clone, Copy)]
struct Ran {
    /// How many there were, and the last one's outcome.
    calls: u64,
    outcome: Result<DispatchOutcome, Status>,
    /// The run page's deadline before the first one and after the last.
    due: u64,
    deadline: u64,
    /// The last deadline ahead that the run page had when one returned, or 0, and the root's TSC
    /// once the first that had it returned.
    armed: u64,
    seen: u64,
    /// The root's TSC before the first one and after the last.
    from: u64,
    to: u64,
    /// Whether VP 1 had halted before the first one, so that no interrupt of its timer pended.
    halted: bool,
}

pub(super) fn run(h: &mut Harness, child: u64) {
    let input = [child, u64::from(Property::APIC_FREQUENCY.0)];
    // SAFETY: GetPartitionProperty writes only the output page.
    let get = unsafe { hypercall::paged(Control::simple(CallCode::GET_PARTITION_PROPERTY), input) };
    let kept = status(get) == Status::SUCCESS && hypercall::output(0) == RATE;
    let late = set_property(child, Property::APIC_FREQUENCY, RATE / 2);
    h.check(
        format_args!(
            "GetPartitionProperty reads the APIC timers' frequency that setup gave the child, and \
             SetPartitionProperty sets no other one after it ({late:?})"
        ),
        kept && late == Status::INVALID_PARTITION_STATE,
    );
    one_shot(h, child);
    periodic(h, child);
    next_end(h, child);
    fast(h, child);
    let left = reads(h, child);
    restores(h, child);
    switches(h, child, left);
    init(h, child);
}

/// A one-shot count of 20 ms, or of double that for each time that it ended before the BSP could
/// see its deadline, as on a slow host: its ticks have passed then.
fn one_shot(h: &mut Harness, child: u64) {
    let mut ticks = RATE / 50;
    let mut tries = 1;
    let ran = loop {
        let (ran, _) = list(
            child,
            [
                (LVT, Some(ONE_SHOT)),
                (DIVIDE, Some(BY_1)),
                (INITIAL, Some(ticks)),
            ],
        );
        // The count started after `from`, maybe at the end of a tick.
        let end = ran.from + cycles(ticks - 1);
        let slow = ran.armed == 0 && ran.to >= end;
        if !slow || tries == LEADS || first(child, ran, end).is_none() {
            break ran;
        }
        ticks *= 2;
        tries += 1;
    };
    // Before the case prints a line, which takes its time.
    let fired = first(child, ran, ran.armed).is_some();
    // The count started between the two, in the middle of a tick.
    let start = ran.armed.saturating_sub(cycles(ticks));
    h.check(
        format_args!(
            "the run page's deadline for a one-shot count is its start, in the root's TSC, and its \
             ticks at the child's APIC_FREQUENCY (it started {} ticks after the BSP began, of {}, \
             at try {tries})",
            self::ticks(start.saturating_sub(ran.from)),
            self::ticks(ran.seen.saturating_sub(ran.from))
        ),
        (ran.from.saturating_sub(cycles(1) + 1)..=ran.seen + 1).contains(&start),
    );
    let (after, read) = list(child, [(CURRENT, None), (INITIAL, None)]);
    h.check(
        "a one-shot count interrupts the halted VP at its end, and only once: the run page has no \
         deadline then, and the current count reads 0",
        fired && halts(&after, false) && read == [0, ticks],
    );
}

/// A periodic count of 50 ms, or of double that for each time that the case couldn't see its pace,
/// as on a host so slow that the deadlines pass before the BSP sees them.
fn periodic(h: &mut Harness, child: u64) {
    let mut count = RATE / 16 / 20;
    let mut tries = 1;
    let (mut ticks, mut paced) = pace(child, count);
    // The count stops before the next one starts, so that none of its interrupts pends then.
    while ticks == TICKS && paced < PACED && tries < LEADS && stops(child) {
        count *= 2;
        tries += 1;
        (ticks, paced) = pace(child, count);
    }
    h.check(
        format_args!(
            "a periodic count interrupts the halted VP again and again, a whole number of periods \
             apart ({paced} of {ticks}, at try {tries})"
        ),
        paced == PACED,
    );
    h.check(
        "an initial count of 0 stops it: the run page has no deadline then, and the current count \
         reads 0",
        stops(child),
    );
}

/// Starts a periodic count of `count` times 16 ticks, and has VP 1 take its interrupts until
/// [`PACED`] of them came a whole number of periods after the one before, by the run page's
/// deadlines. Returns how many came, up to [`TICKS`] and up to one that came early or not at all,
/// and how many of them kept that pace. The BSP may take one so late that the next one waits for
/// hv's floor, so not every one has to keep it.
fn pace(child: u64, count: u64) -> (u32, u32) {
    let period = cycles(16 * count);
    let (ran, _) = list(
        child,
        [
            (LVT, Some(PERIODIC)),
            (DIVIDE, Some(BY_16)),
            (INITIAL, Some(count)),
        ],
    );
    let (mut ticks, mut paced) = (0, 0);
    let mut last = ran.deadline;
    // The count started after `from`, maybe at the end of a tick, and each of its ends raises one
    // interrupt at most.
    let mut due = ran.from + cycles(16 * count - 1);
    let mut next = first(child, ran, due);
    while let Some(ran) = next {
        ticks += 1;
        // The period is rounded down to a cycle, and each deadline up. The next end is within a
        // period of the interrupt.
        let off = ran.deadline.wrapping_sub(last) % period;
        let next_end = ran.deadline > last && ran.deadline <= ran.to + period + 16;
        if last > 1 && next_end && (off <= 16 || period - off <= 16) {
            paced += 1;
        }
        if ticks == TICKS || paced == PACED {
            break;
        }
        last = ran.deadline;
        due += period;
        next = tick(child, due);
    }
    (ticks, paced)
}

/// The dispatches for the interrupts of a periodic count of 50 ms, or of double that for each time
/// that too few of them came on time, as on a slow host.
fn next_end(h: &mut Harness, child: u64) {
    let mut count = RATE / 16 / 20;
    let mut tries = 1;
    let [armed, none] = loop {
        let more = [true, false].map(|ahead| {
            let more = unentered(child, count, ahead);
            stops(child).then_some(more).flatten()
        });
        if !more.contains(&None) || tries == LEADS {
            break more;
        }
        count *= 2;
        tries += 1;
    };
    h.check(
        format_args!(
            "a periodic count's interrupt takes one dispatch where the root's timer is armed for \
             the count's next end by then, as hvdrv's is ({armed:?} more for {PACED}, at try \
             {tries})"
        ),
        armed == Some(0),
    );
    h.check(
        format_args!(
            "and one more where none is armed, which returns before it enters the VP ({none:?} for \
             {PACED})"
        ),
        none == Some(u64::from(PACED)),
    );
}

/// Starts a periodic count of `count` times 16 ticks, and has the halted VP 1 take [`PACED`] of its
/// interrupts on time, before the count's next end. Once an end has passed, the BSP says that its
/// timer is armed for the next one, if `ahead`, or that none is, and dispatches VP 1. Returns how
/// many of the dispatches for these interrupts didn't enter VP 1, by hv's count of those that did,
/// or `None` if an interrupt didn't come, or fewer than that came on time.
fn unentered(child: u64, count: u64, ahead: bool) -> Option<u64> {
    let entered = || stats_call(child, 1, StatsScope::VP.0).ok().map(|s| s[0]);
    let period = cycles(16 * count);
    let (mut ran, _) = list(
        child,
        [
            (LVT, Some(PERIODIC)),
            (DIVIDE, Some(BY_16)),
            (INITIAL, Some(count)),
        ],
    );
    let (mut timely, mut more) = (0, 0);
    for _ in 0..TICKS {
        // An interrupt that came before VP 1 halted doesn't count.
        if ran.outcome == Ok(DispatchOutcome::HALTED) {
            let end = ran.deadline;
            if !time::wait_for(DEADLINE_US, || x86::rdtsc() >= end) {
                return None;
            }
            // The period is rounded down to a cycle, and each end up, so this isn't after the next
            // end. If the run page has that one afterwards, no other end has passed.
            let next = end + period;
            RUN[1].set_armed(if ahead { next } else { 0 });
            let before = entered()?;
            ran = go(child);
            let calls = ran.calls - (entered()? - before);
            if end > 1 && ran.deadline.wrapping_sub(next) <= 16 {
                timely += 1;
                more += calls;
            }
        }
        if !took(&ran, 1) {
            return None;
        }
        if timely == PACED {
            return Some(more);
        }
        ran = go(child);
    }
    None
}

/// A periodic count of 10 ns, which hv slows down, since each interrupt costs the root: to 0.2 ms,
/// or to 5 ms where hv itself runs nested (`nested`), and an interrupt costs many times as much.
/// Where each dispatch takes longer than that, the case can't see the floor, and says so.
fn fast(h: &mut Harness, child: u64) {
    let cmdline = h.boot().cmdline;
    let nested = cmdline::has(cmdline, b"nested") || cmdline::value(cmdline, b"nested").is_some();
    let us = if nested { 5_000 } else { 200 };
    let floor = us * tsc_frequency() / 1_000_000;
    let (ran, _) = list(
        child,
        [
            (LVT, Some(PERIODIC)),
            (DIVIDE, Some(BY_1)),
            (INITIAL, Some(1)),
        ],
    );
    let (mut ticks, mut ahead) = (0, 0);
    let (mut due, mut end) = (ran.from, ran.from);
    let mut next = first(child, ran, due);
    while let Some(ran) = next {
        // hv raised the interrupt in these dispatches or, if VP 1 hadn't halted before them, in the
        // last ones, but then at `due` or later. The next one is due the floor after that.
        let raised = if ran.halted {
            ran.from
        } else {
            ran.from.min(due)
        };
        due = raised + floor;
        // The next one's deadline, which has passed if it's 1.
        let deadline = if ran.deadline == 1 {
            ran.to
        } else {
            ran.deadline
        };
        if deadline < due {
            break;
        }
        ticks += 1;
        ahead += u32::from(ran.deadline > 1);
        end = ran.to;
        if ticks == TICKS {
            break;
        }
        next = tick(child, due);
    }
    let what = format_args!(
        "a periodic count of one tick interrupts the VP no faster than hv's floor, {us} us \
         ({ticks} times in {} us, and after {ahead} of them, the next one's deadline was still \
         ahead)",
        (end - ran.from) * us / floor
    );
    if ticks == TICKS && ahead == 0 {
        h.skip(what, "each dispatch took longer than the floor");
    } else {
        h.check(what, ticks == TICKS);
    }
    h.check("and an initial count of 0 stops it too", stops(child));
}

/// The current count of a count that goes on, which this returns as GetVpState last gave it.
fn reads(h: &mut Harness, child: u64) -> u64 {
    let (ran, [.., first, second]) = list(
        child,
        [
            (LVT, Some(ONE_SHOT)),
            (DIVIDE, Some(BY_1)),
            (INITIAL, Some(LONG)),
            (CURRENT, None),
            (CURRENT, None),
        ],
    );
    let most = ticks(ran.to - ran.from) + 1;
    h.check(
        format_args!(
            "a VP reads its running count as it goes down at the child's APIC_FREQUENCY ({first}, \
             then {second}, of {LONG}, and at least {})",
            LONG - most
        ),
        halts(&ran, true) && first <= LONG && second <= first && second >= LONG - most,
    );
    let start = x86::rdtsc();
    let before = counts(child);
    let from = x86::rdtsc();
    let waited = time::delay(1_000).is_ok();
    let to = x86::rdtsc();
    let after = counts(child);
    let most = ticks(x86::rdtsc() - start) + 1;
    let least = ticks(to - from).saturating_sub(1);
    let current = |read: Option<[u64; 3]>| match read {
        Some([LONG, current, BY_1]) => current,
        _ => 0,
    };
    let (before, after) = (current(before), current(after));
    let went = before.saturating_sub(after);
    h.check(
        format_args!(
            "GetVpState gives the counts and the divide configuration, and the count goes down \
             while the VP is halted ({went} ticks, {least} to {most})"
        ),
        waited && after != 0 && before <= second && (least..=most).contains(&went),
    );
    after
}

/// GetVpState of VP 1, and SetVpState of that state 1 ms later, while the count that `reads` left
/// goes on, as a VMM saves a VP and restores it. Then a new TSC offset, by VP 0's TSC, as in
/// `kicks`: it moves the guest's TSC alone.
fn restores(h: &mut Harness, child: u64) {
    let end = RUN[1].control().deadline;
    let from = x86::rdtsc();
    let saved = state(child, CallCode::GET_VP_STATE);
    let to = x86::rdtsc();
    let waited = time::delay(1_000).is_ok();
    let again = x86::rdtsc();
    let restored = state(child, CallCode::SET_VP_STATE);
    let most = x86::rdtsc() - from;
    let ran = go(child);
    // Each call came in the middle of a tick.
    let slack = cycles(1) + 2;
    let later = ran.deadline.saturating_sub(end);
    h.check(
        format_args!(
            "SetVpState of the state that GetVpState gave 1 ms before has the count go on from \
             what it had left ({} ticks later, {} to {})",
            ticks(later),
            ticks(again - to),
            ticks(most)
        ),
        saved
            && waited
            && restored
            && halts(&ran, true)
            && ((again - to).saturating_sub(slack)..=most + slack).contains(&later),
    );
    let end = ran.deadline;
    let before = tsc_offset(child);
    let moved = before.is_some_and(|offset| {
        let tsc = x86::rdtsc().wrapping_add(offset + SHIFT);
        set_vp_registers(child, 0, &[(RegisterName::TSC, tsc, 0)]) == Status::SUCCESS
            && tsc_offset(child).is_some_and(|now| now > offset)
    });
    let ran = go(child);
    h.check(
        "a new TSC offset leaves a count's end where it is in the root's TSC",
        moved && halts(&ran, true) && ran.deadline == end,
    );
}

/// The LVT entry's modes, while the count that `reads` left goes on, with `left` or less to go.
fn switches(h: &mut Harness, child: u64, left: u64) {
    let end = RUN[1].control().deadline;
    let (ran, [_, current]) = list(child, [(LVT, Some(PERIODIC)), (CURRENT, None)]);
    h.check(
        format_args!(
            "a switch from one-shot to periodic mode keeps the count ({current}, of {left}), and its \
             end"
        ),
        halts(&ran, true) && (1..=left).contains(&current) && ran.deadline == end,
    );
    let (ran, read) = list(
        child,
        [
            (LVT, Some(TSC_DEADLINE)),
            (CURRENT, None),
            (INITIAL, None),
            (INITIAL, Some(LONG)),
            (INITIAL, None),
        ],
    );
    h.check(
        format_args!(
            "a switch to TSC-deadline mode stops it, and the counts read 0 there, whatever the VP \
             writes ({read:x?})"
        ),
        halts(&ran, false) && read == [TSC_DEADLINE, 0, 0, LONG, 0],
    );
}

/// VP 0's INIT while VP 1's periodic count goes on. Then VP 0's SIPI starts VP 1's own code, which
/// sets its timer's deadline far ahead, in TSC-deadline mode, and halts, as the later checks need.
fn init(h: &mut Harness, child: u64) {
    let far = (u64::from(FAR) << 32).to_le_bytes();
    SHARED.write(DATA, (guest::DELAY, far));
    let (ran, _) = list(
        child,
        [
            (LVT, Some(PERIODIC)),
            (DIVIDE, Some(BY_16)),
            (INITIAL, Some(LONG)),
        ],
    );
    send(INIT, false);
    let woken = woke(child);
    let next = go(child);
    h.check(
        "an INIT stops a VP's count, and clears both counts and the divide configuration",
        halts(&ran, true) && woken && halts(&next, false) && counts(child) == Some([0; 3]),
    );
    send(SIPI | CODE as u64, false);
    let back = woke(child) && started(dispatch(child, 1), CODE);
    h.check(
        "the SIPI after it starts the VP, whose timer then has its deadline again",
        back && halts(&go(child), true),
    );
}

/// Has VP 1 make `accesses` in order, and then halt with interrupts on. Returns how its dispatches
/// ended, and each access's value, for a read the one that VP 1 read.
fn list<const N: usize>(child: u64, accesses: [Access; N]) -> (Ran, [u64; N]) {
    let at = |k| guest::LIST + 16 * k;
    for (k, (msr, value)) in accesses.into_iter().enumerate() {
        let read = u64::from(value.is_none()) << 32;
        SHARED.write(DATA, (at(k), (msr | read).to_le_bytes()));
        SHARED.write(DATA, (at(k) + 8, value.unwrap_or(0).to_le_bytes()));
    }
    SHARED.write(DATA, (at(N), [0; 8]));
    let resumed = resume(child, guest::list());
    let mut ran = go(child);
    if resumed != Status::SUCCESS {
        ran.outcome = Err(resumed);
    }
    (ran, core::array::from_fn(|k| slot(at(k) + 8)))
}

/// Dispatches VP 1 as hvdrv's run loop does: each time that hv returns for the timer, it arms its
/// own at the run page's deadline, unless that has passed (1), and dispatches VP 1 again.
fn go(child: u64) -> Ran {
    let mut ran = Ran {
        calls: 0,
        outcome: Err(hypercall::RAISED),
        due: RUN[1].control().deadline,
        deadline: 0,
        armed: 0,
        seen: 0,
        from: x86::rdtsc(),
        to: 0,
        halted: false,
    };
    for _ in 0..16 {
        ran.outcome = dispatch(child, 1);
        ran.calls += 1;
        ran.to = x86::rdtsc();
        ran.deadline = RUN[1].control().deadline;
        if ran.deadline > 1 && ran.deadline != ran.armed {
            (ran.armed, ran.seen) = (ran.deadline, ran.to);
        }
        RUN[1].set_armed(if ran.deadline == 1 { 0 } else { ran.deadline });
        if ran.outcome != Ok(DispatchOutcome::INTERRUPTED) {
            break;
        }
    }
    ran
}

/// Whether VP 1 halted at the end of `ran`, with a deadline ahead in the run page if `armed`, or
/// with none.
fn halts(ran: &Ran, armed: bool) -> bool {
    let kept = if armed {
        ran.deadline > 1
    } else {
        ran.deadline == 0
    };
    ran.outcome == Ok(DispatchOutcome::HALTED) && kept
}

/// Has VP 1 write an initial count of 0 while its count goes on. Returns whether the count stopped:
/// the current count reads 0, and VP 1 halts with no deadline in the run page. VP 1 halts first, so
/// that no interrupt pends, and it takes one then only if the count's next end came before the
/// write. Where each interrupt comes before VP 1 halts, as on a slow host, it may also take one
/// that pends.
fn stops(child: u64) -> bool {
    let mut due = 1;
    for _ in 0..TICKS {
        let ran = go(child);
        if ran.outcome == Ok(DispatchOutcome::HALTED) {
            due = ran.deadline;
            break;
        }
        if !took(&ran, 1) {
            return false;
        }
    }
    let (mut ran, [_, current]) = list(child, [(INITIAL, Some(0)), (CURRENT, None)]);
    if took(&ran, due) {
        ran = go(child);
    }
    due != 0 && current == 0 && halts(&ran, false)
}

/// The dispatches that gave VP 1 the first interrupt of the count that `ran` started, at `due` or
/// later: `ran` itself, or the ones after VP 1 halted ([`tick`]).
fn first(child: u64, ran: Ran, due: u64) -> Option<Ran> {
    if ran.outcome == Ok(DispatchOutcome::HALTED) {
        tick(child, due)
    } else {
        took(&ran, due).then_some(ran)
    }
}

/// Lets VP 1 halt, waits until its timer is due, and has it take the interrupt. Returns the
/// dispatches that gave it. There are none if it didn't come, if it came before `due`, or if VP 1
/// halted with another deadline than the run page had.
///
/// An interrupt that pends already comes at once, and `due` judges it, not the run page's deadline:
/// on a slow host, hv may have raised it while VP 1 still handled the last one, whose EOI exits to
/// hv, and the run page then has the deadline after it.
fn tick(child: u64, due: u64) -> Option<Ran> {
    let mut ran = go(child);
    if ran.outcome == Ok(DispatchOutcome::HALTED) {
        let kept = ran.deadline == ran.due || ran.deadline == 1;
        if !kept || !time::wait_for(DEADLINE_US, || x86::rdtsc() >= ran.deadline) {
            return None;
        }
        ran = go(child);
        ran.halted = true;
    }
    took(&ran, due).then_some(ran)
}

/// Whether `ran` ended in VP 1's handler of the timer's interrupt once the root's TSC had reached
/// `due`, where 0 is never. It completes the handler's exit in any case, so that an interrupt that
/// came early doesn't pass for the next one.
fn took(ran: &Ran, due: u64) -> bool {
    let timer = ran.outcome == Ok(DispatchOutcome::EXIT)
        && RUN[1].complete(PORT, 2).is_some_and(|al| al as u8 == TIMER);
    timer && due != 0 && ran.to >= due
}

/// VP 1's initial count, current count, and divide configuration, as GetVpState gives them.
fn counts(child: u64) -> Option<[u64; 3]> {
    let state = state(child, CallCode::GET_VP_STATE).then(read_state)?;
    let words = [
        offset_of!(InterruptControllerState, apic_initial_count),
        offset_of!(InterruptControllerState, apic_counter_value),
        offset_of!(InterruptControllerState, apic_divide_configuration),
    ];
    Some(words.map(|at| u64::from(state[at / 4])))
}

/// The cycles of the root's TSC in `ticks` of the timer's clock, and the ticks in `cycles`, both
/// rounded down.
fn cycles(ticks: u64) -> u64 {
    (u128::from(ticks) * u128::from(tsc_frequency()) / u128::from(RATE)) as u64
}

fn ticks(cycles: u64) -> u64 {
    (u128::from(cycles) * u128::from(RATE) / u128::from(tsc_frequency())) as u64
}
