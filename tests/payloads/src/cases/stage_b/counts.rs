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
//! - the current count goes down at that frequency, as VP 1 reads it and as GetVpState gives it;
//! - a switch between the two modes keeps the count, and one to TSC-deadline mode stops it;
//! - an INIT stops the count, and clears the timer's registers.
//!
//! A host that deschedules the BSP's vCPU can make an interrupt late, but not early, and it only
//! makes the case take longer: see [`one_shot`] and [`periodic`]. The case's lines count in the
//! timer's ticks, never in the TSC's cycles, which would give a host's TSC rate away.

use core::mem::offset_of;

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::partition::Property;
use hv_abi::vp::{DispatchOutcome, InterruptControllerState};

use super::guest::{self, FAR, PORT, TIMER};
use super::init::{INIT, SIPI, send};
use super::{
    CODE, DATA, DEADLINE_US, LEADS, RUN, SHARED, read_state, resume, set_property, slot, started,
    state, tsc_frequency, woke,
};
use crate::child::{dispatch, status};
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
struct Ran {
    /// The last one's outcome, and the run page's deadline then.
    outcome: Result<DispatchOutcome, Status>,
    deadline: u64,
    /// The last deadline ahead that the run page had when one returned, or 0, and the root's TSC
    /// once the first that had it returned.
    armed: u64,
    seen: u64,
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
    fast(h, child);
    let left = reads(h, child);
    switches(h, child, left);
    init(h, child);
}

/// A one-shot count of 20 ms, or of double that for each time that it ended before the BSP could see
/// its deadline, as on a slow host.
fn one_shot(h: &mut Harness, child: u64) {
    let mut ticks = RATE / 50;
    let (mut before, mut ran);
    let mut tries = 1;
    loop {
        before = x86::rdtsc();
        (ran, _) = list(
            child,
            [
                (LVT, Some(ONE_SHOT)),
                (DIVIDE, Some(BY_1)),
                (INITIAL, Some(ticks)),
            ],
        );
        if ran.armed != 0 || tries == LEADS {
            break;
        }
        // Its interrupt came with the dispatch, or comes with the next one.
        let _ = took(ran.outcome) || tick(child);
        ticks *= 2;
        tries += 1;
    }
    // The count started between the two, in the middle of a tick.
    let start = ran.armed.saturating_sub(cycles(ticks));
    h.check(
        format_args!(
            "the run page's deadline for a one-shot count is its start, in the root's TSC, and its \
             ticks at the child's APIC_FREQUENCY (it started {} ticks after the BSP began, of {})",
            self::ticks(start.saturating_sub(before)),
            self::ticks(ran.seen.saturating_sub(before))
        ),
        (before.saturating_sub(cycles(1) + 1)..=ran.seen + 1).contains(&start),
    );
    let fired = took(ran.outcome) || tick(child);
    let (after, read) = list(child, [(CURRENT, None), (INITIAL, None)]);
    h.check(
        "a one-shot count interrupts the halted VP at its end, and only once: the run page has no \
         deadline then, and the current count reads 0",
        fired && halts(&after, false) && read == [0, ticks],
    );
}

/// A periodic count of 50 ms. The BSP may take an interrupt so late that the next one waits for hv's
/// floor, off the count's pace, so not every one has to keep it.
fn periodic(h: &mut Harness, child: u64) {
    let count = RATE / 16 / 20;
    let period = cycles(16 * count);
    let (ran, _) = list(
        child,
        [
            (LVT, Some(PERIODIC)),
            (DIVIDE, Some(BY_16)),
            (INITIAL, Some(count)),
        ],
    );
    let mut last = ran.armed;
    let (mut ticks, mut paced) = (0, 0);
    while ticks < TICKS && paced < PACED && tick(child) {
        ticks += 1;
        let next = RUN[1].control().deadline;
        // The period is rounded down to a cycle, and each deadline up.
        let off = next.wrapping_sub(last) % period;
        if last > 1 && next > last && (off <= 16 || period - off <= 16) {
            paced += 1;
        }
        last = next;
    }
    h.check(
        format_args!(
            "a periodic count interrupts the halted VP again and again, a whole number of periods \
             apart ({paced} of {ticks})"
        ),
        paced == PACED,
    );
    h.check(
        "an initial count of 0 stops it: the run page has no deadline then, and the current count \
         reads 0",
        stops(child),
    );
}

/// A periodic count of 10 ns, which hv slows down, since each interrupt costs the root: to 0.2 ms,
/// or to 5 ms where hv itself runs nested (`nested`), and an interrupt costs many times as much.
fn fast(h: &mut Harness, child: u64) {
    let cmdline = h.boot().cmdline;
    let nested = cmdline::has(cmdline, b"nested") || cmdline::value(cmdline, b"nested").is_some();
    let us = if nested { 5_000 } else { 200 };
    let start = x86::rdtsc();
    let (ran, _) = list(
        child,
        [
            (LVT, Some(PERIODIC)),
            (DIVIDE, Some(BY_1)),
            (INITIAL, Some(1)),
        ],
    );
    let first = took(ran.outcome);
    let more = (1..TICKS).take_while(|_| tick(child)).count() as u64;
    let elapsed = x86::rdtsc() - start;
    let floor = us * tsc_frequency() / 1_000_000;
    h.check(
        format_args!(
            "a periodic count of one tick interrupts the VP no faster than hv's floor ({more} times \
             after the first, in {} us, at least {us} us apart)",
            elapsed * us / floor
        ),
        first && more == u64::from(TICKS) - 1 && elapsed >= more * floor,
    );
    h.check("and it stops likewise", stops(child));
}

/// The current count of a count that goes on, which this returns as GetVpState last gave it.
fn reads(h: &mut Harness, child: u64) -> u64 {
    let start = x86::rdtsc();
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
    let most = ticks(x86::rdtsc() - start) + 1;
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
        outcome: Err(hypercall::RAISED),
        deadline: 0,
        armed: 0,
        seen: 0,
    };
    for _ in 0..16 {
        ran.outcome = dispatch(child, 1);
        ran.deadline = RUN[1].control().deadline;
        if ran.deadline > 1 && ran.deadline != ran.armed {
            (ran.armed, ran.seen) = (ran.deadline, x86::rdtsc());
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

/// Has VP 1 write an initial count of 0. Returns whether its count stopped: the current count reads
/// 0, and VP 1 halts with no deadline in the run page. An interrupt that came before the write, as on
/// a slow host, still pends then, and VP 1 takes it first.
fn stops(child: u64) -> bool {
    let (mut ran, [_, current]) = list(child, [(INITIAL, Some(0)), (CURRENT, None)]);
    if took(ran.outcome) {
        ran = go(child);
    }
    current == 0 && halts(&ran, false)
}

/// Lets VP 1 halt, waits until its timer is due, and has it take the interrupt. An interrupt that's
/// due before it halts comes at once. Returns whether VP 1 took it.
fn tick(child: u64) -> bool {
    let ran = go(child);
    if ran.outcome != Ok(DispatchOutcome::HALTED) {
        return took(ran.outcome);
    }
    ran.deadline != 0
        && time::wait_for(DEADLINE_US, || x86::rdtsc() >= ran.deadline)
        && took(go(child).outcome)
}

/// Whether VP 1's dispatch ended with `outcome` in its handler of the timer's interrupt, whose exit
/// this completes.
fn took(outcome: Result<DispatchOutcome, Status>) -> bool {
    outcome == Ok(DispatchOutcome::EXIT)
        && RUN[1].complete(PORT, 2).is_some_and(|al| al as u8 == TIMER)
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
