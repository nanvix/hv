// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VP 1 on another CPU, whose run hv ends so that VP 1 takes an event (docs/architecture/vlapic.md,
//! "IPIs and kicks" and "The timer"; docs/TRUSTED.md, "hv's VP-runner notification for IPIs" and
//! "hv's TSC-offset rearm kicks"). An AP that listens dispatches VP 1 as hvdrv's run loop does,
//! while VP 1 counts with interrupts on, and the BSP then makes hv notify the AP. The case checks
//! that:
//! - VP 0's fixed IPI to VP 1, AssertInterrupt, and AssertVirtualInterrupt (0303h) each end VP 1's
//!   run on the AP INTERRUPTED, the kick, and a later entry of VP 1 delivers the interrupt; 0303h's
//!   wake set doesn't name VP 1, which ran;
//! - a TSC offset that SetVpRegisters sets while VP 1 runs on the AP, with its timer armed, ends
//!   that run INTERRUPTED, the rearm kick, with the run page's deadline under the new offset.
//!
//! The BSP acts only once the AP took the IPI of its call and VP 1 counts, so that nothing but hv's
//! notification ends the run then. A run that doesn't end within [`AWAY_US`] fails the check, and
//! the BSP then ends it with an IPI of its own. Should that fail too, VP 1 gives up counting.

use core::hint;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::partition::Property;
use hv_abi::register::RegisterName;
use hv_abi::vp::{DispatchOutcome, WakeSet};

use super::guest::{self, ASSERTED, KICK, PORT, VIRTUAL};
use super::{DATA, OFFSET, RUN, SHARED, assert_interrupt, assert_virtual, resume, slot};
use crate::child::{dispatch, set_vp_registers, status};
use crate::harness::Harness;
use crate::{apic, hypercall, irq, smp, time, x86};

/// What the BSP hands the AP that dispatches VP 1 (`away`): the child, then the last dispatch's
/// status and outcome.
static AWAY: [AtomicU64; 3] = [const { AtomicU64::new(0) }; 3];
/// Has the AP stop at its next INTERRUPTED return, which the BSP's IPI brings, or, in `init`, hv's
/// kick.
pub(super) static ABORT: AtomicBool = AtomicBool::new(false);
/// Set by the BSP right before it makes hv notify the AP, once the AP took its call's IPI: the AP
/// counts the INTERRUPTED returns that come after it in [`ENDED`], which the notification's run must
/// be one of.
static NOTIFIED: AtomicBool = AtomicBool::new(false);
static ENDED: AtomicU64 = AtomicU64::new(0);
/// How long, in microseconds, the AP may take to take the call and its IPI, VP 1 to count, and
/// hv's notification to end VP 1's run: long enough for a nested host that deschedules the AP's
/// vCPU a while, and spent only when a check fails.
const AWAY_US: u64 = 10_000_000;
/// The most dispatches of a run on the AP.
const DISPATCHES: usize = 16;
/// How much the BSP adds to the child's TSC offset: 2^36 cycles, which moves VP 1's deadline,
/// 2^40 cycles ahead, earlier but not past.
const SHIFT: u64 = 1 << 36;

pub(super) fn run(h: &mut Harness, child: u64) {
    let what = "a VP that runs on another CPU takes the events that hv sends it there";
    let Some((index, id)) = smp::listener() else {
        h.skip(what, "no AP halts with interrupts on");
        return;
    };
    let sent = away(child, index, id, guest::spin(), || {
        dispatch(child, 0) == Ok(DispatchOutcome::EXIT) && RUN[0].complete(PORT, 2).is_some()
    });
    h.check(
        "a VP's fixed IPI to a VP that runs on another CPU ends that run INTERRUPTED, and a later \
         entry of the receiver delivers it",
        took(sent) == Some(KICK),
    );
    let asserted = away(child, index, id, guest::spin(), || {
        assert_interrupt(child, ASSERTED) == Status::SUCCESS
    });
    h.check(
        "AssertInterrupt to a VP that runs on another CPU ends that run INTERRUPTED, and a later \
         entry of the VP delivers it",
        took(asserted) == Some(ASSERTED),
    );
    let mut wake = None;
    let virtual_ = away(child, index, id, guest::spin(), || {
        let (asserted, named) = assert_virtual(child, VIRTUAL);
        wake = Some(named);
        asserted == Status::SUCCESS
    });
    h.check(
        "AssertVirtualInterrupt (0303h) to a VP that runs on another CPU ends that run \
         INTERRUPTED, leaves the VP out of its wake set, and a later entry of the VP delivers it",
        took(virtual_) == Some(VIRTUAL) && wake == Some(WakeSet::default()),
    );
    rearm(h, child, index, id);
}

/// VP 1 sets its deadline far ahead, then counts on the AP, and SetVpRegisters of VP 0's TSC moves
/// the child's TSC offset.
fn rearm(h: &mut Harness, child: u64, index: usize, id: u32) {
    let mut offset = None;
    let outcome = away(child, index, id, guest::arm(), || {
        let tsc = x86::rdtsc().wrapping_add(OFFSET + SHIFT);
        let set = set_vp_registers(child, 0, &[(RegisterName::TSC, tsc, 0)]);
        offset = tsc_offset(child);
        set == Status::SUCCESS
    });
    let deadline = RUN[1].control().deadline;
    h.check(
        "a TSC offset set while a VP runs on another CPU, with its timer armed, ends that run \
         INTERRUPTED, and the run page's deadline is then the guest's less the new offset",
        outcome == Some(Ok(DispatchOutcome::INTERRUPTED))
            && offset.is_some_and(|offset| {
                offset != OFFSET && deadline == slot(guest::DEADLINE).wrapping_sub(offset)
            }),
    );
}

/// Has VP 1 run from `entry`, the offset of its code in its code segment, on the AP with mailbox
/// `index` and the x2APIC ID `id`, and once the AP took its call's IPI and VP 1 counts, runs
/// `notify` on the BSP, which makes hv end that run. Returns the outcome of the AP's last dispatch,
/// or nothing if a step failed or the run didn't end in time.
pub(super) fn away(
    child: u64,
    index: usize,
    id: u32,
    entry: usize,
    notify: impl FnOnce() -> bool,
) -> Option<Result<DispatchOutcome, Status>> {
    if resume(child, entry) != Status::SUCCESS {
        return None;
    }
    on_ap(child, index, id, || {
        let start = count();
        time::wait_for(AWAY_US, || count() != start) && {
            NOTIFIED.store(true, Ordering::Release);
            notify()
        }
    })
}

/// Has the AP with mailbox `index` and the x2APIC ID `id` dispatch VP 1 (`run_away`), and once it
/// took its call's IPI, which may end a run of VP 1 first, runs `meanwhile` on the BSP. Returns the
/// outcome of the AP's last dispatch, or nothing if `meanwhile` failed or VP 1's run didn't end in
/// time, which the BSP then ends itself.
pub(super) fn on_ap(
    child: u64,
    index: usize,
    id: u32,
    meanwhile: impl FnOnce() -> bool,
) -> Option<Result<DispatchOutcome, Status>> {
    AWAY[0].store(child, Ordering::Release);
    ABORT.store(false, Ordering::Release);
    NOTIFIED.store(false, Ordering::Release);
    ENDED.store(0, Ordering::Release);
    let taken = irq::taken(id);
    smp::post(index, id, run_away)?;
    let ended = time::wait_for(AWAY_US, || irq::taken(id) != taken)
        && meanwhile()
        && smp::done(index, AWAY_US);
    if !ended {
        ABORT.store(true, Ordering::Release);
        // SAFETY: the IPI only ends VP 1's run, and runs the AP's interrupt handler.
        let _ = unsafe { apic::send(id, irq::VECTOR as u32) };
    }
    let ran = smp::join(index, run_away, AWAY_US);
    let status = Status(AWAY[1].load(Ordering::Acquire) as u16);
    let outcome = DispatchOutcome(AWAY[2].load(Ordering::Acquire));
    (ended && ran).then_some(if status == Status::SUCCESS {
        Ok(outcome)
    } else {
        Err(status)
    })
}

/// The AP's half of `away`: VP 1's run, as hvdrv's loop makes it. After an INTERRUPTED return,
/// it arms its timer at the run page's deadline if it had none, takes the interrupt that ended the
/// run, and dispatches again, but it stops at a deadline that moved once armed, which only the
/// rearm kick's return brings, and before any dispatch once the BSP aborts. It leaves its timer
/// armed at the deadline that the last dispatch left, or not if that left none, as hvdrv does after
/// each dispatch: an older one would read as moved in the next call.
fn run_away() {
    let child = AWAY[0].load(Ordering::Acquire);
    let mut outcome = Err(hypercall::RAISED);
    for _ in 0..DISPATCHES {
        // The BSP sets ABORT before its IPI, so the AP never enters VP 1 again once it took that
        // IPI, even in the window between its runs.
        if ABORT.load(Ordering::Acquire) {
            break;
        }
        outcome = dispatch(child, 1);
        if outcome == Ok(DispatchOutcome::INTERRUPTED) && NOTIFIED.load(Ordering::Acquire) {
            ENDED.fetch_add(1, Ordering::AcqRel);
        }
        let control = RUN[1].control();
        let moved = control.armed != 0 && control.deadline != control.armed;
        if outcome != Ok(DispatchOutcome::INTERRUPTED) || moved {
            break;
        }
        if control.armed == 0 {
            RUN[1].set_armed(control.deadline);
        }
        x86::sti();
        hint::spin_loop();
        x86::cli();
    }
    RUN[1].set_armed(RUN[1].control().deadline);
    let (status, outcome) = match outcome {
        Ok(outcome) => (Status::SUCCESS, outcome.0),
        Err(status) => (status, 0),
    };
    AWAY[1].store(u64::from(status.0), Ordering::Release);
    AWAY[2].store(outcome, Ordering::Release);
}

/// The vector that VP 1's handler wrote at the exit that ended its run on the AP, which the BSP
/// completes, if the run ended there, and if a run of VP 1 had returned INTERRUPTED after the BSP
/// made hv notify the AP, before that exit: hv ended the run that the notification found, and
/// delivered the interrupt at a later entry.
fn took(outcome: Option<Result<DispatchOutcome, Status>>) -> Option<u8> {
    let exited = outcome == Some(Ok(DispatchOutcome::EXIT)) && kicked();
    exited
        .then(|| RUN[1].complete(PORT, 2))
        .flatten()
        .map(|al| al as u8)
}

/// Whether a run of VP 1 on the AP returned INTERRUPTED after the BSP made hv notify the AP.
pub(super) fn kicked() -> bool {
    ENDED.load(Ordering::Acquire) > 0
}

/// VP 1's count, which VP 1 may be raising on the AP as the BSP reads it.
fn count() -> u32 {
    // SAFETY: the page is the case's. VP 1 may write the count now, but the doubleword is aligned,
    // so a volatile read gives it as it was before or after a write, and the case looks only for a
    // change.
    unsafe {
        SHARED
            .page(DATA)
            .add(guest::COUNT)
            .cast::<u32>()
            .read_volatile()
    }
}

/// The child's TSC offset, through GetPartitionProperty.
fn tsc_offset(child: u64) -> Option<u64> {
    let input = [child, u64::from(Property::TSC_OFFSET.0)];
    let control = Control::simple(CallCode::GET_PARTITION_PROPERTY);
    // SAFETY: GetPartitionProperty writes only the output page.
    let got = status(unsafe { hypercall::paged(control, input) });
    (got == Status::SUCCESS).then(|| hypercall::output(0))
}
