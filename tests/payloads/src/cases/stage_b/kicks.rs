// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VP 1 on another CPU, whose run hv ends so that VP 1 takes an event, or drops its translations
//! (docs/architecture/vlapic.md, "IPIs and kicks" and "The timer"; docs/architecture/
//! enlightenments.md, "Remote TLB flushes"; docs/TRUSTED.md, "hv's VP-runner notification for IPIs"
//! and "hv's TSC-offset rearm kicks"). An AP that listens dispatches VP 1 as hvdrv's run loop does,
//! while VP 1 counts with interrupts on, and the BSP then makes hv notify the AP. The case checks
//! that:
//! - VP 0's fixed IPI to VP 1, AssertInterrupt, and AssertVirtualInterrupt (0303h) each end VP 1's
//!   run on the AP INTERRUPTED, the kick, and a later entry of VP 1 delivers the interrupt; 0303h's
//!   wake set doesn't name VP 1, which ran;
//! - a TSC offset that SetVpRegisters sets while VP 1 runs on the AP, with its timer armed, ends
//!   that run INTERRUPTED, the rearm kick, with the run page's deadline under the new offset;
//! - VP 0's remote TLB flush, a call that hv serves, ends VP 1's run on the AP INTERRUPTED too, and
//!   VP 1 counts no further once the call returned.
//!
//! The BSP acts only once the AP took the IPI of its call and VP 1 counts, and only if VP 1 then
//! counts on for [`QUIET_US`], and [`QUIET_COUNT`] times, with no run of it ended. This control
//! shows, on either vendor, that the run doesn't end by itself, before hv's notification must end
//! it. A run that doesn't end within [`AWAY_US`] fails the check, and the BSP then ends it with an
//! IPI of its own. Should that fail too, VP 1 gives up counting.

use core::hint;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::partition::Property;
use hv_abi::policy::{HypercallMsr, TlfsCallCode};
use hv_abi::register::RegisterName;
use hv_abi::tlfs::FlushFlags;
use hv_abi::vp::{DispatchOutcome, WakeSet};

use super::guest::{self, ASSERTED, KICK, PORT, VIRTUAL};
use super::{CODE, DATA, OFFSET, RUN, SHARED, assert_interrupt, assert_virtual, resume, slot};
use crate::child::{dispatch, set_vp_registers, status};
use crate::console::println;
use crate::harness::Harness;
use crate::{apic, hypercall, irq, smp, time, x86};

/// What the BSP hands the AP that dispatches VP 1 (`away`): the child, then the last dispatch's
/// status and outcome.
static AWAY: [AtomicU64; 3] = [const { AtomicU64::new(0) }; 3];
/// Has the AP stop at its next INTERRUPTED return, which the BSP's IPI brings, or hv's kick, for
/// the flush and in `init`.
pub(super) static ABORT: AtomicBool = AtomicBool::new(false);
/// Set by the BSP once the AP took its call's IPI and VP 1 counts: from then on, the AP counts
/// VP 1's INTERRUPTED returns in [`ENDED`]. None may come for [`QUIET_US`], the control. The BSP
/// then makes hv notify the AP, which must bring one.
static WATCHED: AtomicBool = AtomicBool::new(false);
static ENDED: AtomicU64 = AtomicU64::new(0);
/// How long, in microseconds, and how many times VP 1 must count on in one run before the BSP makes
/// hv notify the AP: far longer than a notification takes to end the run. The count takes VP 1
/// about a millisecond of its own time, so a host that deschedules the AP's vCPU meanwhile only
/// makes the BSP wait longer.
pub(super) const QUIET_US: u64 = 10_000;
const QUIET_COUNT: u32 = 100_000;
/// How long, in microseconds, the AP may take to take the call and its IPI, VP 1 to count, and
/// hv's notification to end VP 1's run: long enough for a nested host that deschedules the AP's
/// vCPU a while, and spent only when a check fails.
pub(super) const AWAY_US: u64 = 10_000_000;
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
    flush(h, child, index, id);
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

/// VP 0's remote TLB flush of every VP, a call that hv serves, while VP 1 counts on the AP, which
/// stops once that run ended. The flush brings VP 1 no event, so only hv's kick ends the run. hv
/// also returns from the call only once the run ended, but the check can't tell: VP 1 stops
/// counting at the kick, before the BSP looks. If hv doesn't kick the AP, the BSP waits in hv until
/// VP 1 gives up, which ends VP 1's run with an exit, unless hv's watchdog stops hv first, as under
/// VT-x on WHPX, where the idle APs' HLTs exit to hv, which then checks it.
fn flush(h: &mut Harness, child: u64, index: usize, id: u32) {
    let page = guest::HYPERCALL_PAGE << HypercallMsr::PAGE_SHIFT | HypercallMsr::ENABLE;
    let enabled = set_vp_registers(child, 0, &[(RegisterName::HYPERCALL, page, 0)]);
    let call = u64::from(TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_SPACE.0) | Control::FAST;
    let flags = FlushFlags::ALL_PROCESSORS | FlushFlags::ALL_VIRTUAL_ADDRESS_SPACES;
    let mut result = None;
    let mut stopped = 0;
    let outcome = away(child, index, id, guest::spin(), || {
        ABORT.store(true, Ordering::Release);
        RUN[0].set_rip((CODE << 12 | guest::call()) as u64);
        RUN[0].set_gp([(1, call), (2, 0), (8, flags)]);
        let exited = dispatch(child, 0) == Ok(DispatchOutcome::EXIT);
        stopped = count();
        result = exited.then(|| RUN[0].complete(PORT, 2)).flatten();
        result == Some(0)
    });
    h.check(
        format_args!(
            "a VP's remote TLB flush, which hv serves, ends the run of a VP that runs on another \
             CPU INTERRUPTED, and that VP counts no further once the call returned (the call's \
             result: {result:?}, the VP's: {outcome:?})"
        ),
        enabled == Status::SUCCESS
            && outcome == Some(Ok(DispatchOutcome::INTERRUPTED))
            && interrupted()
            && count() == stopped,
    );
}

/// Has VP 1 run from `entry`, the offset of its code in its code segment, on the AP with mailbox
/// `index` and the x2APIC ID `id`, and once the AP took its call's IPI and VP 1 counted on for
/// [`QUIET_US`] in one run, runs `notify` on the BSP, which makes hv end that run. Returns the
/// outcome of the AP's last dispatch, or nothing if a step failed or the run didn't end in time.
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
    on_ap(child, index, id, || steady() && notify())
}

/// Whether VP 1 counts on the AP, and then on for [`QUIET_US`] in one run, the control. From then
/// on, `interrupted` says whether a run of VP 1 ended.
pub(super) fn steady() -> bool {
    if !counts(0, 1) {
        return false;
    }
    ENDED.store(0, Ordering::Release);
    WATCHED.store(true, Ordering::Release);
    let quiet = counts(QUIET_US, QUIET_COUNT) && !interrupted();
    if !quiet {
        println!("stage_b: control failed: VP 1 didn't count on in one run before hv's kick");
    }
    quiet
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
    let ended = post(child, index, id)? && meanwhile() && smp::done(index, AWAY_US);
    if !ended {
        stop(id);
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

/// Has the AP with mailbox `index` and the x2APIC ID `id` dispatch VP 1 (`run_away`), and returns
/// whether it took its call's IPI in time, or nothing if it doesn't listen.
pub(super) fn post(child: u64, index: usize, id: u32) -> Option<bool> {
    AWAY[0].store(child, Ordering::Release);
    ABORT.store(false, Ordering::Release);
    WATCHED.store(false, Ordering::Release);
    ENDED.store(0, Ordering::Release);
    let taken = irq::taken(id);
    smp::post(index, id, run_away)?;
    Some(time::wait_for(AWAY_US, || irq::taken(id) != taken))
}

/// Ends VP 1's run on the AP with the x2APIC ID `id` with an IPI of the BSP's, after which the AP
/// stops. Returns whether the IPI went out.
pub(super) fn stop(id: u32) -> bool {
    ABORT.store(true, Ordering::Release);
    // SAFETY: the IPI only ends VP 1's run, and runs the AP's interrupt handler.
    unsafe { apic::send(id, irq::VECTOR as u32) }.is_ok()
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
        if outcome == Ok(DispatchOutcome::INTERRUPTED) && WATCHED.load(Ordering::Acquire) {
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
    let exited = outcome == Some(Ok(DispatchOutcome::EXIT)) && interrupted();
    exited
        .then(|| RUN[1].complete(PORT, 2))
        .flatten()
        .map(|al| al as u8)
}

/// Whether a run of VP 1 on the AP returned INTERRUPTED since the BSP set [`WATCHED`]: by itself,
/// before the BSP makes hv notify the AP, and through hv's kick after that.
pub(super) fn interrupted() -> bool {
    ENDED.load(Ordering::Acquire) > 0
}

/// Whether VP 1 counts on the AP for `us` microseconds and `times` times, at least. The BSP waits
/// [`AWAY_US`] longer at most for the count.
fn counts(us: u64, times: u32) -> bool {
    let start = count();
    time::delay(us).is_ok() && time::wait_for(AWAY_US, || count().wrapping_sub(start) >= times)
}

/// VP 1's count, which VP 1 may be raising on the AP as the BSP reads it.
pub(super) fn count() -> u32 {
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
