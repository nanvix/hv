// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root against VPs that are kicked without end (docs/architecture/vlapic.md, "IPIs and kicks").
//! For each IPI to a VP that runs on another CPU, hv kicks that CPU, whose root has nothing to do
//! about it. So hv may handle the kicks without the root (#2892), but not keep the CPU from it.
//!
//! VP 0 runs on an AP, and sends VP 1 an IPI over and over, while VP 1 counts on another AP. Then
//! each of them sends the other one IPIs. The case checks that, meanwhile:
//! - the root's interrupts, one after the other, and its NMI reach each AP that's kicked;
//! - at last, the root's INIT resets VP 1's AP, which a SIPI then starts again.
//!
//! It also checks, as a control, that the kicks go on after that ([`Runner::go_on`]).

use core::hint;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

use hv_abi::hypercall::Status;
use hv_abi::vp::DispatchOutcome;

use super::guest::{self, QUIET};
use super::init::ICR;
use super::kicks::{AWAY_US, count};
use super::root::stopped;
use super::{CODE, RUN, live, resume, tsc_frequency};
use crate::child::dispatch;
use crate::harness::Harness;
use crate::smp::{Sequence, Trampoline};
use crate::{apic, irq, nmi, smp, time, x86};

/// The child, for the APs, and whether they stop.
static CHILD: AtomicU64 = AtomicU64::new(0);
static STOP: AtomicBool = AtomicBool::new(false);
/// How many runs of each VP returned INTERRUPTED.
static RETURNS: [AtomicU32; 2] = [const { AtomicU32::new(0) }; 2];
/// How many kicks must come for the case to say that they go on.
const KICKS: u32 = 100;
/// How many interrupts of the root's an AP must take, one after the other.
const INTERRUPTS: u32 = 100;
/// How long the BSP waits for an AP to take its NMI before it sends it again, in microseconds, and
/// how often it does. hv's kick absorbs an NMI of the root's that arrives with it, an accepted cost
/// (docs/architecture/vlapic.md).
const RESEND_US: u64 = 100_000;
const RESENDS: u32 = 100;

pub(super) fn run(h: &mut Harness, child: u64) {
    let mut aps = smp::listeners();
    let (Some(one), Some(zero)) = (aps.next(), aps.next()) else {
        h.skip(
            "the root reaches the CPUs of VPs that are kicked without end",
            "fewer than two APs halt with interrupts on",
        );
        return;
    };
    let one = Runner::new(1, one);
    let zero = Runner::new(0, zero);
    let Some(trampoline) = Trampoline::new(h.env(), h.boot()) else {
        h.check("an AP trampoline gets a page below 1 MiB", false);
        return;
    };
    CHILD.store(child, Ordering::Release);
    let slowest = begin(child, &one, &zero, guest::target()).then(|| one.reached());
    let ended = end(&[&one, &zero]);
    h.check(
        format_args!(
            "while another VP kicks a VP without end, the root's interrupts and its NMI reach the \
             VP's CPU (the slowest interrupt, in microseconds: {slowest:?})"
        ),
        slowest.flatten().is_some() && ended,
    );
    let slowest =
        begin(child, &one, &zero, guest::volley()).then(|| [one.reached(), zero.reached()]);
    let ended = end(&[&one, &zero]);
    h.check(
        format_args!(
            "while two VPs kick each other without end, the root's interrupts and its NMI reach \
             both CPUs (the slowest interrupts, in microseconds: {slowest:?})"
        ),
        slowest.is_some_and(|slowest| slowest.iter().all(Option::is_some)) && ended,
    );
    let started = begin(child, &one, &zero, guest::target()) && one.restarts(&trampoline);
    // Should VP 1's AP not start again, it may be anywhere, so the case doesn't wait for it.
    let ended = end(&[&zero]);
    let listens = started && {
        smp::forget(one.index);
        smp::listen(one.index, one.id, AWAY_US)
    };
    h.check(
        "while another VP kicks a VP without end, the root's INIT resets the VP's CPU, which a SIPI \
         then starts again",
        listens && ended,
    );
}

/// Has AP `one` run VP 1 from `entry`, and AP `zero` VP 0, which kicks it, and returns whether the
/// kicks go on.
fn begin(child: u64, one: &Runner, zero: &Runner, entry: usize) -> bool {
    STOP.store(false, Ordering::Release);
    RUN[0].set_rip((CODE << 12 | guest::barrage()) as u64);
    // A fixed IPI to VP 1's x2APIC ID.
    RUN[0].set_gp([(0, 0x4000 | u64::from(QUIET)), (1, ICR), (2, 1)]);
    resume(child, entry) == Status::SUCCESS && one.post() && zero.post() && one.go_on()
}

/// Ends the runs of the VPs on the APs of `runners`, each by an IPI of the BSP's, and returns
/// whether the APs are done.
fn end(runners: &[&Runner]) -> bool {
    STOP.store(true, Ordering::Release);
    runners.iter().fold(true, |ended, runner| {
        let sent = runner.interrupt();
        smp::join(runner.index, runner.call(), AWAY_US) && sent && ended
    })
}

/// An AP that runs a VP of the child's.
struct Runner {
    vp: usize,
    /// The AP's mailbox, and its x2APIC ID.
    index: usize,
    id: u32,
}

impl Runner {
    fn new(vp: usize, (index, id): (usize, u32)) -> Self {
        Self { vp, index, id }
    }

    /// What the AP runs.
    fn call(&self) -> fn() {
        [|| drive(0), || drive(1)][self.vp]
    }

    /// Has the AP run its VP, and returns whether it listens.
    fn post(&self) -> bool {
        smp::post(self.index, self.id, self.call()).is_some()
    }

    /// Sends the AP an interrupt of the root's.
    fn interrupt(&self) -> bool {
        // SAFETY: the IPI only ends a VP's run, and runs the AP's interrupt handler.
        unsafe { apic::send(self.id, irq::VECTOR as u32) }.is_ok()
    }

    /// Whether [`KICKS`] more kicks come to the AP. For each, VP 1's run ends, or VP 1 takes the IPI
    /// in the same run. VP 0 keeps its interrupts off and takes none, so the case looks at what VP 1
    /// sent it, once each time that it counts.
    fn go_on(&self) -> bool {
        let taken = [guest::COUNT, guest::TOOK][self.vp];
        let kicks = || {
            RETURNS[self.vp]
                .load(Ordering::Acquire)
                .wrapping_add(live(taken))
        };
        let before = kicks();
        time::wait_for(AWAY_US, || kicks().wrapping_sub(before) >= KICKS)
    }

    /// Whether the root's interrupts and its NMI reach the AP, and the kicks go on after that: the
    /// longest that an interrupt took, in microseconds.
    fn reached(&self) -> Option<u64> {
        let mut slowest = 0;
        for _ in 0..INTERRUPTS {
            let (before, sent) = (irq::taken(self.id), x86::rdtsc());
            if !self.interrupt() || !time::wait_for(AWAY_US, || irq::taken(self.id) != before) {
                return None;
            }
            slowest = slowest.max(x86::rdtsc().wrapping_sub(sent));
        }
        let before = nmi::taken(self.id);
        let taken = (0..RESENDS).any(|_| {
            // SAFETY: an NMI only runs the AP's NMI handler.
            unsafe { apic::send(self.id, apic::NMI) }.is_ok()
                && time::wait_for(RESEND_US, || nmi::taken(self.id) != before)
        });
        (taken && self.go_on()).then(|| slowest.saturating_mul(1_000_000) / tsc_frequency().max(1))
    }

    /// Whether the root's INIT resets the AP, which then waits for a SIPI, and a SIPI starts it at
    /// `trampoline`. VP 1, which it ran, stops.
    fn restarts(&self, trampoline: &Trampoline) -> bool {
        trampoline.prepare(self.index, self.id);
        trampoline.signal(Sequence::Init)
            && time::wait_for(AWAY_US, || stopped(CHILD.load(Ordering::Acquire), count))
            && trampoline.starts() == 0
            && trampoline.signal(Sequence::Sipi)
            && smp::reached(self.index, smp::ONLINE, AWAY_US)
            && trampoline.starts() == 1
    }
}

/// An AP's half of the case: it dispatches VP `vp` until the BSP stops it, as hvdrv's run loop does.
/// After each run that ends INTERRUPTED, it takes the interrupt that ended it, if one did. The BSP
/// sets [`STOP`] before its last IPI, so no run begins once the AP took that one.
fn drive(vp: usize) {
    let child = CHILD.load(Ordering::Acquire);
    while !STOP.load(Ordering::Acquire)
        && dispatch(child, vp as u64) == Ok(DispatchOutcome::INTERRUPTED)
    {
        RETURNS[vp].fetch_add(1, Ordering::AcqRel);
        x86::sti();
        hint::spin_loop();
        x86::cli();
    }
}
