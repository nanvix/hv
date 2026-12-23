// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root against VPs that are kicked without end (docs/architecture/vlapic.md, "IPIs and kicks").
//! For each IPI to a VP that runs on another CPU, hv kicks that CPU, whose root has nothing to do
//! about it. So hv may handle the kicks without the root (#2892), but not keep the CPU from it.
//!
//! VP 0 runs on an AP, and sends VP 1 an IPI over and over, while VP 1 counts on another AP. Then
//! the two send each other IPIs, in turns. The case checks that, meanwhile:
//! - the root's interrupts, one after the other, and its NMI reach each AP that's kicked;
//! - at last, the root's INIT resets VP 1's AP, which a SIPI then starts again.
//!
//! Whatever ends VP 1's run lets the root's NMI and INIT through. Today, each kick's exit does. Once a
//! run goes on after a kick, that takes hv's look for what it owes the root, which `root` tests by
//! itself, its bound on a run, or an entry that a kick holds back. So the case shows that they get
//! through, not by which way.
//!
//! As a control, the kicks go on after that ([`Runner::kicks`]). Where both VPs send, that takes the
//! turns: a kick that comes while hv prepares a VP's entry holds the entry back, so if VP 0 waited for
//! nothing, it could hold back most of VP 1's entries (#2892). The checks say what the VPs did.

use core::hint;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

use hv_abi::hypercall::Status;
use hv_abi::vp::DispatchOutcome;

use super::guest::{self, QUIET};
use super::init::ICR;
use super::kicks::AWAY_US;
use super::root::stopped;
use super::{CODE, DATA, RUN, SHARED, live, resume, tsc_frequency};
use crate::child::dispatch;
use crate::harness::Harness;
use crate::smp::{Sequence, Trampoline};
use crate::{apic, irq, nmi, smp, time, x86};

/// The child, for the APs, and whether they stop.
static CHILD: AtomicU64 = AtomicU64::new(0);
static STOP: AtomicBool = AtomicBool::new(false);
/// How many runs of each VP returned INTERRUPTED since the storm began.
static RETURNS: [AtomicU32; 2] = [const { AtomicU32::new(0) }; 2];
/// How much [`Runner::kicks`] must grow for the case to say that the kicks go on. On a slow nested
/// host, a kick takes milliseconds.
const KICKS: u32 = 20;
/// How many interrupts of the root's an AP must take, one after the other.
const INTERRUPTS: u32 = 100;
/// How long the BSP waits for an AP to take its NMI before it sends it again, in microseconds, and
/// how often it sends it. hv's kick absorbs an NMI of the root's that arrives with it, an accepted
/// cost (docs/architecture/vlapic.md).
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
    let reached = begin(child, &one, &zero, false).then(|| one.reached(false));
    let tally = tally();
    let ended = end(&[&one, &zero]);
    h.check(
        format_args!(
            "while another VP kicks a VP without end, the root's interrupts and its NMI reach the \
             VP's CPU (the slowest interrupt, in microseconds, and the NMIs sent: {reached:?}; \
             VP 0's IPIs, VP 1's count and IPIs taken, and both VPs' returns: {tally:?})"
        ),
        matches!(reached, Some(Ok(_))) && ended,
    );
    let reached = begin(child, &one, &zero, true).then(|| [one.reached(true), zero.reached(true)]);
    let tally = self::tally();
    let ended = end(&[&one, &zero]);
    h.check(
        format_args!(
            "while two VPs kick each other without end, the root's interrupts and its NMI reach \
             both CPUs (the slowest interrupt, in microseconds, and the NMIs sent: {reached:?}; \
             VP 0's IPIs, VP 1's IPIs and IPIs taken, and both VPs' returns: {tally:?})"
        ),
        matches!(reached, Some([Ok(_), Ok(_)])) && ended,
    );
    let started = begin(child, &one, &zero, false) && one.restarts(child, &trampoline);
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

/// Has AP `one` run VP 1, and AP `zero` VP 0, which sends VP 1 IPIs, or each sends the other one, in
/// turns, if `both`. Returns whether VP 1's kicks go on.
fn begin(child: u64, one: &Runner, zero: &Runner, both: bool) -> bool {
    STOP.store(false, Ordering::Release);
    for returns in &RETURNS {
        returns.store(0, Ordering::Release);
    }
    for count in [guest::SENT, guest::COUNT, guest::TOOK] {
        SHARED.write(DATA, (count, 0u32.to_le_bytes()));
    }
    RUN[0].set_rip((CODE << 12 | guest::barrage()) as u64);
    // A fixed IPI to VP 1's x2APIC ID, and whether VP 0 takes turns with VP 1.
    let ipi = 0x4000 | u64::from(QUIET);
    RUN[0].set_gp([(0, ipi), (1, ICR), (2, 1), (3, u64::from(both))]);
    let entry = if both {
        guest::volley()
    } else {
        guest::target()
    };
    resume(child, entry) == Status::SUCCESS && one.post() && zero.post() && one.go_on(both)
}

/// What the VPs did since the storm began: the IPIs that VP 0 sent, VP 1's count, the IPIs that VP 1
/// took, and the runs of VP 0 and of VP 1 that returned INTERRUPTED.
fn tally() -> [u32; 5] {
    let returns = |vp: usize| RETURNS[vp].load(Ordering::Acquire);
    let [sent, counted, took] = [guest::SENT, guest::COUNT, guest::TOOK].map(live);
    [sent, counted, took, returns(0), returns(1)]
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

    /// A count that the IPIs to the AP's VP raise, where both VPs send if `both`. hv kicks the AP for
    /// each one while the VP runs, even if its vector already waits there. Where VP 0 alone sends, the
    /// count would stand still without the kicks. Where both do, it wouldn't, since each VP's own ICR
    /// writes are exits too, and hv injects an IPI that waits at the entry after one. The count stands
    /// still once either AP no longer runs its VP.
    fn kicks(&self, both: bool) -> u32 {
        let [_, counted, took, _, returns] = tally();
        match (self.vp, both) {
            // VP 0 keeps its interrupts off and takes none, so this counts what VP 1 sends it: one
            // each time that VP 1 counts, once VP 0 has sent as many.
            (0, _) => counted,
            // VP 1's own ICR writes end its runs too, after enough of them, so the returns don't count.
            (_, true) => took,
            // VP 0's IPI ends VP 1's run, or VP 1 takes it, or both, which counts twice.
            (_, false) => took.wrapping_add(returns),
        }
    }

    /// Whether the kicks to the AP go on: [`Self::kicks`] grows by [`KICKS`].
    fn go_on(&self, both: bool) -> bool {
        let before = self.kicks(both);
        time::wait_for(AWAY_US, || self.kicks(both).wrapping_sub(before) >= KICKS)
    }

    /// Whether the root's interrupts and its NMI reach the AP, and the kicks go on after that: the
    /// longest that an interrupt took, in microseconds, and how many NMIs the BSP sent until the AP
    /// took one, or the step that failed. hv passes on no more NMIs than the root sent, so none of its
    /// kicks (docs/architecture/root-partition.md).
    fn reached(&self, both: bool) -> Result<(u64, u32), &'static str> {
        const EXTRA: &str = "an NMI came that the root didn't send";
        let before = nmi::taken(self.id);
        let mut slowest = 0;
        for _ in 0..INTERRUPTS {
            let (before, sent) = (irq::taken(self.id), x86::rdtsc());
            if !self.interrupt() || !time::wait_for(AWAY_US, || irq::taken(self.id) != before) {
                return Err("an interrupt didn't come");
            }
            slowest = slowest.max(x86::rdtsc().wrapping_sub(sent));
        }
        if nmi::taken(self.id) != before {
            return Err(EXTRA);
        }
        let nmis = (1..=RESENDS).find(|_| {
            // SAFETY: an NMI only runs the AP's NMI handler.
            unsafe { apic::send(self.id, apic::NMI) }.is_ok()
                && time::wait_for(RESEND_US, || nmi::taken(self.id) != before)
        });
        let nmis = nmis.ok_or("the NMI didn't come")?;
        if !self.go_on(both) {
            return Err("the kicks ended");
        }
        if nmi::taken(self.id).wrapping_sub(before) > nmis {
            return Err(EXTRA);
        }
        let slowest = slowest.saturating_mul(1_000_000) / tsc_frequency().max(1);
        Ok((slowest, nmis))
    }

    /// Whether the root's INIT resets the AP, which ran VP 1 of `child` and then waits for a SIPI,
    /// and a SIPI starts it at `trampoline`.
    fn restarts(&self, child: u64, trampoline: &Trampoline) -> bool {
        // Where VP 0 keeps VP 1 from running, only its returns go on.
        let progress = || {
            let [_, counted, _, _, returns] = tally();
            counted.wrapping_add(returns)
        };
        trampoline.prepare(self.index, self.id);
        trampoline.signal(Sequence::Init)
            && time::wait_for(AWAY_US, || stopped(child, progress))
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
