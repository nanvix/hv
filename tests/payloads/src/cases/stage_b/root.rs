// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's own NMI, SIPI, and INIT to a CPU that runs a child's VP (docs/architecture/boot.md,
//! "AP start"). hv owes each to that CPU's root vCPU, so each has to end the VP's run, unlike an
//! event of the VP's own (#2892). VP 1 counts on `kicks`' AP, without an exit, so nothing else would
//! take the CPU back to the root before the case gives up. The BSP then sends the AP:
//! - an NMI: the run ends INTERRUPTED, and the AP takes the NMI once;
//! - a SIPI: the run ends INTERRUPTED, but the AP, which waits for none, ignores it, and dispatches
//!   VP 1 again;
//! - an INIT: VP 1 stops, and the AP, which it resets inside its DispatchVp, waits for a SIPI;
//! - a SIPI, which starts the AP again. VP 1 then runs on there, from where the INIT stopped it.

use core::sync::atomic::Ordering;

use hv_abi::hypercall::Status;
use hv_abi::register::RegisterName;
use hv_abi::vp::DispatchOutcome;

use super::kicks::{ABORT, AWAY_US, QUIET_US, away, count, interrupted, on_ap, post, steady, stop};
use super::{guest, resume};
use crate::child::vp_register;
use crate::harness::Harness;
use crate::smp::{Sequence, Trampoline};
use crate::{apic, nmi, smp, time};

/// Returns whether the AP listens again at the end.
pub(super) fn run(h: &mut Harness, child: u64) -> bool {
    let what = "the root's NMI, SIPI, and INIT reach a CPU that runs a VP";
    let Some((index, id)) = smp::listener() else {
        h.skip(what, "no AP halts with interrupts on");
        return false;
    };
    let Some(trampoline) = Trampoline::new(h.env(), h.boot()) else {
        h.check("an AP trampoline gets a page below 1 MiB", false);
        return false;
    };
    take_nmi(h, child, index, id);
    restart(h, child, index, id, &trampoline)
}

/// The BSP's NMI, while VP 1 counts on the AP, which stops once that run ended.
fn take_nmi(h: &mut Harness, child: u64, index: usize, id: u32) {
    let before = nmi::taken(id);
    let outcome = away(child, index, id, guest::spin(), || {
        ABORT.store(true, Ordering::Release);
        // SAFETY: an NMI only runs the AP's NMI handler.
        unsafe { apic::send(id, apic::NMI) }.is_ok()
    });
    let taken = nmi::taken(id).wrapping_sub(before);
    h.check(
        format_args!(
            "the root's NMI to a CPU that runs a VP ends that run INTERRUPTED, and the CPU takes it \
             once (the VP's: {outcome:?}, taken: {taken})"
        ),
        outcome == Some(Ok(DispatchOutcome::INTERRUPTED)) && interrupted() && taken == 1,
    );
}

/// The BSP's SIPI, then its INIT, each while VP 1 counts on the AP, then the SIPI that starts the AP
/// again, at `trampoline`. A check that fails ends the case, since the AP may then be anywhere.
/// Returns whether the AP listens again.
fn restart(h: &mut Harness, child: u64, index: usize, id: u32, trampoline: &Trampoline) -> bool {
    let counts = resume(child, guest::spin()) == Status::SUCCESS
        && post(child, index, id) == Some(true)
        && steady();
    trampoline.prepare(index, id);
    let ignored = counts
        && trampoline.signal(Sequence::Sipi)
        && time::wait_for(AWAY_US, interrupted)
        && steady()
        && trampoline.starts() == 0;
    h.check(
        "the root's SIPI to a CPU that runs a VP ends that run INTERRUPTED, and the CPU, which \
         waits for none, dispatches the VP again",
        ignored,
    );
    if !ignored {
        return false;
    }
    let waits = trampoline.signal(Sequence::Init)
        && time::wait_for(AWAY_US, || stopped(child, count))
        && trampoline.starts() == 0;
    // VP 1 was counting, so its RIP is past its entry, unless hv lost its state.
    let left = place(child);
    let kept = left.is_ok_and(|rip| rip > guest::spin() as u64);
    h.check(
        "the root's INIT to a CPU that runs a VP stops the VP, and the CPU waits for a SIPI",
        waits,
    );
    if !waits {
        return false;
    }
    let started = trampoline.signal(Sequence::Sipi)
        && smp::reached(index, smp::ONLINE, AWAY_US)
        && trampoline.starts() == 1;
    h.check("a SIPI then starts that CPU at its page", started);
    if !started {
        return false;
    }
    smp::forget(index);
    let listens = smp::listen(index, id, AWAY_US);
    let outcome = on_ap(child, index, id, || steady() && stop(id));
    h.check(
        format_args!(
            "the VP that the INIT stopped runs on, on the CPU that started again (the VP's: \
             {outcome:?}, its RIP after the INIT: {left:x?})"
        ),
        kept && listens && outcome == Some(Ok(DispatchOutcome::INTERRUPTED)),
    );
    listens && outcome.is_some()
}

/// Whether VP 1 has stopped: no CPU runs it, and `progress`, such as its count, stays the same for
/// [`QUIET_US`]. The count alone would also stand still while a nested host doesn't run the AP's vCPU.
pub(super) fn stopped(child: u64, progress: impl Fn() -> u32) -> bool {
    let before = progress();
    place(child).is_ok()
        && time::delay(QUIET_US).is_ok()
        && progress() == before
        && place(child).is_ok()
}

/// VP 1's RIP, which hv gives only while no CPU runs VP 1.
fn place(child: u64) -> Result<u64, Status> {
    vp_register(child, 1, RegisterName::RIP)
}
