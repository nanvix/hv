// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT and SIPI to a VP on another CPU (docs/abi.md, "Stage B"; docs/architecture/vlapic.md, "IPIs
//! and kicks" and "INIT and SIPI"), which a guest sends to restart a CPU that isn't parked, as in a
//! kexec after a crash or a firmware reset. VP 0 runs on the BSP, and `kicks`' AP makes every
//! dispatch of VP 1. VP 0's INIT finds VP 1 on the AP in one of these ways:
//! - VP 1 counts there, and the INIT ends that run INTERRUPTED: hv kicks the AP, and finds the INIT
//!   before it enters VP 1 again. The AP stops then, and the INIT waits, latched, with VP 1 as it
//!   was;
//! - VP 1 halted there, so its dispatch returned HALTED. VP 0's dispatch ends INTERRUPTED, with VP 1
//!   in its wake set, and the INIT waits likewise;
//! - VP 1 counts there, VP 0 sends two INITs in a row, and the AP dispatches VP 1 again at once, as
//!   hvdrv does, so the second INIT finds VP 1 as the first did, or waiting for a SIPI;
//! - VP 1 waits for a SIPI there, after an earlier INIT of VP 0's found it counting. VP 0's
//!   dispatch ends INTERRUPTED, with VP 1 in its wake set, and the second INIT waits likewise.
//!
//! Each time, VP 1's next dispatch on the AP must then return HALTED, with INIT's values in VP 1's
//! registers and vLAPIC, and VP 0's SIPI must start VP 1 on the AP, at the page that it names: of
//! the two copies of its code, the one that VP 1 didn't run in before the INIT.
//!
//! A VMM may also save and restore VP 1 while both wait (`saved`): it reads them from hv's own
//! register, and writes them back after VP 1's activity, whose write clears them.
//!
//! Every wait ends, as `kicks`' do, so a kick that hv loses fails its check within 10 s.

use core::sync::atomic::Ordering;

use hv_abi::hypercall::{CallCode, Status};
use hv_abi::register::{LatchedInitSipi, RegisterName};
use hv_abi::vp::{DispatchOutcome, WakeSet};

use super::guest::{self, ASSERTED, FAR};
use super::kicks::{ABORT, away, interrupted, on_ap};
use super::{
    APIC_STATE, CLASS, CODE, CODE_COPY, DATA, IRR, KNOWN, MARKER, PML4, RUN, SHARED, SIGNATURE,
    WAITS_FOR_SIPI, assert_interrupt, only, read_state, resume, started, state, woke,
};
use crate::child::{dispatch, set_vp_registers, vp_register};
use crate::harness::Harness;
use crate::{hypercall, smp};

/// The ICR's MSR, and the IPIs that VP 0 writes there: INIT, and a SIPI, but for its page.
pub(super) const ICR: u64 = 0x830;
pub(super) const INIT: u64 = 0x4500;
pub(super) const SIPI: u64 = 0x4600;
/// The registers that the BSP sets for VP 1 before an INIT, with their values before and after it.
/// INIT keeps CR0's CD and NW, which are clear here, where a reset would set them. CR4 holds MCE,
/// which hv keeps set where the VP runs, whatever the VP reads.
const SET: [(RegisterName, u64, u64); 9] = [
    (RegisterName::RBX, MARKER, 0),
    (RegisterName::RBP, MARKER, 0),
    (RegisterName::R15, MARKER, 0),
    (RegisterName::CR0, 0x12, 0x10),
    (RegisterName::CR2, MARKER, 0),
    (RegisterName::CR3, (PML4 as u64) << 12, 0),
    (RegisterName::CR4, 1 << 6, 0),
    (RegisterName::CR8, CLASS, 0),
    (RegisterName::DR0, MARKER, 0),
];
/// What INIT leaves in the registers that VP 1's own code changes, as the low and high quadwords:
/// RDX holds the signature that VP 1's CPUID table reports, IA32_APIC_BASE stays, in x2APIC mode,
/// and VP 1's activity is that of a VP that waits for a SIPI.
const LEFT: [(RegisterName, u64, u64); 9] = [
    (RegisterName::RCX, 0, 0),
    (RegisterName::RDX, SIGNATURE as u64, 0),
    (RegisterName::RSP, 0, 0),
    (RegisterName::RIP, 0xfff0, 0),
    (RegisterName::RFLAGS, 2, 0),
    (RegisterName::CS, 0xffff_0000, 0x009b_f000_0000_ffff),
    (RegisterName::APIC_BASE, 0xfee0_0c00, 0),
    (RegisterName::TSC_DEADLINE, 0, 0),
    (RegisterName::INTERNAL_ACTIVITY_STATE, WAITS_FOR_SIPI, 0),
];
/// The internal activity state of a halted VP.
const HALTED: u64 = 2;
/// The SVR after INIT, with the APIC software-disabled; and an LVT entry then, masked, and how many
/// there are from the timer's on.
const DISABLED: u32 = 0xff;
const MASKED: u32 = 1 << 16;
const LVT_ENTRIES: usize = 6;

/// The AP that dispatches VP 1: its mailbox, and its x2APIC ID.
type Ap = (usize, u32);

pub(super) fn run(h: &mut Harness, child: u64) {
    let Some(ap) = smp::listener() else {
        h.skip(
            "a VP on another CPU takes an INIT, and a SIPI starts it there",
            "no AP halts with interrupts on",
        );
        return;
    };
    // VP 1's code sets its deadline far ahead wherever a SIPI starts it, for the next INIT to disarm.
    // `kicks` left one set for the first.
    SHARED.write(DATA, (guest::DELAY, (u64::from(FAR) << 32).to_le_bytes()));
    let what = "an INIT to a VP that runs on another CPU";
    running(h, child, ap, what);
    restart(h, child, ap, what, CODE_COPY);
    let what = "an INIT to a VP that halted on another CPU";
    halted(h, child, what);
    restart(h, child, ap, what, CODE);
    let what = "two INITs in a row to a VP that runs on another CPU";
    twice(h, child, ap, what);
    restart(h, child, ap, what, CODE_COPY);
    let what = "a second INIT to a VP that waits for a SIPI on another CPU";
    again(h, child, ap, what);
    restart(h, child, ap, what, CODE);
    saved(h, child);
}

/// A save and a restore of VP 1 while VP 0's INIT and SIPI wait for its next dispatch, which the
/// BSP makes. VP 1 is active, so the SIPI starts it only if the INIT came back too. Then a SIPI
/// alone, which starts nothing in a VP that's active: VP 1 goes on with its timer's code, and
/// halts.
fn saved(h: &mut Harness, child: u64) {
    let active = (RegisterName::INTERNAL_ACTIVITY_STATE, 0, 0);
    let latched = |value| (RegisterName::LATCHED_INIT_SIPI, value, 0);
    let read = || vp_register(child, 1, RegisterName::LATCHED_INIT_SIPI);
    let set = |registers: &[(RegisterName, u64, u64)]| {
        set_vp_registers(child, 1, registers) == Status::SUCCESS
    };
    let sipi =
        |page: usize| LatchedInitSipi::SIPI as u64 | (page as u64) << LatchedInitSipi::VECTOR_SHIFT;
    let both = LatchedInitSipi::INIT as u64 | sipi(CODE_COPY);

    let ready = prepare(child) && set(&[active]) && read() == Ok(0);
    let sent = [INIT, SIPI | CODE_COPY as u64].into_iter().all(|ipi| {
        send(ipi, false);
        matches!(
            dispatch(child, 0),
            Ok(DispatchOutcome::EXIT | DispatchOutcome::INTERRUPTED)
        )
    });
    let found = read();
    let cleared = set(&[active]) && read() == Ok(0);
    let restored = set(&[active, latched(both)]) && read() == Ok(both);
    h.check(
        format_args!(
            "an INIT and a SIPI that wait for a VP's next dispatch read as hv's own register shows \
             them, a write of the VP's activity clears them, and one of the register after it puts \
             them back (read: {found:x?})"
        ),
        ready && sent && found == Ok(both) && cleared && restored,
    );
    let outcome = dispatch(child, 1);
    h.check(
        format_args!(
            "the restored INIT and SIPI start the VP at its next dispatch, in real mode at the \
             SIPI's page (the VP's: {outcome:?})"
        ),
        started(outcome, CODE_COPY) && read() == Ok(0),
    );
    // As after `restart`, VP 1's code there sets its APIC up again, which the later cases need.
    let halts = dispatch(child, 1) == Ok(DispatchOutcome::HALTED);
    let goes_on = resume(child, guest::timer()) == Status::SUCCESS;
    let alone = halts && goes_on && set(&[latched(sipi(CODE))]);
    let outcome = dispatch(child, 1);
    h.check(
        format_args!(
            "a SIPI alone starts nothing in a VP that doesn't wait for one, and its next dispatch \
             drops it (the VP's: {outcome:?})"
        ),
        alone && outcome == Ok(DispatchOutcome::HALTED) && read() == Ok(0),
    );
    // As `run_away` leaves it: the deadline from before would read as moved in the AP's next call.
    RUN[1].set_armed(RUN[1].control().deadline);
}

/// VP 0's INIT, while VP 1 counts on the AP, which stops once that run ended.
fn running(h: &mut Harness, child: u64, (index, id): Ap, what: &str) {
    let ready = prepare(child);
    let mut sent = None;
    let outcome = away(child, index, id, guest::spin(), || {
        ABORT.store(true, Ordering::Release);
        send(INIT, false);
        sent = Some(dispatch(child, 0));
        sent == Some(Ok(DispatchOutcome::EXIT)) && RUN[0].control().wake == WakeSet::default()
    });
    h.check(
        format_args!(
            "{what} ends that run INTERRUPTED, leaves the VP out of the sender's wake set, and waits \
             for the VP's next dispatch (the sender's: {sent:?}, the VP's: {outcome:?})"
        ),
        ready
            && outcome == Some(Ok(DispatchOutcome::INTERRUPTED))
            && interrupted()
            && unchanged(child),
    );
}

/// VP 0's INIT, once VP 1 halted on the AP, where `restart` left it.
fn halted(h: &mut Harness, child: u64, what: &str) {
    let ready = prepare(child)
        && vp_register(child, 1, RegisterName::INTERNAL_ACTIVITY_STATE) == Ok(HALTED);
    send(INIT, false);
    let woken = woke(child);
    h.check(
        format_args!(
            "{what} ends the sender's dispatch INTERRUPTED, with the VP in its wake set, and waits \
             for the VP's next dispatch"
        ),
        ready && woken && unchanged(child),
    );
}

/// VP 0's two INITs in a row, while VP 1 counts on the AP, which dispatches it again until it takes
/// one. If the second then finds VP 1 waiting for a SIPI, VP 0's wake set names VP 1, which the
/// next dispatch on the AP, `restart`'s, answers as hvdrv's does.
fn twice(h: &mut Harness, child: u64, (index, id): Ap, what: &str) {
    let ready = prepare(child);
    let mut sent = None;
    let outcome = away(child, index, id, guest::spin(), || {
        send(INIT, true);
        sent = Some(dispatch(child, 0));
        let wake = RUN[0].control().wake;
        sent == Some(Ok(DispatchOutcome::EXIT)) && wake == WakeSet::default()
            || sent == Some(Ok(DispatchOutcome::INTERRUPTED)) && wake == only(1)
    });
    h.check(
        format_args!(
            "{what} end that run INTERRUPTED, and a later dispatch of the VP there returns HALTED \
             (the sender's: {sent:?}, the VP's: {outcome:?})"
        ),
        ready && outcome == Some(Ok(DispatchOutcome::HALTED)) && interrupted(),
    );
}

/// VP 0's INIT, while VP 1 counts on the AP, which dispatches it again until it takes that INIT,
/// and then VP 0's second INIT, which so finds VP 1 waiting for a SIPI. The BSP gives VP 1 its
/// registers again in between, for the second INIT to clear.
fn again(h: &mut Harness, child: u64, (index, id): Ap, what: &str) {
    let ready = prepare(child);
    let outcome = away(child, index, id, guest::spin(), || {
        send(INIT, false);
        dispatch(child, 0) == Ok(DispatchOutcome::EXIT)
    });
    let waits = outcome == Some(Ok(DispatchOutcome::HALTED))
        && interrupted()
        && vp_register(child, 1, RegisterName::INTERNAL_ACTIVITY_STATE) == Ok(WAITS_FOR_SIPI);
    let given = give(child);
    send(INIT, false);
    let woken = woke(child);
    h.check(
        format_args!(
            "{what} ends the sender's dispatch INTERRUPTED, with the VP in its wake set, and waits \
             for the VP's next dispatch (after the first INIT, the VP's: {outcome:?})"
        ),
        ready && waits && given && woken && holds(child),
    );
}

/// The rest of VP 1's restart, on the AP, after `what`: its next dispatch, after which it waits for a
/// SIPI, then the one that VP 0's SIPI to guest page `page` starts it at, and then its code there,
/// which sets its APIC up again, and halts.
fn restart(h: &mut Harness, child: u64, (index, id): Ap, what: &str, page: usize) {
    let next = || on_ap(child, index, id, || true);
    let outcome = next();
    let (register, dword) = differs(child);
    h.check(
        format_args!(
            "{what}: the VP's next dispatch there returns HALTED, with INIT's values in the VP's \
             registers and vLAPIC, and it waits for a SIPI (the VP's: {outcome:?}, differs: \
             {register:x?}, {dword:?})"
        ),
        outcome == Some(Ok(DispatchOutcome::HALTED))
            && register.is_none()
            && dword.is_none()
            && RUN[1].control().deadline == 0,
    );
    send(SIPI | page as u64, false);
    let woken = woke(child);
    let outcome = next();
    h.check(
        format_args!(
            "{what}: the sender's SIPI starts the VP there, in real mode at the SIPI's page (woken \
             {woken}, the VP's: {outcome:?})"
        ),
        woken && outcome.is_some_and(|outcome| started(outcome, page)),
    );
    let outcome = next();
    h.check(
        format_args!("{what}: the VP then runs there until it halts (the VP's: {outcome:?})"),
        outcome == Some(Ok(DispatchOutcome::HALTED)),
    );
}

/// Has VP 0's next dispatch send VP 1 `ipi`, twice in a row if `twice`, and then write the port.
pub(super) fn send(ipi: u64, twice: bool) {
    RUN[0].set_rip((CODE << 12 | guest::send(twice)) as u64);
    RUN[0].set_gp([(0, ipi), (1, ICR), (2, 1)]);
}

/// Gives VP 1, whose own code set its vLAPIC up and its deadline far ahead, the registers in
/// [`SET`], and an interrupt that its TPR holds back, for an INIT to clear.
fn prepare(child: u64) -> bool {
    give(child) && assert_interrupt(child, ASSERTED) == Status::SUCCESS
}

/// Gives VP 1 the registers in [`SET`], with their values before an INIT.
fn give(child: u64) -> bool {
    let registers = SET.map(|(name, before, _)| (name, before, 0));
    set_vp_registers(child, 1, &registers) == Status::SUCCESS
}

/// Whether VP 1 holds what `give` gave it still.
fn holds(child: u64) -> bool {
    SET.into_iter()
        .all(|(name, before, _)| vp_register(child, 1, name) == Ok(before))
}

/// Whether VP 1 holds what `prepare` gave it still, and its vLAPIC what its own code did, its
/// deadline among it.
fn unchanged(child: u64) -> bool {
    let read = state(child, CallCode::GET_VP_STATE).then(read_state);
    RUN[1].control().deadline > 1
        && holds(child)
        && read.is_some_and(|read| {
            KNOWN.into_iter().all(|(k, value)| read[k] == value)
                && read[IRR + usize::from(ASSERTED) / 32] == 1 << (ASSERTED % 32)
        })
}

/// The first of VP 1's registers, and of its vLAPIC's doublewords in the `APIC` state, that doesn't
/// hold what INIT leaves there, if one doesn't.
fn differs(child: u64) -> (Option<RegisterName>, Option<usize>) {
    let mut registers = SET
        .into_iter()
        .map(|(name, _, after)| (name, after, 0))
        .chain(LEFT);
    let register = registers.find(|&(name, low, high)| {
        vp_register(child, 1, name) != Ok(low) || hypercall::output(1) != high
    });
    // INIT keeps the ID, the version, and the LDR, and clears everything else but these.
    let [id, version, ldr, (svr, _), (lvt, _)] = KNOWN;
    let mut apic = [0; APIC_STATE as usize / 4];
    for (k, value) in [id, version, ldr, (svr, DISABLED)] {
        apic[k] = value;
    }
    apic[lvt..lvt + LVT_ENTRIES].fill(MASKED);
    let read = state(child, CallCode::GET_VP_STATE).then(read_state);
    let dword = (0..apic.len()).find(|&k| read.is_none_or(|read| read[k] != apic[k]));
    (register.map(|(name, ..)| name), dword)
}
