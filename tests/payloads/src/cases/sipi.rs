// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT and SIPI, which hv delivers to the root's APs through its x2APIC ICR intercept, with each
//! CPU's INIT and SIPI state machine (docs/PLAN.md section 4.3, `root-sipi`). The smp case leaves
//! each AP that ran the cases halted with interrupts off. Each one then gets, in order:
//!
//! - a SIPI, which it ignores, since it isn't waiting for one;
//! - an NMI, which it takes, and halts again;
//! - INIT, after which it waits for a SIPI, silent;
//! - a SIPI to another page, where it starts in the state that INIT left;
//! - Linux's sequence, with INIT de-assert, which restarts it once.
//!
//! Last, INIT-SIPI-SIPI goes to x2APIC IDs that the MADT doesn't list, and must start nothing.
//! Under hv, these include the SMT siblings that it parks, which never become root vCPUs
//! (docs/PLAN.md section 4.2).

use crate::acpi::{self, Acpi, Cpus};
use crate::cmdline::Env;
use crate::harness::Harness;
use crate::smp::{self, InitState, Sequence, Trampoline};
use crate::{apic, nmi, time};

/// How long an AP may take to come online, or to take an NMI, in microseconds.
const ONLINE_US: u64 = 1_000_000;
/// How long a start that shouldn't happen would take to show, in microseconds.
const QUIET_US: u64 = 10_000;
/// The most x2APIC IDs that the MADT doesn't list that get INIT-SIPI-SIPI.
const UNLISTED_MAX: usize = 8;
const UNLISTED: &str = "INIT-SIPI-SIPI to x2APIC IDs absent from the MADT";
/// What INIT leaves (SDM Vol. 3A, Table 12-1): EFLAGS, CR0's ET (and, under hv, NE, which hv
/// keeps set), DR6, and DR7. INIT keeps CR0's CD and NW.
const EFLAGS: u32 = 0x2;
const CR0_ET: u32 = 1 << 4;
const CR0_NE: u32 = 1 << 5;
const CR0_CD_NW: u32 = 3 << 29;
const DR6: u32 = 0xffff_0ff0;
const DR7: u32 = 0x400;
/// IA32_EFER's LME and LMA, IA32_APIC_BASE's BSP flag, x2APIC mode, and global enable, and the
/// SVR that INIT leaves: the APIC software-disabled, with the spurious vector FFh.
const EFER_LONG_MODE: u32 = 1 << 8 | 1 << 10;
const APIC_BSP: u32 = 1 << 8;
const APIC_X2APIC: u32 = 1 << 10 | 1 << 11;
const SVR: u32 = 0xff;

pub fn run(h: &mut Harness) {
    // SAFETY: the RSDP leads to tables in RAM.
    let Ok(acpi) = (unsafe { Acpi::new(acpi::rsdp(h.boot().rsdp)) }) else {
        h.skip("INIT and SIPI", "the ACPI tables are invalid");
        return;
    };
    let (Some(madt), Ok(())) = (acpi.find(b"APIC"), time::init(&acpi)) else {
        h.skip("INIT and SIPI", "there's no MADT, or no PM timer");
        return;
    };
    let bsp = apic::id();
    let cpus = Cpus::new(madt);
    let aps = cpus.ids().iter().filter(|&&id| id != bsp).take(smp::APS);
    // An AP that didn't finish the smp case may still enter its trampoline, which the pages below
    // take over.
    let count = aps.clone().count();
    if !(0..count).all(|index| smp::reached(index, smp::DONE, 0)) {
        h.skip("INIT and SIPI", "an AP didn't run the cases");
        return;
    }
    let (env, boot) = (h.env(), h.boot());
    let pages = Trampoline::new(env, boot).and_then(|first| Some((first.next(env, boot)?, first)));
    let Some((second, first)) = pages else {
        h.check(
            "two AP trampolines get pages below 1 MiB, and the page tables lie below 4 GiB",
            false,
        );
        return;
    };
    // Without an AP, the IDs that the MADT doesn't list still get INIT-SIPI-SIPI: under hv, on a
    // single core of two threads, one is the sibling that hv parks.
    if count == 0 {
        h.skip("INIT and SIPI on the APs", "the MADT lists no AP");
    }
    for (index, &id) in aps.enumerate() {
        if !probe(h, index, id, &first, &second) {
            h.skip(
                "the remaining APs",
                "an AP didn't end up back in its halt loop, so the trampolines aren't safe to reuse",
            );
            return;
        }
    }
    let listed = Cpus::listed(madt);
    if count < smp::APS && listed.complete() {
        unlisted(h, listed.ids(), count, &first);
    } else {
        h.skip(
            UNLISTED,
            "the MADT lists more processors than the payload keeps",
        );
    }
}

/// Sends INIT-SIPI-SIPI to the x2APIC IDs up to one past the highest in `listed`, every processor
/// that the MADT lists, that aren't in it, and checks that none starts. A start would take mailbox
/// `index`, which no AP has.
fn unlisted(h: &mut Harness, listed: &[u32], index: usize, trampoline: &Trampoline) {
    let end = listed.iter().max().map_or(0, |&max| max.saturating_add(1));
    let ids = (0..=end).filter(|id| !listed.contains(id));
    for id in ids.take(UNLISTED_MAX) {
        trampoline.prepare(index, id);
        let silent = trampoline.signal(Sequence::Sdm) && quiet(trampoline);
        h.check(
            format_args!("INIT-SIPI-SIPI to x2APIC ID {id}, absent from the MADT, starts nothing"),
            silent,
        );
        if !silent {
            return;
        }
    }
}

/// Signals the AP with mailbox `index` and the x2APIC ID `id`, which halts with interrupts off.
/// Returns whether it ends up back in its halt loop. If not, it may still enter a trampoline,
/// which the next AP would share.
fn probe(h: &mut Harness, index: usize, id: u32, first: &Trampoline, second: &Trampoline) -> bool {
    second.prepare(index, id);
    let ignored = second.signal(Sequence::Sipi) && quiet(second);
    h.check(format_args!("cpu {id} ignores a SIPI as it halts"), ignored);
    if !ignored {
        // The AP may have started, and its mailbox wouldn't tell a later start from that one.
        return false;
    }
    let taken = nmi::taken(id);
    // SAFETY: an NMI only runs the AP's NMI handler, which returns to its halt.
    let sent = unsafe { apic::send(id, apic::NMI) }.is_ok();
    // The handler must have returned to the halt loop before INIT comes.
    let nmi = sent && time::wait_for(ONLINE_US, || smp::nmis_returned(index) > taken);
    h.check(format_args!("cpu {id} takes an NMI as it halts"), nmi);
    if !nmi {
        return false;
    }
    let waits = second.signal(Sequence::Init) && quiet(second);
    h.check(format_args!("cpu {id} waits for a SIPI after INIT"), waits);
    if !waits {
        return false;
    }
    let restarted = second.signal(Sequence::Sipi) && smp::reached(index, smp::ONLINE, ONLINE_US);
    h.check(
        format_args!("a SIPI then starts cpu {id} at its vector"),
        restarted && second.starts() == 1,
    );
    if !restarted {
        return false;
    }
    smp::park(index);
    check_init_state(h, id, second.init_state(), second.vector());
    // During the wait, the AP halts with interrupts off, as CPU hotplug's play-dead does, so INIT
    // reaches it halted.
    let waited = time::delay(QUIET_US).is_ok();
    first.prepare(index, id);
    let linux =
        waited && first.signal(Sequence::Linux) && smp::reached(index, smp::ONLINE, ONLINE_US);
    h.check(
        format_args!("Linux's INIT-SIPI-SIPI, with INIT de-assert, restarts cpu {id}"),
        linux,
    );
    if !linux {
        return false;
    }
    smp::park(index);
    let once = time::delay(QUIET_US).is_ok() && first.starts() == 1;
    h.check(
        format_args!("Linux's second SIPI doesn't restart cpu {id}"),
        once,
    );
    once
}

/// Whether no AP enters `trampoline` during a wait, which the PM timer must time.
fn quiet(trampoline: &Trampoline) -> bool {
    time::delay(QUIET_US).is_ok() && trampoline.starts() == 0
}

/// Checks the state that INIT left in the AP with the x2APIC ID `id`, which a SIPI with `vector`
/// then started.
fn check_init_state(h: &mut Harness, id: u32, init: InitState, vector: u32) {
    h.check(
        format_args!("after INIT, cpu {id} has EDX = its CPUID.1:EAX"),
        init.edx == init.signature,
    );
    h.check(
        format_args!("after INIT, cpu {id} has EFLAGS = 2"),
        init.eflags == EFLAGS,
    );
    let cr0 = match h.env() {
        Env::Native => CR0_ET,
        Env::Hv => CR0_ET | CR0_NE,
    };
    h.check(
        format_args!("after INIT, cpu {id} has CR0 = {cr0:#x}, but for CD and NW"),
        init.cr0 & !CR0_CD_NW == cr0,
    );
    h.check(
        format_args!("after INIT, cpu {id} has CR3 = CR4 = 0"),
        init.cr3 == 0 && init.cr4 == 0,
    );
    h.check(
        format_args!("after INIT, cpu {id} has DR6 = {DR6:#x} and DR7 = {DR7:#x}"),
        init.dr6 == DR6 && init.dr7 == DR7,
    );
    h.check(
        format_args!("after INIT, cpu {id} is out of long mode"),
        init.efer & EFER_LONG_MODE == 0,
    );
    h.check_under_hv(
        format_args!("after INIT, cpu {id} has IA32_EFER = 0"),
        || init.efer == 0,
    );
    h.check(
        format_args!("after INIT, cpu {id} keeps its x2APIC on"),
        init.apic_base & (APIC_X2APIC | APIC_BSP) == APIC_X2APIC,
    );
    h.check(
        format_args!("after INIT, cpu {id}'s local APIC is software-disabled, SVR = {SVR:#x}"),
        init.svr == SVR,
    );
    h.check(
        format_args!("after the SIPI, cpu {id} has CS = vector << 8"),
        init.cs == vector << 8,
    );
}
