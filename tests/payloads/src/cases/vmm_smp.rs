// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What waits for a child's CPUs while its VMM resets one of them, or saves the child (#2980,
//! tests/scenarios/child-snapshots.toml). The child has two CPUs. An event waits for one that can't
//! take it yet: an interrupt while the CPU has interrupts off, and an INIT or a SIPI until the CPU
//! next runs. In stage A, hv holds one such interrupt for the VP, and OpenVMM's APIC the rest. In
//! stage B, all of them wait in hv.

use core::hint;
use core::sync::atomic::{AtomicBool, Ordering};

use crate::acpi::{self, Acpi, Cpus};
use crate::console::println;
use crate::harness::Harness;
use crate::smp::{self, Sequence, Trampoline};
use crate::{apic, irq, time, x86};

/// How long a CPU may take for a step, in microseconds.
const STEP_US: u64 = 2_000_000;
/// How often `resets` restarts the AP, and how long an interrupt from before the INIT gets to come,
/// in microseconds.
const RESETS: u32 = 100;
const STALE_US: u64 = 20_000;
/// The time between the INIT and the SIPI of `rounds`, by turns, in microseconds: none, or enough for
/// the AP to take the INIT first.
const GAPS_US: [u64; 4] = [0, 0, 50, 250];
/// How long a second interrupt gets to follow the one that `rounds` sent, and how often it prints its
/// round, in microseconds.
const AGAIN_US: u64 = 50;
const PRINT_US: u64 = 100_000;

/// An INIT drops the interrupts that wait for the CPU. The BSP has the AP spin with its interrupts
/// off, and sends it two of different priority: in stage A, hv then holds the first, and the second
/// waits in OpenVMM's APIC. Then it restarts the AP with an INIT and a SIPI in a row. The AP must
/// take neither interrupt once it turns its interrupts on.
pub fn resets(h: &mut Harness) {
    let Some(ap) = Ap::find(h) else { return };
    let (mut resets, mut stale) = (0, 0);
    while resets < RESETS && ap.restart(0) {
        // The AP has its interrupts off since the INIT.
        let before = ap.taken();
        smp::park(Ap::INDEX);
        if !smp::listen(Ap::INDEX, ap.id, STEP_US) {
            break;
        }
        let _ = time::delay(STALE_US);
        stale += ap.taken() - before;
        if !ap.spin() {
            break;
        }
        for vector in [irq::VECTOR, irq::LEVEL] {
            // SAFETY: the interrupt would only run irq's handler, which counts it.
            let _ = unsafe { apic::send(ap.id, vector as u32) };
        }
        resets += 1;
    }
    h.check(
        format_args!("an INIT and a SIPI restart the AP, {RESETS} times"),
        resets == RESETS,
    );
    h.check(
        format_args!("the AP takes no interrupt from before the INIT ({stale} in {resets} resets)"),
        stale == 0,
    );
}

/// Rounds without end, for a VMM that saves the child at any moment. In each, an interrupt waits for
/// the BSP, which has its interrupts off, while it restarts the AP. Then the BSP turns them on. The AP
/// must start once, not before its SIPI, and the BSP must take its interrupt once, also in the round
/// in which the child is saved and restored. The first round that goes wrong ends the case.
pub fn rounds(h: &mut Harness) {
    let Some(ap) = Ap::find(h) else { return };
    let bsp = apic::id();
    let start = x86::rdtsc();
    let _ = time::delay(PRINT_US);
    let period = x86::rdtsc().wrapping_sub(start);
    let (mut round, mut printed) = (0_usize, x86::rdtsc());
    loop {
        round += 1;
        let before = irq::taken(bsp);
        // SAFETY: the interrupt only runs irq's handler, which counts it.
        let _ = unsafe { apic::send(bsp, irq::VECTOR as u32) };
        let online = ap.restart(GAPS_US[round % GAPS_US.len()]);
        // Its next INIT finds it spinning or halted, by turns. A halted CPU takes the INIT only once its
        // VMM has woken it, so the INIT waits longer.
        if round % 2 == 0 {
            smp::park(Ap::INDEX);
        }
        x86::sti();
        time::wait_for(STEP_US, || irq::taken(bsp) != before);
        time::wait_for(AGAIN_US, || irq::taken(bsp) > before + 1);
        x86::cli();
        let took = irq::taken(bsp) - before;
        // An INIT and a SIPI that come again would restart it.
        let starts = ap.trampoline.starts();
        if !online || starts != 1 || took != 1 {
            h.check(
                format_args!("round {round}: the AP starts once, and the BSP takes one interrupt"),
                false,
            );
            println!("payloads: the AP online: {online}, starts: {starts}, BSP interrupts: {took}");
            return;
        }
        if x86::rdtsc().wrapping_sub(printed) >= period {
            printed = x86::rdtsc();
            println!("payloads: round {round}");
        }
    }
}

/// The child's second CPU.
struct Ap {
    trampoline: Trampoline,
    id: u32,
}

/// Whether the AP runs [`spin`].
static SPINS: AtomicBool = AtomicBool::new(false);

impl Ap {
    /// Its mailbox in `smp`.
    const INDEX: usize = 0;

    /// The first AP that the MADT lists, with a trampoline for it. It starts the PM timer's clock,
    /// too.
    fn find(h: &mut Harness) -> Option<Self> {
        // SAFETY: the RSDP leads to tables in RAM.
        let acpi = unsafe { Acpi::new(acpi::rsdp(h.boot().rsdp)) }.ok();
        let ap = acpi.and_then(|acpi| {
            time::init(&acpi).ok()?;
            let bsp = apic::id();
            let cpus = Cpus::new(acpi.find(b"APIC")?);
            let id = cpus.ids().iter().copied().find(|&id| id != bsp)?;
            let trampoline = Trampoline::new(h.env(), h.boot())?;
            Some(Self { trampoline, id })
        });
        h.check(
            "the child has a second CPU, a trampoline for it, and a PM timer",
            ap.is_some(),
        );
        ap
    }

    /// Restarts the AP with an INIT and, `gap` microseconds later, a SIPI, and returns whether it
    /// started once, not before the SIPI, and came online. It must not be in its trampoline.
    fn restart(&self, gap: u64) -> bool {
        // An AP never returns from a call in which an INIT resets it.
        smp::forget(Self::INDEX);
        self.trampoline.prepare(Self::INDEX, self.id);
        self.trampoline.signal(Sequence::Reset(gap))
            && self.trampoline.starts() == 0
            && self.trampoline.signal(Sequence::Sipi)
            && smp::reached(Self::INDEX, smp::ONLINE, STEP_US)
            && self.trampoline.starts() == 1
    }

    /// Has the AP, which listens, spin with its interrupts off, and returns whether it does.
    fn spin(&self) -> bool {
        SPINS.store(false, Ordering::SeqCst);
        smp::post(Self::INDEX, self.id, spin) == Some(true)
            && time::wait_for(STEP_US, || SPINS.load(Ordering::SeqCst))
    }

    /// How many interrupts the AP has taken on the two vectors that the BSP sends it.
    fn taken(&self) -> u32 {
        irq::taken(self.id) + irq::levels()
    }
}

/// Spins until an INIT.
fn spin() {
    SPINS.store(true, Ordering::SeqCst);
    loop {
        hint::spin_loop();
    }
}
