// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What waits for a child's CPUs while its VMM resets one of them, or saves the child (#2980,
//! tests/scenarios/child-snapshots.toml). An event waits for a CPU that can't take it yet: an
//! interrupt while the CPU has interrupts off, and an INIT or a SIPI until the CPU next runs. In stage
//! A, hv holds one such interrupt for the VP, and OpenVMM's APIC the rest. In stage B, all of them wait
//! in hv.

use core::arch::global_asm;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use core::{hint, ptr};

use crate::acpi::{self, Acpi, Cpus};
use crate::console::println;
use crate::harness::Harness;
use crate::smp::{self, Sequence, Trampoline};
use crate::{apic, irq, time, x86};

/// How long a CPU may take for a step, in microseconds. In `rounds`, that includes a save: the TSC
/// runs on until the VMM reads it, and from the restore until the CPUs run again.
const STEP_US: u64 = 10_000_000;
/// How often `resets` restarts the AP, and how long an interrupt from before the INIT gets to come,
/// in microseconds.
const RESETS: u32 = 20;
const STALE_US: u64 = 20_000;
/// The vectors of the interrupts that `rounds` sends, by turns. So an interrupt that comes again in the
/// next round is one too many there, where it could merge with one on the same vector.
const VECTORS: [u64; 2] = [irq::VECTOR, irq::LEVEL];
/// How often `rounds` prints its round, in microseconds.
const PRINT_US: u64 = 100_000;
/// How many APIC IDs an AP can count its starts under in `vmm_smp_start`: all that fit CPUID leaf 1.
const IDS: usize = 256;

/// An INIT drops the interrupts that wait for the CPU. The BSP has the AP spin with its interrupts
/// off, and sends it two of different priority: in stage A, hv then holds the first, and the second
/// waits in OpenVMM's APIC. Then it restarts the AP with an INIT and a SIPI in a row. The AP must
/// take neither interrupt once it turns its interrupts on.
pub fn resets(h: &mut Harness) {
    let Some(ap) = Ap::find(h) else { return };
    let (mut resets, mut stale) = (0, 0);
    let mut listens = ap.restart() && ap.listen();
    while listens && resets < RESETS && ap.spin() {
        let before = ap.taken();
        for vector in [irq::VECTOR, irq::LEVEL] {
            // SAFETY: the interrupt would only run irq's handler, which counts it.
            let _ = unsafe { apic::send(ap.id, vector as u32) };
        }
        listens = ap.restart() && ap.listen();
        let _ = time::delay(STALE_US);
        stale += ap.taken() - before;
        resets += u32::from(listens);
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
/// the BSP, which has its interrupts off, while it restarts all the APs at once. Then the BSP turns
/// them on. Each AP must start once, not before its SIPI, and the BSP must take its interrupt once, not
/// before it turns interrupts on, also in the round in which the child is saved and restored. What
/// comes again later fails a later round, but for an INIT alone, and an INIT and a SIPI that the next
/// round's INIT takes along. The first round that goes wrong ends the case.
///
/// A save should meet something that waits, so that must take a good part of the time, also where an
/// exit takes milliseconds. The APs help: a child with more of them than its host has CPUs has their
/// INITs and SIPIs queue there. And a round makes few exits: an AP only counts its start
/// (`vmm_smp_start`), the BSP waits by the TSC, not by the PM timer, and the case prints its round at
/// most a fifth of the time.
pub fn rounds(h: &mut Harness) {
    let Some(ap) = Ap::find(h) else { return };
    let bsp = apic::id();
    let starts = ap.count_starts();
    // Whether each AP has started that often.
    let started = |count| {
        let mut aps = ap.cpus.ids().iter().filter(|&&id| id != bsp);
        aps.all(|&id| starts[id as usize].load(Ordering::SeqCst) == count)
    };
    let taken = || [irq::taken(bsp), irq::levels()];
    let start = x86::rdtsc();
    let _ = time::delay(PRINT_US);
    let period = x86::rdtsc().wrapping_sub(start);
    let step = period * (STEP_US / PRINT_US);
    // SAFETY: `count_starts` put code in the page that any number of CPUs can run at once.
    let signal = |sequence| unsafe { ap.trampoline.signal_others(sequence) };
    let (mut round, mut wanted, mut latency) = (0_u32, taken(), 0);
    let (mut printed, mut pause) = (x86::rdtsc(), period);
    loop {
        let turn = round as usize % 2;
        // SAFETY: the interrupt only runs irq's handler, which counts it.
        let _ = unsafe { apic::send(bsp, VECTORS[turn] as u32) };
        // The SIPIs follow the INITs at once, or after a quarter or half of the time that a restart took
        // the last time: then the APs have taken their INITs, and wait for the SIPIs.
        let gap = [0, latency / 4, 0, latency / 2][round as usize % 4];
        let start = x86::rdtsc();
        signal(Sequence::Reset);
        spin_until(gap, || false);
        let started_early = !started(round);
        signal(Sequence::Sipi);
        spin_until(step, || started(round + 1));
        if gap == 0 {
            // The TSC also counts part of a save, which isn't the APs' time.
            latency = x86::rdtsc().wrapping_sub(start).min(period);
        }
        let took_early = taken() != wanted;
        round += 1;
        wanted[turn] += 1;
        x86::sti();
        spin_until(step, || taken() == wanted);
        if turn == 1 {
            // irq's handler leaves this vector's EOI to the case.
            apic::eoi();
        }
        x86::cli();
        let took = taken();
        if started_early || took_early || !started(round) || took != wanted {
            h.check(
                format_args!("round {round}: each AP starts once, and the BSP takes one interrupt"),
                false,
            );
            println!(
                "payloads: starts by APIC ID: {:?}, some early: {started_early}; the BSP's interrupts: \
                 {took:?}, not {wanted:?}, some early: {took_early}",
                &starts[..ap.cpus.ids().len()]
            );
            return;
        }
        let now = x86::rdtsc();
        if now.wrapping_sub(printed) >= pause {
            println!("round {round}");
            printed = x86::rdtsc();
            let print = printed.wrapping_sub(now);
            pause = print.saturating_mul(4).clamp(period, 10 * period);
        }
    }
}

/// Spins until `done` holds, for `ticks` of the TSC at most. It makes no exit, as `time::wait_for`
/// does for each read of the PM timer.
fn spin_until(ticks: u64, done: impl Fn() -> bool) {
    let start = x86::rdtsc();
    while !done() && x86::rdtsc().wrapping_sub(start) < ticks {
        hint::spin_loop();
    }
}

// The APs' code in `rounds`: each counts its start, by its APIC ID, and halts until the next INIT.
// CPUID, which gives the ID, exits. So an AP does that once, and keeps the ID in IA32_TSC_AUX, which
// RDTSCP reads without an exit, and which INIT leaves alone.
global_asm!(
    r#"
    .section .text.trampoline, "ax"
    .code16
    .balign 4
    .global vmm_smp_start
vmm_smp_start:
    rdtscp                          /* ECX: IA32_TSC_AUX */
    test ecx, ecx
    jnz 2f
    mov eax, 1
    cpuid
    shr ebx, 24                     /* the initial APIC ID */
    mov eax, ebx
    xor edx, edx
    mov ecx, 0xc0000103             /* IA32_TSC_AUX */
    wrmsr
    mov ecx, eax
2:
    movzx ecx, cl                   /* never past the counts */
    lock inc dword ptr cs:[ecx * 4 + v_starts]
1:
    hlt
    jmp 1b
    .balign 4
    .global vmm_smp_starts
vmm_smp_starts:
    .fill {ids}, 4, 0
    .global vmm_smp_end
vmm_smp_end:
    .set v_starts, vmm_smp_starts - vmm_smp_start
    .code64
"#,
    ids = const IDS,
);

unsafe extern "C" {
    static vmm_smp_start: u8;
    static vmm_smp_starts: u8;
    static vmm_smp_end: u8;
}

/// The child's first AP, and all of its CPUs.
struct Ap {
    trampoline: Trampoline,
    id: u32,
    cpus: Cpus,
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
            Some(Self {
                trampoline,
                id,
                cpus,
            })
        });
        h.check(
            "the child has a second CPU, a trampoline for it, and a PM timer",
            ap.is_some(),
        );
        ap
    }

    /// Restarts the AP with an INIT and a SIPI, and returns whether it started once, and came online.
    /// It must not be in its trampoline.
    fn restart(&self) -> bool {
        // An AP never returns from a call in which an INIT resets it.
        smp::forget(Self::INDEX);
        self.trampoline.prepare(Self::INDEX, self.id);
        self.trampoline.signal(Sequence::Reset)
            && self.trampoline.signal(Sequence::Sipi)
            && smp::reached(Self::INDEX, smp::ONLINE, STEP_US)
            && self.trampoline.starts() == 1
    }

    /// Has every AP run `vmm_smp_start` instead of the trampoline from now on, and returns the counts of
    /// their starts, by APIC ID. None may have started yet.
    fn count_starts(&self) -> &[AtomicU32; IDS] {
        let page = u64::from(self.trampoline.vector()) << 12;
        let start = &raw const vmm_smp_start;
        // SAFETY: the page is the trampoline's, which no AP runs, and it has room for the code, which
        // ends with the counts. They are aligned, and only ever accessed atomically.
        unsafe {
            let size = (&raw const vmm_smp_end).offset_from_unsigned(start);
            let counts = (&raw const vmm_smp_starts).offset_from_unsigned(start);
            ptr::copy_nonoverlapping(start, page as *mut u8, size);
            &*(page as *const u8).add(counts).cast()
        }
    }

    /// Has the AP, which is online, halt with its interrupts on, and returns whether it does.
    fn listen(&self) -> bool {
        smp::park(Self::INDEX);
        smp::listen(Self::INDEX, self.id, STEP_US)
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
