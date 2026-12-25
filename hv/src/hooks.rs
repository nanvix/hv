// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Test hooks, which scenarios build hv with as cargo features: each one raises an exception,
//! panics, or hangs on purpose, so that a scenario checks hv's exception path or its crash
//! diagnostics end to end; takes VT-d over again, so that a scenario checks the path that takes it
//! over from firmware; aims a device's DMA at hv's memory, so that a scenario checks that VT-d
//! stops it; runs a program of the root's on the processors that the firmware left in a loop, so
//! that a scenario checks that hv's INIT stops it; or locks the chipset's switch for SMIs, so that a
//! scenario checks that hv finds it locked.

#[cfg(any(
    feature = "test-ud",
    feature = "test-pf",
    feature = "test-mce",
    feature = "test-db",
    feature = "test-smi-stop"
))]
use core::arch::asm;
#[cfg(feature = "test-hang")]
use core::sync::atomic::AtomicBool;
#[cfg(feature = "test-smi-stop")]
use core::sync::atomic::AtomicU32;
#[cfg(any(
    feature = "test-crash",
    feature = "test-hang",
    feature = "test-db",
    feature = "test-smi-stop"
))]
use core::sync::atomic::Ordering;

#[cfg(feature = "test-dma")]
pub mod dma;
#[cfg(feature = "test-firmware-loop")]
pub mod firmware_loop;
#[cfg(feature = "test-takeover")]
pub mod takeover;

#[cfg(feature = "test-smi-lock")]
use hv_boot::locks::{CONFIG_ADDRESS, CONFIG_DATA};
#[cfg(feature = "test-gp")]
use hv_intrinsics::msr;
#[cfg(feature = "test-smi-lock")]
use hv_intrinsics::port;

#[cfg(feature = "test-db")]
use crate::exception::RESUMED_AT;
#[cfg(any(feature = "test-crash", feature = "test-smi-stop"))]
use crate::log::error;
#[cfg(any(
    feature = "test-gp",
    feature = "test-crash",
    feature = "test-db",
    feature = "test-smi-stop"
))]
use crate::log::info;
#[cfg(feature = "test-crash")]
use crate::log::warning;
#[cfg(any(feature = "test-crash", feature = "test-smi-stop"))]
use crate::tsc;
#[cfg(feature = "test-crash")]
use crate::{percpu, smp};

/// IA32_X2APIC_APICID, which is read-only in x2APIC mode, so that a WRMSR to it raises #GP (SDM
/// Vol. 3A §13.12.1.2), also under QEMU, which drops writes to MSRs that it doesn't know.
#[cfg(feature = "test-gp")]
const X2APIC_ID: u32 = 0x802;

/// The x2APIC MSR at the DFR's offset, which x2APIC mode doesn't have, so that a RDMSR of it raises
/// #GP (SDM Vol. 3A §13.12.1.2), also under QEMU, which reads MSRs that it doesn't know as 0.
#[cfg(feature = "test-gp")]
const X2APIC_DFR: u32 = 0x80e;

/// IA32_SYSENTER_CS, which every 64-bit processor has, and which hv doesn't use.
#[cfg(feature = "test-gp")]
const IA32_SYSENTER_CS: u32 = 0x174;

/// IA32_PAT, which hv's paging set to `hv_paging::hv::PAT` before the hook runs. Neither half of
/// that value is 0, so a read that lost either would show.
#[cfg(feature = "test-gp")]
const IA32_PAT: u32 = 0x277;

/// IA32_EFER, whose lower half isn't 0 in long mode and whose upper half is, so that a read that
/// swapped the halves or returned one twice would show.
#[cfg(feature = "test-gp")]
const IA32_EFER: u32 = 0xc000_0080;

/// Locks the switch for SMIs of QEMU's q35, as firmware built for SMM does: sets SMI_LOCK, bit 4 of
/// the ICH9's GEN_PMCON_1, at offset A0h of the LPC bridge's configuration space (00:1f.0).
#[cfg(feature = "test-smi-lock")]
pub fn lock_smi_switch() {
    const GEN_PMCON_1: u32 = 1 << 31 | 0x1f << 11 | 0xa0;
    const SMI_LOCK: u32 = 1 << 4;
    // SAFETY: only the bootstrap processor runs, and nothing else uses the configuration ports
    // meanwhile. The lock keeps the chipset's SMIs on or off, as they are.
    unsafe {
        port::write_u32(CONFIG_ADDRESS, GEN_PMCON_1);
        let value = port::read_u32(CONFIG_DATA);
        port::write_u32(CONFIG_DATA, value | SMI_LOCK);
    }
}

/// Raises #GP with a WRMSR to the x2APIC ID register through `msr::try_write`, whose #GP hv
/// recovers from, then rewrites IA32_SYSENTER_CS with its own value through it, and logs whether
/// the first write was refused and the second taken. Then does the same with `msr::try_read`: a
/// RDMSR of the DFR's x2APIC MSR, and ones of IA32_PAT and IA32_EFER.
#[cfg(feature = "test-gp")]
pub fn recover_general_protection() {
    // SAFETY: the processor refuses the write, which changes nothing, and hv runs on its IDT.
    let refused = !unsafe { msr::try_write(X2APIC_ID, 0) };
    // SAFETY: every 64-bit processor has IA32_SYSENTER_CS, which reads without side effects.
    let sysenter_cs = unsafe { msr::read(IA32_SYSENTER_CS) };
    // SAFETY: the write puts back the MSR's own value, which changes nothing.
    let taken = unsafe { msr::try_write(IA32_SYSENTER_CS, sysenter_cs) };
    info!("try_write: x2APIC ID refused: {refused}, IA32_SYSENTER_CS taken: {taken}");
    // SAFETY: the processor refuses the read, and hv runs on its IDT.
    let refused = unsafe { msr::try_read(X2APIC_DFR) }.is_none();
    // SAFETY: IA32_PAT and IA32_EFER read without side effects.
    let read = unsafe {
        msr::try_read(IA32_PAT) == Some(hv_paging::hv::PAT)
            && msr::try_read(IA32_EFER) == Some(msr::read(IA32_EFER))
    };
    info!("try_read: x2APIC DFR refused: {refused}, IA32_PAT and IA32_EFER read: {read}");
}

/// DR7's GD (bit 13), and DR7's value at reset, which enables no breakpoint.
#[cfg(feature = "test-db")]
const DR7_GD: u64 = 1 << 13;
#[cfg(feature = "test-db")]
const DR7_RESET: u64 = 0x400;

/// DR6's value at reset, which hv's #DB handler writes after a general-detect #DB.
#[cfg(feature = "test-db")]
const DR6_RESET: u64 = 0xffff_0ff0;

/// Whether the MOV of DR0 at `at`, after which DR7 and DR6 read `dr7` and `dr6`, raised a
/// general-detect #DB that hv's handler resumed: the handler resumed one there (`RESUMED_AT`),
/// delivering it cleared DR7.GD, and the handler wrote DR6's reset value.
#[cfg(feature = "test-db")]
fn resumed(at: u64, dr7: u64, dr6: u64) -> bool {
    RESUMED_AT.load(Ordering::Relaxed) == at && dr7 & DR7_GD == 0 && dr6 == DR6_RESET
}

/// Sets DR7.GD, then writes `value` to DR0 through RAX, or with `rex` through R8, which takes a REX
/// prefix. Gives whether the write raised a general-detect #DB that hv's handler resumed.
#[cfg(feature = "test-db")]
fn write_dr0(value: u64, rex: bool) -> bool {
    let (at, dr7, dr6): (u64, u64, u64);
    RESUMED_AT.store(0, Ordering::Relaxed);
    // Not `nomem`, since the handler writes `RESUMED_AT`.
    // SAFETY: GD arms only the general-detect #DB of the MOV that follows, which hv's handler
    // resumes, and DR7 enables no breakpoint, so DR0 arms nothing.
    unsafe {
        if rex {
            asm!(
                "lea {at}, [rip + 2f]",
                "mov dr7, {gd}",
                "2:",
                "mov dr0, r8",
                "mov {dr7}, dr7",
                "mov {dr6}, dr6",
                gd = in(reg) DR7_RESET | DR7_GD,
                at = out(reg) at,
                dr7 = out(reg) dr7,
                dr6 = out(reg) dr6,
                in("r8") value,
                options(nostack, preserves_flags),
            );
        } else {
            asm!(
                "lea {at}, [rip + 2f]",
                "mov dr7, {gd}",
                "2:",
                "mov dr0, rax",
                "mov {dr7}, dr7",
                "mov {dr6}, dr6",
                gd = in(reg) DR7_RESET | DR7_GD,
                at = out(reg) at,
                dr7 = out(reg) dr7,
                dr6 = out(reg) dr6,
                in("rax") value,
                options(nostack, preserves_flags),
            );
        }
    }
    resumed(at, dr7, dr6)
}

/// Sets DR7.GD, then reads DR0 through RAX, or with `rex` through R8, which takes a REX prefix.
/// Gives whether the read raised a general-detect #DB that hv's handler resumed, and what it read.
#[cfg(feature = "test-db")]
fn read_dr0(rex: bool) -> (bool, u64) {
    let (at, dr7, dr6, value): (u64, u64, u64, u64);
    RESUMED_AT.store(0, Ordering::Relaxed);
    // Not `nomem`, since the handler writes `RESUMED_AT`.
    // SAFETY: GD arms only the general-detect #DB of the MOV that follows, which hv's handler
    // resumes, and reading DR0 has no side effects.
    unsafe {
        if rex {
            asm!(
                "lea {at}, [rip + 2f]",
                "mov dr7, {gd}",
                "2:",
                "mov r8, dr0",
                "mov {dr7}, dr7",
                "mov {dr6}, dr6",
                gd = in(reg) DR7_RESET | DR7_GD,
                at = out(reg) at,
                dr7 = out(reg) dr7,
                dr6 = out(reg) dr6,
                out("r8") value,
                options(nostack, preserves_flags),
            );
        } else {
            asm!(
                "lea {at}, [rip + 2f]",
                "mov dr7, {gd}",
                "2:",
                "mov rax, dr0",
                "mov {dr7}, dr7",
                "mov {dr6}, dr6",
                gd = in(reg) DR7_RESET | DR7_GD,
                at = out(reg) at,
                dr7 = out(reg) dr7,
                dr6 = out(reg) dr6,
                out("rax") value,
                options(nostack, preserves_flags),
            );
        }
    }
    (resumed(at, dr7, dr6), value)
}

/// Raises a general-detect #DB at four MOVs of DR0, with DR7.GD set before each: a write and a read
/// through RAX, and a write and a read through R8, which takes a REX prefix. hv's #DB handler
/// resumes each at the MOV (`exception::general_detect`). Logs how many were resumed so, each at
/// its own MOV's address, and whether each read gave what the write before it wrote.
#[cfg(feature = "test-db")]
pub fn recover_general_detect() {
    let first = write_dr0(0x1000, false);
    let (second, rax) = read_dr0(false);
    let third = write_dr0(0x2000, true);
    let (fourth, r8) = read_dr0(true);
    let resumed = [first, second, third, fourth]
        .iter()
        .filter(|&&r| r)
        .count();
    let kept = rax == 0x1000 && r8 == 0x2000;
    // SAFETY: DR7 and DR0 get their values at reset back, which arm nothing.
    unsafe {
        asm!(
            "mov dr7, {dr7}",
            "mov dr0, {dr0}",
            dr7 = in(reg) DR7_RESET,
            dr0 = in(reg) 0u64,
            options(nomem, nostack, preserves_flags),
        );
    }
    info!("general detect: {resumed} of 4 MOVs of DR0 resumed, values kept: {kept}");
}

/// Raises #UD.
#[cfg(any(feature = "test-ud", feature = "test-smi-stop"))]
pub fn raise_undefined_opcode() {
    // SAFETY: `ud2` raises #UD, whose handler reports it and stops hv.
    unsafe { asm!("ud2", options(nomem, nostack)) };
}

/// The CPU that raises #UD while another one holds it (`raise_while_held`).
#[cfg(feature = "test-smi-stop")]
const RAISES: u32 = 3;

/// The root's first access to the SMI command port: yet to come, about to be made (`before_access`),
/// or made, with its SMI over (`after_access`).
#[cfg(feature = "test-smi-stop")]
static ACCESS: AtomicU32 = AtomicU32::new(NOT_YET);
#[cfg(feature = "test-smi-stop")]
const NOT_YET: u32 = 0;
#[cfg(feature = "test-smi-stop")]
const ABOUT_TO: u32 = 1;
#[cfg(feature = "test-smi-stop")]
const MADE: u32 = 2;

/// On CPU 3, which is `cpu` and runs its NMI handler to be held for the root's first access to the
/// SMI command port: says that it's held, by the word `held`, as `hv_smi_hold` does, and raises #UD
/// when the access is about to be made. That's when a machine check would be worst.
#[cfg(feature = "test-smi-stop")]
pub fn raise_while_held(cpu: &crate::percpu::PerCpu, held: u32) {
    if cpu.index == RAISES {
        cpu.smi.store(held, Ordering::Release);
        while ACCESS.load(Ordering::Acquire) == NOT_YET {
            hv_intrinsics::cpu::pause();
        }
        raise_undefined_opcode();
    }
}

/// On the CPU that makes the access, once it has looked for the last time whether hv is stopping:
/// has CPU 3 raise its #UD, and gives it a millisecond to get to hv's handler.
#[cfg(feature = "test-smi-stop")]
pub fn before_access() {
    ACCESS.store(ABOUT_TO, Ordering::Release);
    tsc::delay(1_000);
}

/// Notes that the access is made, and its SMI over.
#[cfg(feature = "test-smi-stop")]
pub fn after_access() {
    ACCESS.store(MADE, Ordering::Release);
}

/// Logs whether hv's exception handler, which has just started, let the access come first: its SMI
/// would have found the registers that the handler goes on with.
#[cfg(feature = "test-smi-stop")]
pub fn check_access() {
    match ACCESS.load(Ordering::Acquire) {
        NOT_YET => {}
        MADE => info!("test-smi-stop: the exception's handler runs once the SMI is over"),
        _ => error!("test-smi-stop: the exception's handler runs before the SMI has come"),
    }
}

/// Runs hv's #MC handler through `int 18`, as a machine check would, though no bank holds an
/// error.
#[cfg(feature = "test-mce")]
pub fn raise_machine_check() {
    // SAFETY: `int 18` runs vector 18's gate, hv's #MC handler, which reports it and stops hv.
    unsafe { asm!("int 18", options(nomem, nostack)) };
}

/// Raises #PF by reading `address`, which no page table maps.
#[cfg(feature = "test-pf")]
pub fn raise_page_fault(address: u64) {
    // SAFETY: the read faults, and the #PF handler reports it and stops hv.
    unsafe { asm!("mov {0}, [{0}]", inout(reg) address => _, options(readonly, nostack)) };
}

/// Panics on the first boot of a run, the persistent log region's boot 0, after making the fatal
/// path reset the platform instead of ending the run, so that the next boot logs the report again.
/// It panics in the middle of a record, whose line the report must not run on (`stop::fatal`'s
/// first line). The bootstrap processor calls it once the APs are online, which the panic must
/// stop. Later boots go on.
#[cfg(feature = "test-crash")]
pub fn crash_on_first_boot(boot: Option<u64>) {
    if boot == Some(0) {
        crate::stop::reset_in_tests();
        // As hv does right before it starts the root: the panic screen must take the screen back.
        crate::log::hand_over_screen();
        warning!("test-crash: the first boot of the run panics in this record: {Panic}");
    }
}

/// Panics when a record formats it, before the record's line ends.
#[cfg(feature = "test-crash")]
struct Panic;

#[cfg(feature = "test-crash")]
impl core::fmt::Display for Panic {
    fn fmt(&self, _: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        panic!("test-crash: the first boot of the run panics on purpose")
    }
}

/// How long a stopped CPU gets to answer a kick, in microseconds: longer than any round trip of a
/// CPU that runs, even as a vCPU under a hypervisor.
#[cfg(feature = "test-crash")]
const ANSWER_US: u64 = 50_000;

/// Checks, after the fatal path waited for the other CPUs to stop, that they really did: each gets
/// a ping, which a CPU that runs serves from the kick's NMI, and none may ack it.
#[cfg(feature = "test-crash")]
pub fn check_stopped() {
    let me = percpu::current().index;
    let (mut count, mut silent) = (0, 0);
    for cpu in percpu::cpus()
        .iter()
        .filter(|cpu| cpu.index != me && cpu.online.load(Ordering::Acquire))
    {
        count += 1;
        let request = cpu.mailbox.post(smp::kind::PING);
        smp::kick(cpu);
        if tsc::wait(ANSWER_US, || request.is_acked()) {
            error!("test-crash: CPU {} still answers a kick", cpu.index);
        } else {
            silent += 1;
        }
    }
    if silent == count {
        info!("test-crash: none of the {count} stopped CPUs answers a kick");
    }
}

/// Whether this boot is the run's first, the persistent log region's boot 0, on which test-hang
/// hangs. Later boots go on, so that they replay the watchdog's report.
#[cfg(feature = "test-hang")]
static FIRST_BOOT: AtomicBool = AtomicBool::new(false);

/// Notes the persistent log region's boot, `boot`, before the APs start. On boot 0, test-hang's
/// hooks hang, and the watchdog's fatal error resets the platform instead of ending the run, as on
/// bare metal, so that the next boot replays its report.
#[cfg(feature = "test-hang")]
pub fn note_boot(boot: Option<u64>) {
    if boot == Some(0) {
        crate::stop::reset_in_tests();
        FIRST_BOOT.store(true, Ordering::Release);
    }
}

/// Makes CPU 1, once it's online, hang in hv as if it handled a partition's exit, with NMIs still
/// enabled, so that the watchdog catches it: on the run's first boot only.
#[cfg(feature = "test-hang")]
pub fn hang(cpu: &crate::percpu::PerCpu) {
    if cpu.index == 1 && FIRST_BOOT.load(Ordering::Acquire) {
        crate::watchdog::enter();
        loop {
            hv_intrinsics::cpu::pause();
        }
    }
}

/// Has the bootstrap processor check the other CPUs, as a CPU in hv does, for up to 30 s, on the
/// run's first boot: the watchdog stops hv long before, even with the longer threshold under a
/// hypervisor (10 s), unless it fails to catch the hang.
#[cfg(feature = "test-hang")]
pub fn watch() {
    if !FIRST_BOOT.load(Ordering::Acquire) {
        return;
    }
    let _ = crate::tsc::wait(30_000_000, || {
        crate::watchdog::check();
        false
    });
}
