// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's accesses to the SMI command port, the firmware's door for software (T2, #3123).
//!
//! A write to that port raises an SMI on every processor. The firmware's handler may then take its
//! parameters from any processor's registers, whichever one wrote, and leave its answer there. Linux's
//! code suggests that some handlers take CPU 0's: it has its ACPI work done there
//! (drivers/acpi/osl.c), and Dell's driver's commands too (drivers/platform/x86/dell/dcdbas.c). So
//! while such a handler runs, no CPU may have a register that hv goes on with.
//!
//! hv makes the root's accesses to the port itself, one at a time ([`access`]):
//! 1. Every other CPU that runs hv waits in its NMI handler, with its registers on its stack, and
//!    all but RSP cleared (`hv_smi_hold`).
//! 2. The CPU whose root vCPU makes the access makes it in its own NMI handler, with its registers
//!    on its stack too. There, no NMI can come between the access and an SMI that comes a little
//!    late, which would then find the registers of hv's NMI handler.
//! 3. The others go on, each with the registers that it had.
//!
//! An NMI reaches a CPU wherever it is in hv, and makes a guest exit, so no lock that a CPU holds or
//! waits for keeps it from its NMI handler. But until it has let the others go, the CPU that makes
//! the access takes no other lock, and logs nothing: the holder may be waiting. It does wait for
//! another CPU's kick, if one is on its way to a CPU that it kicks too. So a CPU that hasn't sent a
//! kick's NMI yet, though it has set the flag, doesn't wait before it has (`smp::kick`).
//!
//! Once hv is stopping, the CPUs that wait go on, and one of them may be reporting. So no access is
//! made from then on.
//!
//! NMIs are blocked on a CPU that waits, but an exception may still come to it: a machine check, or
//! on AMD's processors an INIT, which the root can cause (`hv_svm::cpu::enable`). hv's handler for it
//! would run with hv's registers, and stop hv, which lets the other CPUs go, though an SMI may still
//! come. So the exception's entry first waits (`hv_smi_exception`): on a CPU that's held, until it no
//! longer is, or hv stops for another reason, such as a CPU that doesn't come, which hv then reports
//! alone; and on the CPU that makes the access, as long as after one.
//!
//! The access has all of the CPU's general-purpose registers cleared but for the port and the value,
//! and hv drops what a handler leaves there, but for the value that an IN reads.

use core::cell::UnsafeCell;
use core::mem::offset_of;
use core::sync::atomic::Ordering;

use hv_smp::lock::{TicketLock, Unconstrained};

use crate::log::error;
use crate::percpu::{self, PerCpu};
use crate::{smp, stop, tsc, watchdog};

/// What `PerCpu::smi` asks of the CPU's NMI handler: nothing; to wait until the word changes, which
/// the handler answers with [`HELD`] once the CPU's registers are on its stack; and to make the
/// access in [`COMMAND`], which it answers with [`RUNS`].
const RUNS: u32 = 0;
const HOLD: u32 = 1;
const HELD: u32 = 2;
const ACCESS: u32 = 3;

/// How long one step of a wait takes, in microseconds (`wait`).
const STEP_US: u64 = 100_000;

/// How often `hv_smi_leave` counts down after an access, and `hv_smi_exception` where an exception
/// comes to the CPU that makes it, for an SMI that comes a little late: "the processor can execute
/// "a few" more instructions before the SMI takes effect", so Linux spins "for a hundred or so
/// microseconds" (drivers/firmware/google/gsmi.c). At one turn a cycle, this takes as long at
/// 6.5 GHz, and longer on a slower processor. An SMI that takes longer finds hv's CPUs running again.
const SPINS: u32 = 0xa_0000;

/// The SMI command port of nearly every chipset (APM_CNT), and the only one that an access's
/// instruction can hold: hv uses that form there, which leaves DX alone.
const APM_CNT: u16 = 0xb2;

/// The general-purpose registers, as instructions number them, and RFLAGS.
#[repr(C)]
struct Registers {
    gpr: [u64; 16],
    rflags: u64,
}

const RAX: usize = 0;
const RDX: usize = 2;
/// RFLAGS with every flag clear, whose bit 1 is always set.
const RFLAGS_CLEAR: u64 = 1 << 1;

/// The access that the holder of [`COMMANDS`] makes: `size` bytes at `port`, an OUT if `write`,
/// with the registers that it starts with, which it leaves as the firmware's handler did.
struct Command {
    port: u16,
    size: u32,
    write: bool,
    registers: Registers,
}

struct Shared(UnsafeCell<Command>);

// SAFETY: only the CPU that holds `COMMANDS` reaches the command: its run loop does, but not while
// its word is `ACCESS`, when its NMI handler does.
unsafe impl Sync for Shared {}

static COMMANDS: TicketLock<(), Unconstrained> = TicketLock::new(());
static COMMAND: Shared = Shared(UnsafeCell::new(Command {
    port: 0,
    size: 1,
    write: false,
    registers: Registers {
        gpr: [0; 16],
        rflags: RFLAGS_CLEAR,
    },
}));

/// Makes the root's access of `size` bytes (1, 2, or 4) at `port`, an IN if `write` is `None` and an
/// OUT of `write` otherwise, that the port policy answers with `io::Outcome::Smi`, while every other
/// CPU that runs hv waits in its NMI handler. Returns the IN's value in its low bits. If a CPU
/// doesn't come to its NMI handler, hv stops, and makes no access.
pub fn access(port: u16, size: u32, write: Option<u32>) -> u32 {
    let lock = COMMANDS.lock();
    let me = percpu::current();
    for cpu in stop::others(me) {
        cpu.smi.store(HOLD, Ordering::Release);
        smp::kick(cpu);
    }
    // The CPUs that aren't held yet, a bit for each by index.
    let missing = || {
        stop::others(me)
            .filter(|cpu| cpu.smi.load(Ordering::Acquire) != HELD)
            .fold(0u64, |missing, cpu| missing | 1 << cpu.index)
    };
    wait(|| missing() == 0);
    // `fatal` kicks every CPU, and may bring the missing ones by that. So hv looks who they are first.
    let missing = missing();
    if missing != 0 {
        stop::fatal(|| {
            for cpu in stop::others(me).filter(|cpu| missing & 1 << cpu.index != 0) {
                error!("SMI command: CPU {} didn't come to hold for it", cpu.index);
            }
        });
    }
    let mut gpr = [0; 16];
    gpr[RAX] = u64::from(write.unwrap_or(0));
    gpr[RDX] = u64::from(if port == APM_CNT { 0 } else { port });
    // SAFETY: this CPU holds the lock, and its word isn't `ACCESS`.
    unsafe {
        *COMMAND.0.get() = Command {
            port,
            size,
            write: write.is_some(),
            registers: Registers {
                gpr,
                rflags: RFLAGS_CLEAR,
            },
        }
    };
    me.smi.store(ACCESS, Ordering::Release);
    smp::kick(me);
    if !wait(|| me.smi.load(Ordering::Acquire) == RUNS) {
        stop::fatal(|| error!("SMI command: CPU {} takes no NMI", me.index));
    }
    // SAFETY: as above.
    let value = unsafe { (*COMMAND.0.get()).registers.gpr[RAX] };
    // The firmware's handler may have taken long, which is no fault of hv's.
    watchdog::restart();
    for cpu in stop::others(me) {
        cpu.smi.store(RUNS, Ordering::Release);
    }
    lock.unlock();
    value as u32
}

/// Does what the word of `cpu`, the CPU that runs this, asks of its NMI handler, which calls this
/// right after it consumes the kick flag.
pub fn nmi(cpu: &PerCpu) {
    match cpu.smi.load(Ordering::Acquire) {
        // `smp::kick` has the CPU take another NMI once it has sent the one that it owes.
        HOLD if cpu.kicking.load(Ordering::Relaxed) => {}
        HOLD => {
            #[cfg(feature = "test-smi-stop")]
            crate::hooks::raise_while_held(cpu, HELD);
            // SAFETY: the function changes no register that Rust needs, and no memory but the word.
            unsafe { hv_smi_hold() };
            watchdog::restart();
        }
        ACCESS if stop::stopping() => {}
        ACCESS => {
            #[cfg(feature = "test-smi-stop")]
            crate::hooks::before_access();
            // SAFETY: the NMI interrupted `access` on this CPU, which has written the command, holds
            // the lock, and leaves the command alone until the word changes.
            unsafe { make(&mut *COMMAND.0.get()) };
            #[cfg(feature = "test-smi-stop")]
            crate::hooks::after_access();
            cpu.smi.store(RUNS, Ordering::Release);
        }
        _ => {}
    }
}

/// Whether `cpu`, the CPU that runs this, is to wait in its NMI handler, and doesn't yet.
pub fn asks_to_wait(cpu: &PerCpu) -> bool {
    cpu.smi.load(Ordering::Acquire) == HOLD
}

/// Makes the access `command`.
///
/// # Safety
///
/// This is `nmi`'s, for `access`: every other CPU that runs hv is in `hv_smi_hold`.
unsafe fn make(command: &mut Command) {
    let registers = &mut command.registers;
    // SAFETY: the access is one that the root's port policy has hv make: a command to the firmware's
    // SMI handler, which reaches no memory of hv's for the root (docs/threat-model.md), and may
    // change the registers of any CPU, all of which have hv's on their stacks. The stub gives this
    // CPU its own back.
    unsafe {
        match (command.write, command.size, command.port == APM_CNT) {
            (true, 1, true) => hv_smi_out8(registers),
            (true, 2, true) => hv_smi_out16(registers),
            (true, _, true) => hv_smi_out32(registers),
            (true, 1, false) => hv_smi_out8_dx(registers),
            (true, 2, false) => hv_smi_out16_dx(registers),
            (true, _, false) => hv_smi_out32_dx(registers),
            (false, 1, true) => hv_smi_in8(registers),
            (false, 2, true) => hv_smi_in16(registers),
            (false, _, true) => hv_smi_in32(registers),
            (false, 1, false) => hv_smi_in8_dx(registers),
            (false, 2, false) => hv_smi_in16_dx(registers),
            (false, _, false) => hv_smi_in32_dx(registers),
        }
    }
}

/// Waits until `done` holds, for three quarters of the time that the watchdog lets a CPU stay in hv,
/// and returns whether it did: hv then names a CPU that doesn't come before the watchdog names the
/// one that waits. The wait goes by steps of 100 ms, so an SMI that takes seconds counts for one.
/// Without a calibrated TSC, there's no limit, and no watchdog either.
fn wait(done: impl Fn() -> bool) -> bool {
    let mut left = watchdog::threshold_us() * 3 / 4 / STEP_US;
    while left > 0 {
        if tsc::wait(STEP_US, &done) {
            return true;
        }
        left -= u64::from(tsc::hz() != 0);
    }
    false
}

unsafe extern "C" {
    /// Puts the registers that hv's NMI entry hasn't on the stack, clears every general-purpose
    /// register but RSP, says that the CPU is held, waits until its word changes or hv stops, and
    /// takes the registers back.
    fn hv_smi_hold();
    fn hv_smi_out8(registers: &mut Registers);
    fn hv_smi_out16(registers: &mut Registers);
    fn hv_smi_out32(registers: &mut Registers);
    fn hv_smi_out8_dx(registers: &mut Registers);
    fn hv_smi_out16_dx(registers: &mut Registers);
    fn hv_smi_out32_dx(registers: &mut Registers);
    fn hv_smi_in8(registers: &mut Registers);
    fn hv_smi_in16(registers: &mut Registers);
    fn hv_smi_in32(registers: &mut Registers);
    fn hv_smi_in8_dx(registers: &mut Registers);
    fn hv_smi_in16_dx(registers: &mut Registers);
    fn hv_smi_in32_dx(registers: &mut Registers);
}

hv_intrinsics::smi_stubs!(
    smi = offset_of!(PerCpu, smi),
    held = HELD,
    access = ACCESS,
    stopping = stop::STOPPING,
    spins = SPINS,
    rflags = offset_of!(Registers, rflags),
    port = APM_CNT,
);
