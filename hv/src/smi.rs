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
//! The access starts with the root's general-purpose registers, all but RSP, and CF, and the root gets
//! back what the handler leaves there. So a driver of the root's that passes parameters in registers
//! finds the handler as it would without hv.

use core::arch::global_asm;
use core::cell::UnsafeCell;
use core::mem::offset_of;
use core::sync::atomic::Ordering;

use hv_smp::lock::{TicketLock, Unconstrained};
use hv_vp::root::SmiRegs;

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
#[derive(Clone, Copy)]
#[repr(C)]
struct Registers {
    gpr: [u64; 16],
    rflags: u64,
}

const RDX: usize = 2;
/// RFLAGS with every flag clear, whose bit 1 is always set, and CF.
const RFLAGS_CLEAR: u64 = 1 << 1;
const CF: u64 = 1 << 0;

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

/// Makes the root's access of `size` bytes (1, 2, or 4) at `port`, an OUT of AL, AX, or EAX if
/// `write` and an IN into it otherwise, that the port policy answers with `io::Outcome::Smi`, while
/// every other CPU that runs hv waits in its NMI handler. The firmware's SMI handler finds the root's
/// registers `root` on this CPU, all but RSP. Returns what it leaves there. If a CPU doesn't come to
/// its NMI handler, hv stops, and makes no access.
pub fn access(port: u16, size: u32, write: bool, root: SmiRegs) -> SmiRegs {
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
    let mut gpr = root.gpr;
    // hv's instruction takes any other port from DX. The root's own may hold the port itself, so the
    // root keeps its RDX unless the handler changes it.
    if port != APM_CNT {
        gpr[RDX] = gpr[RDX] & !0xffff | u64::from(port);
    }
    let rdx = gpr[RDX];
    // SAFETY: this CPU holds the lock, and its word isn't `ACCESS`.
    unsafe {
        *COMMAND.0.get() = Command {
            port,
            size,
            write,
            registers: Registers {
                gpr,
                rflags: RFLAGS_CLEAR | if root.carry { CF } else { 0 },
            },
        }
    };
    me.smi.store(ACCESS, Ordering::Release);
    smp::kick(me);
    if !wait(|| me.smi.load(Ordering::Acquire) == RUNS) {
        stop::fatal(|| error!("SMI command: CPU {} takes no NMI", me.index));
    }
    // SAFETY: as above.
    let Registers { mut gpr, rflags } = unsafe { (*COMMAND.0.get()).registers };
    // The firmware's handler may have taken long, which is no fault of hv's.
    watchdog::restart();
    for cpu in stop::others(me) {
        cpu.smi.store(RUNS, Ordering::Release);
    }
    lock.unlock();
    if gpr[RDX] == rdx {
        gpr[RDX] = root.gpr[RDX];
    }
    SmiRegs {
        gpr,
        carry: rflags & CF != 0,
    }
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

global_asm!(
    // An SMI's handler may change every register but RSP, and the flags, so what waits for one keeps
    // nothing in a register, and looks twice before it goes on: a command's SMI comes to each CPU at
    // most once, so it can't come between both comparisons and their jumps, and no other SMI changes a
    // register or the flags.
    //
    // hv's NMI entry has RAX, RCX, RDX, RSI, RDI, and R8 to R11 on the stack by now, below the
    // processor's frame.
    ".global hv_smi_hold",
    "hv_smi_hold:",
    ".irp register, rbx,rbp,r12,r13,r14,r15",
    "push \\register",
    ".endr",
    "pushfq",
    ".irp register, eax,ebx,ecx,edx,esi,edi,ebp,r8d,r9d,r10d,r11d,r12d,r13d,r14d,r15d",
    "xor \\register, \\register",
    ".endr",
    "mov dword ptr gs:[{smi}], {held}",
    "call hv_smi_wait",
    "popfq",
    ".irp register, r15,r14,r13,r12,rbp,rbx",
    "pop \\register",
    ".endr",
    "ret",
    // hv's exception entry has every register on the stack by now. If this CPU makes the access, it
    // counts down as after one, and then `hv_smi_wait` returns at once, as on a CPU that isn't held.
    ".global hv_smi_exception",
    "hv_smi_exception:",
    "cmp dword ptr gs:[{smi}], {access}",
    "je 2f",
    "cmp dword ptr gs:[{smi}], {access}",
    "jne hv_smi_wait",
    "2:",
    "push {spins}",
    "3:",
    "dec dword ptr [rsp]",
    "jns 3b",
    "dec dword ptr [rsp]",
    "jns 3b",
    "lea rsp, [rsp + 8]",
    // Waits while this CPU is held and hv isn't stopping.
    "hv_smi_wait:",
    "pause",
    "cmp dword ptr [rip + {stopping}], 0",
    "jne 4f",
    "cmp dword ptr gs:[{smi}], {held}",
    "je hv_smi_wait",
    "4:",
    "cmp dword ptr [rip + {stopping}], 0",
    "jne 5f",
    "cmp dword ptr gs:[{smi}], {held}",
    "je hv_smi_wait",
    "5:",
    "ret",
    // Each access's function calls `hv_smi_enter`, which puts hv's registers and RFLAGS on the stack,
    // with the address of the access's below them, and then the countdown, and loads the access's.
    // From there to the end of `hv_smi_leave`'s stores, hv finds everything by RSP alone.
    "hv_smi_enter:",
    "pop rax",
    ".irp register, rbx,rbp,r12,r13,r14,r15",
    "push \\register",
    ".endr",
    "pushfq",
    "push rdi",
    "push {spins}",
    "push rax",
    "push qword ptr [rdi + {rflags}]",
    "popfq",
    "mov rax, qword ptr [rdi]",
    "mov rcx, qword ptr [rdi + 8]",
    "mov rdx, qword ptr [rdi + 16]",
    "mov rbx, qword ptr [rdi + 24]",
    "mov rbp, qword ptr [rdi + 40]",
    "mov rsi, qword ptr [rdi + 48]",
    "mov r8, qword ptr [rdi + 64]",
    "mov r9, qword ptr [rdi + 72]",
    "mov r10, qword ptr [rdi + 80]",
    "mov r11, qword ptr [rdi + 88]",
    "mov r12, qword ptr [rdi + 96]",
    "mov r13, qword ptr [rdi + 104]",
    "mov r14, qword ptr [rdi + 112]",
    "mov r15, qword ptr [rdi + 120]",
    "mov rdi, qword ptr [rdi + 56]",
    "ret",
    // The access is made. DEC, MOV, XCHG, LEA, and POP leave CF as the handler left it.
    "hv_smi_leave:",
    "6:",
    "dec dword ptr [rsp]",
    "jns 6b",
    "dec dword ptr [rsp]",
    "jns 6b",
    "lea rsp, [rsp + 8]",
    "xchg rdi, qword ptr [rsp]",
    "mov qword ptr [rdi], rax",
    "mov qword ptr [rdi + 8], rcx",
    "mov qword ptr [rdi + 16], rdx",
    "mov qword ptr [rdi + 24], rbx",
    "mov qword ptr [rdi + 40], rbp",
    "mov qword ptr [rdi + 48], rsi",
    "mov qword ptr [rdi + 64], r8",
    "mov qword ptr [rdi + 72], r9",
    "mov qword ptr [rdi + 80], r10",
    "mov qword ptr [rdi + 88], r11",
    "mov qword ptr [rdi + 96], r12",
    "mov qword ptr [rdi + 104], r13",
    "mov qword ptr [rdi + 112], r14",
    "mov qword ptr [rdi + 120], r15",
    "pop qword ptr [rdi + 56]",
    "pushfq",
    "pop qword ptr [rdi + {rflags}]",
    "popfq",
    ".irp register, r15,r14,r13,r12,rbp,rbx",
    "pop \\register",
    ".endr",
    "ret",
    ".macro smi_access name, access:vararg",
    ".global hv_smi_\\name",
    "hv_smi_\\name:",
    "call hv_smi_enter",
    "\\access",
    "jmp hv_smi_leave",
    ".endm",
    "smi_access out8, out {port}, al",
    "smi_access out16, out {port}, ax",
    "smi_access out32, out {port}, eax",
    "smi_access out8_dx, out dx, al",
    "smi_access out16_dx, out dx, ax",
    "smi_access out32_dx, out dx, eax",
    "smi_access in8, in al, {port}",
    "smi_access in16, in ax, {port}",
    "smi_access in32, in eax, {port}",
    "smi_access in8_dx, in al, dx",
    "smi_access in16_dx, in ax, dx",
    "smi_access in32_dx, in eax, dx",
    smi = const offset_of!(PerCpu, smi),
    held = const HELD,
    access = const ACCESS,
    stopping = sym stop::STOPPING,
    spins = const SPINS,
    rflags = const offset_of!(Registers, rflags),
    port = const APM_CNT,
);
