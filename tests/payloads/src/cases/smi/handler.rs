// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The payload's SMI handler, its mailbox, and the code that gives it commands.
//!
//! Each CPU runs a copy of its own, in plain RAM: a reset gives every CPU the same SMBASE, whose
//! handler and save area only one CPU can use at a time, so the first command on each CPU moves its
//! SMBASE. After that, the handlers do as a firmware's do: each waits for the others to come to the
//! same command, and then changes its own CPU's saved registers, if the case wants it to.
//!
//! Under TCG, an SMI that comes while a CPU runs a guest of SVM's leaves the guest's intercepts on
//! in SMM, so the handler has no instruction that hv intercepts, such as PAUSE.

use core::arch::{asm, global_asm};
use core::mem::{offset_of, size_of};
use core::ptr;
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use crate::boot::Info;
use crate::time;

/// The chipset's SMI command port (APM_CNT), and the case's command, which means nothing to QEMU.
pub const PORT: u8 = 0xb2;
pub const COMMAND: u8 = 0x5a;
/// The most CPUs that the handler serves.
pub const CPUS: usize = 4;
/// The general-purpose registers, in the save area's order: R15 to R8, RDI, RSI, RBP, RSP, RBX,
/// RDX, RCX, and RAX.
pub type Registers = [u64; 16];
pub const RSP: usize = 11;
pub const RAX: usize = 15;
/// CF's place, after the registers.
pub const CARRY: usize = 16;

/// The SMBASE that a reset gives every CPU, and how far apart the case puts them. SMM starts at
/// SMBASE + 8000h, and saves the CPU's state in the 200h bytes below SMBASE + 10000h.
const SMBASE: u32 = 0x3_0000;
const STRIDE_SHIFT: u32 = 10;
const STRIDE: u32 = 1 << STRIDE_SHIFT;
const ENTRY: u32 = 0x8000;
/// The save area's SMBASE, RFLAGS, and R15, which the other registers follow. QEMU and KVM lay it
/// out as AMD's processors do, whatever the CPU's vendor (APM Vol. 2, Table 10-1).
const SAVED_SMBASE: u32 = 0xff00;
const SAVED_RFLAGS: u32 = 0xff70;
const SAVED_REGISTERS: u32 = 0xff80;
/// The mailbox's page, and all the memory that the case takes: the handlers' page, the mailbox's,
/// and the two of the save areas.
const MAILBOX: u32 = 0x3_9000;
const MEMORY: [(u64, u64); 2] = [(0x3_8000, 0x2000), (0x3_f000, 0x2000)];
/// How long a handler waits for another CPU's before it gives up, in 2^32 cycles of the TSC: about
/// ten seconds, since a hypervisor may leave a vCPU standing for a while.
const PATIENCE: u32 = 8;
/// How long the handlers may take to be done with a command, in microseconds.
const SETTLE_US: u64 = 30_000_000;
/// How long a CPU that gave a command waits for the SMI, in turns of a loop. QEMU raises it at once,
/// but TCG takes it only at the next branch.
const WAIT: u32 = 10_000;

/// What the case and the handlers share.
#[repr(C)]
pub struct Mailbox {
    /// The SMBASE that the next SMI gives its CPU, or 0. The handler does nothing else then.
    relocate: AtomicU32,
    /// How many CPUs an SMI reaches.
    cpus: AtomicU32,
    /// The CPUs whose registers the handler changes, one bit for each: it adds 1 to each register
    /// but RSP, and complements CF.
    change: AtomicU32,
    /// Whether a handler waited for another CPU's in vain.
    pub late: AtomicU32,
    /// Whether the BSP watches its registers ([`smi_watch`]), and whether it's to stop.
    pub watching: AtomicU32,
    pub stop: AtomicU32,
    records: [Record; CPUS],
}

/// What a CPU's handler records.
#[repr(C)]
struct Record {
    /// How many commands it has come to, and how many it's done with.
    runs: AtomicU32,
    done: AtomicU32,
    /// The TSC's bits 63:32 at which it stops waiting for another CPU's.
    until: AtomicU32,
    /// The bits that any command found set in the CPU's registers, since [`expect`].
    seen: [AtomicU64; 16],
}

unsafe extern "C" {
    static smi_handler: u8;
    static smi_handler_end: u8;
    /// Loads the registers but RSP from `registers`, clears CF, writes AL to the command port, waits
    /// for the SMI, and stores the registers back. Returns CF.
    ///
    /// # Safety
    ///
    /// The handler is in place, and changes nothing but the registers and CF.
    pub fn smi_command(registers: &mut Registers) -> u64;
    /// Loads R15 to R8, RDI, RSI, and RBP from `registers`, runs CPUID until the mailbox's `stop`,
    /// and stores them back.
    ///
    /// # Safety
    ///
    /// The mailbox is in place, and no SMI's handler changes RSP.
    pub fn smi_watch(registers: &mut Registers);
}

/// How the case gives a command besides [`smi_command`]'s byte.
#[derive(Clone, Copy)]
pub enum Width {
    Word,
    Doubleword,
    /// As the second byte of a word, at the port below.
    PortBelow,
    /// As the third byte of a doubleword, two ports below.
    TwoBelow,
}

/// Gives a command as `width` says.
///
/// # Safety
///
/// The handler is in place, and changes no registers.
pub unsafe fn command(width: Width) {
    let word = u16::from(COMMAND);
    // SAFETY: a command only runs the handler, which changes the mailbox, as the compiler knows
    // without `nomem`.
    unsafe {
        match width {
            Width::Word => {
                asm!("out {}, ax", const PORT, in("ax") word, options(nostack, preserves_flags))
            }
            Width::Doubleword => {
                asm!("out {}, eax", const PORT, in("eax") u32::from(word), options(nostack, preserves_flags))
            }
            Width::PortBelow => {
                asm!("out dx, ax", in("dx") u16::from(PORT) - 1, in("ax") word << 8, options(nostack, preserves_flags))
            }
            Width::TwoBelow => {
                asm!("out dx, eax", in("dx") u16::from(PORT) - 2, in("eax") u32::from(word) << 16, options(nostack, preserves_flags))
            }
        }
    }
}

/// The mailbox, once [`install`] has found its page.
pub fn mailbox() -> &'static Mailbox {
    // SAFETY: the page is RAM that nothing else uses, the boot page tables identity-map it, and
    // every field is atomic: the handlers' accesses are aligned, and so atomic too.
    unsafe { &*(MAILBOX as *const Mailbox) }
}

/// Copies the handler to where SMM starts on each of `count` CPUs, and clears the mailbox, if the
/// memory for both, and for the save areas, is RAM that neither the loader nor its boot information
/// uses.
pub fn install(boot: &Info, count: usize) -> bool {
    let cmdline = (boot.cmdline.as_ptr() as u64, boot.cmdline.len() as u64 + 1);
    let used = [(boot.address, boot.size), cmdline];
    let free = |&(base, size): &(u64, u64)| {
        let mut ram = boot.memory.regions().iter().filter(|r| r.is_ram());
        ram.any(|region| region.holds(base, size))
            && used
                .iter()
                .all(|&(at, len)| at + len <= base || base + size <= at)
    };
    let len = &raw const smi_handler_end as usize - &raw const smi_handler as usize;
    if count > CPUS || len > STRIDE as usize || !MEMORY.iter().all(free) {
        return false;
    }
    for n in 0..count as u32 {
        let entry = SMBASE + n * STRIDE + ENTRY;
        // SAFETY: the memory is free RAM, which the boot page tables identity-map.
        unsafe { ptr::copy_nonoverlapping(&raw const smi_handler, entry as *mut u8, len) };
    }
    // SAFETY: as above, and a mailbox is integers, for which zero is a value.
    unsafe { ptr::write_bytes(MAILBOX as *mut Mailbox, 0, 1) };
    mailbox().cpus.store(count as u32, Ordering::Release);
    true
}

/// Has the next command, which must reach CPU `n` alone, move that CPU's SMBASE to its own copy of
/// the handler.
pub fn relocate_next(n: usize) {
    mailbox()
        .relocate
        .store(SMBASE + n as u32 * STRIDE, Ordering::Release);
}

/// Whether a handler has moved its CPU's SMBASE since [`relocate_next`].
pub fn relocated() -> bool {
    mailbox().relocate.load(Ordering::Acquire) == 0
}

/// Whether every CPU's handler is done with the last command, all of which have come to it: until
/// then, the mailbox is still theirs, though the command is over on the CPU that gave it.
pub fn settled() -> bool {
    let done = |record: &Record| {
        record.done.load(Ordering::Acquire) == record.runs.load(Ordering::Acquire)
    };
    // Once a handler has waited in vain, the one that it waited for may come at any time.
    time::wait_for(SETTLE_US, || mailbox().records.iter().all(done))
        && mailbox().late.load(Ordering::Acquire) == 0
}

/// Has the handler change the registers of the CPUs whose bits are set in `change` from now on, and
/// forget which registers it has seen. The handlers must have [`settled`].
pub fn expect(change: u32) {
    let mailbox = mailbox();
    mailbox.change.store(change, Ordering::Release);
    for seen in mailbox.records.iter().flat_map(|record| &record.seen) {
        seen.store(0, Ordering::Release);
    }
}

/// How many commands each CPU's handler has come to.
pub fn runs() -> [u32; CPUS] {
    (mailbox().records.each_ref()).map(|record| record.runs.load(Ordering::Acquire))
}

/// The bits that the handler has found set in CPU `n`'s registers since [`expect`].
pub fn seen(n: usize) -> Registers {
    (mailbox().records[n].seen.each_ref()).map(|seen| seen.load(Ordering::Acquire))
}

global_asm!(
    r#"
    .section .text.smi, "ax"
    .code16
    .global smi_handler
smi_handler:
    /* SMM starts here in 16-bit code, whose segment starts at the CPU's SMBASE, with flat data
       segments. RSM brings back every register, so the handler can use them all. */
    xor ebx, ebx
    mov bx, cs
    shl ebx, 4                          /* EBX: the CPU's SMBASE */
    mov esi, {mailbox}
    mov eax, dword ptr [esi + {relocate}]
    test eax, eax
    jz 1f
    mov dword ptr [ebx + {saved_smbase}], eax
    mov dword ptr [esi + {relocate}], 0
    rsm
1:
    mov ebp, ebx
    sub ebp, {smbase}
    shr ebp, {stride_shift}             /* EBP: the CPU's number */
    imul edi, ebp, {record}
    lea edi, [esi + edi + {records}]    /* EDI: its record */
    mov ebx, dword ptr [edi + {runs}]
    inc ebx
    mov dword ptr [edi + {runs}], ebx   /* EBX: how many commands it has come to */
    /* Wait until every CPU has come to as many. Once one has waited in vain, none waits again. */
    rdtsc
    add edx, {patience}
    mov dword ptr [edi + {until}], edx
    mov ebp, dword ptr [esi + {cpus}]
    lea ecx, [esi + {records}]
2:
    cmp dword ptr [ecx + {runs}], ebx
    jae 3f
    cmp dword ptr [esi + {late}], 0
    jne 4f
    rdtsc
    cmp edx, dword ptr [edi + {until}]
    jb 2b
    mov dword ptr [esi + {late}], 1
    jmp 4f
3:
    add ecx, {record}
    dec ebp
    jnz 2b
4:
    xor ebx, ebx
    mov bx, cs
    shl ebx, 4                          /* EBX and EBP: the SMBASE and the number again */
    mov ebp, ebx
    sub ebp, {smbase}
    shr ebp, {stride_shift}
    xor edx, edx
    bt dword ptr [esi + {change}], ebp
    setc dl                             /* EDX: 1 if the CPU's registers are to change, else 0 */
    xor ecx, ecx
5:
    mov eax, dword ptr [ebx + ecx + {saved}]
    or dword ptr [edi + ecx + {seen}], eax
    mov eax, dword ptr [ebx + ecx + {saved} + 4]
    or dword ptr [edi + ecx + {seen} + 4], eax
    cmp ecx, 8 * {rsp}
    je 6f
    add dword ptr [ebx + ecx + {saved}], edx
    adc dword ptr [ebx + ecx + {saved} + 4], 0
6:
    add ecx, 8
    cmp ecx, 8 * 16
    jne 5b
    xor dword ptr [ebx + {saved_rflags}], edx
    mov eax, dword ptr [edi + {runs}]
    mov dword ptr [edi + {done}], eax
    rsm
    .global smi_handler_end
smi_handler_end:

    /* Both functions keep the registers' address on top of the stack, since every register but RSP
       is the case's. */
    .macro smi_enter
    push rbx
    push rbp
    push r12
    push r13
    push r14
    push r15
    push rdi
    .endm
    .macro smi_leave
    pop rdi
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
    .endm
    .macro smi_load
    mov r15, [rdi]
    mov r14, [rdi + 8]
    mov r13, [rdi + 16]
    mov r12, [rdi + 24]
    mov r11, [rdi + 32]
    mov r10, [rdi + 40]
    mov r9, [rdi + 48]
    mov r8, [rdi + 56]
    mov rsi, [rdi + 72]
    mov rbp, [rdi + 80]
    .endm
    /* RDI: the registers' address again, with its own value on top of the stack. */
    .macro smi_store
    xchg rdi, [rsp]
    mov [rdi], r15
    mov [rdi + 8], r14
    mov [rdi + 16], r13
    mov [rdi + 24], r12
    mov [rdi + 32], r11
    mov [rdi + 40], r10
    mov [rdi + 48], r9
    mov [rdi + 56], r8
    mov [rdi + 72], rsi
    mov [rdi + 80], rbp
    mov r8, [rsp]
    mov [rdi + 64], r8
    .endm

    .section .text.smi64, "ax"
    .code64
    .global smi_command
smi_command:
    smi_enter
    sub rsp, 8                          /* below the address: how long to wait */
    mov dword ptr [rsp], {wait}
    smi_load
    mov rbx, [rdi + 96]
    mov rdx, [rdi + 104]
    mov rcx, [rdi + 112]
    mov rax, [rdi + 120]
    mov rdi, [rdi + 64]
    clc
    out {port}, al
7:
    dec dword ptr [rsp]                 /* leaves CF alone */
    jnz 7b
    lea rsp, [rsp + 8]
    smi_store
    mov [rdi + 96], rbx
    mov [rdi + 104], rdx
    mov [rdi + 112], rcx
    mov [rdi + 120], rax
    setc al
    movzx eax, al
    smi_leave

    .global smi_watch
smi_watch:
    smi_enter
    smi_load
    mov rdi, [rdi + 64]
    mov dword ptr [{watching}], 1
8:
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp dword ptr [{stop}], 0
    je 8b
    mov dword ptr [{watching}], 0
    smi_store
    smi_leave
"#,
    mailbox = const MAILBOX,
    relocate = const offset_of!(Mailbox, relocate),
    cpus = const offset_of!(Mailbox, cpus),
    change = const offset_of!(Mailbox, change),
    late = const offset_of!(Mailbox, late),
    records = const offset_of!(Mailbox, records),
    record = const size_of::<Record>(),
    runs = const offset_of!(Record, runs),
    done = const offset_of!(Record, done),
    seen = const offset_of!(Record, seen),
    smbase = const SMBASE,
    stride_shift = const STRIDE_SHIFT,
    saved_smbase = const SAVED_SMBASE,
    saved_rflags = const SAVED_RFLAGS,
    saved = const SAVED_REGISTERS,
    rsp = const RSP,
    patience = const PATIENCE,
    until = const offset_of!(Record, until),
    wait = const WAIT,
    port = const PORT,
    watching = const MAILBOX as usize + offset_of!(Mailbox, watching),
    stop = const MAILBOX as usize + offset_of!(Mailbox, stop),
);
