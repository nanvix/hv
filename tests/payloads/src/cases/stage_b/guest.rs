// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The child's code, which the case copies to the child's code page, as smp.rs copies the AP
//! trampoline: VP 1's real-mode code, which its SIPI starts at the page's first byte, and its
//! interrupt handlers, then VP 0's 64-bit code. Its addresses are offsets from its start, which
//! lies at the page's first byte. The VPs keep what they read in the data page, whose slots the
//! BSP reads once their dispatches return, and each step ends with an exit that hands the BSP the
//! next one: an OUT to [`PORT`], an IPI that ends the sender's run, or a halt.

use core::arch::global_asm;

use hv_abi::hypercall::PAGE_SIZE;

use super::VP0_ID;

/// The port that the VPs write.
pub const PORT: u16 = 0xe9;
/// The guest pages of the child's code and data. The code page is also VP 1's SIPI page, which
/// starts it at 0400:0000. Then the guest page where hv writes the child's hypercall page.
pub const CODE_PAGE: u64 = 4;
pub const DATA_PAGE: u64 = 5;
pub const HYPERCALL_PAGE: u64 = 7;
/// VP 1's interrupts: its timer's, the fixed IPI's, AssertInterrupt's, and 0303h's, and the second
/// fixed IPI's, while VP 1 runs on an AP.
pub const TIMER: u8 = 0x30;
pub const IPI: u8 = 0x31;
pub const ASSERTED: u8 = 0x32;
pub const VIRTUAL: u8 = 0x33;
pub const KICK: u8 = 0x34;
/// The vectors that VP 1's handlers serve, in their order: each handler takes 4 bytes.
pub const VECTORS: [u8; 5] = [TIMER, IPI, ASSERTED, VIRTUAL, KICK];
/// The IPI that VPs send each other without end (`storm`), whose handler at VP 1 makes no exit to
/// the VMM (`stage_b_quiet`).
pub const QUIET: u8 = 0x35;
/// The data page's slots, by byte offset, each a quadword: the timer's lead, which the BSP writes,
/// the deadline that VP 1 sets, what VP 0 reads, an MSR's EDX:EAX or CR8, and VP 1's count, in its
/// low doubleword.
pub const DELAY: usize = 0x00;
pub const DEADLINE: usize = 0x08;
pub const CR8: usize = 0x10;
pub const TPR: usize = 0x18;
pub const ID: usize = 0x20;
pub const VERSION: usize = 0x28;
pub const BASE: usize = 0x30;
pub const TSC_DEADLINE: usize = 0x38;
pub const COUNT: usize = 0x40;
/// How many of the IPIs on [`QUIET`] VP 1 took, and how many VP 0 sent, each a doubleword. VP 1 counts
/// the ones that it sends in [`COUNT`].
pub const TOOK: usize = 0x48;
pub const SENT: usize = 0x50;
/// The BSP's list of MSR accesses for VP 1 (`stage_b_list`), from here on, each 16 bytes.
pub const LIST: usize = 0x100;
/// How far ahead VP 1 sets its deadline before it counts (`stage_b_arm`), in its TSC's high
/// doubleword: 2^40 cycles, minutes at any TSC's rate.
pub const FAR: u32 = 0x100;
/// How long VP 1 counts before it gives up, in its TSC's high doubleword: 2^37 cycles, longer than
/// the BSP waits for a run's end, and than the TSC moves with `kicks`' new offset.
const PATIENCE: u32 = 0x20;
/// The top of VP 1's real-mode stack, at the end of its low page, which holds its IVT.
const STACK: u16 = 0x1000;

/// Each slot's guest-physical address.
const fn at(slot: usize) -> u64 {
    (DATA_PAGE << 12) + slot as u64
}

global_asm!(
    r#"
    .section .text.stage_b, "ax"
    .global stage_b_guest
stage_b_guest:
    /* VP 1, from its SIPI: it writes CS, takes its data segment and stack, enters x2APIC mode
       and enables its APIC, puts the timer in TSC-deadline mode, and sets a deadline the BSP's
       lead ahead, which it keeps in the data page. Then it halts with interrupts on, for good. */
    .code16
    mov ax, cs
    out {port}, ax
    xor ax, ax
    mov ds, ax
    mov ss, ax
    mov sp, {stack}
    mov ecx, 0x1b                   /* IA32_APIC_BASE */
    rdmsr
    or ax, 1 << 10                  /* EXTD */
    wrmsr
    mov ecx, 0x80f                  /* the SVR: software-enabled, spurious vector FFh */
    mov eax, 0x1ff
    xor edx, edx
    wrmsr
    mov ecx, 0x832                  /* the LVT's timer entry: TSC-deadline mode */
    mov eax, 2 << 17 | {timer}
    wrmsr
    .global stage_b_timer
stage_b_timer:
    rdtsc
    add eax, dword ptr [{delay}]
    adc edx, dword ptr [{delay} + 4]
    mov dword ptr [{deadline}], eax
    mov dword ptr [{deadline} + 4], edx
    mov ecx, 0x6e0                  /* IA32_TSC_DEADLINE */
    wrmsr
2:  sti
    hlt
    jmp 2b

    /* VP 1's MSR accesses that the BSP lists in the data page (`counts`): for each, the MSR, whether
       to read it, and the value, which it writes, or reads into the list. MSR 0 ends the list, and
       VP 1 halts, as above. Until then its interrupts are off, since its handlers keep none of its
       registers. */
    .global stage_b_list
stage_b_list:
    cli
    mov si, {list}
16: mov ecx, dword ptr [si]
    test ecx, ecx
    jz 2b
    cmp dword ptr [si + 4], 0
    jne 17f
    mov eax, dword ptr [si + 8]
    mov edx, dword ptr [si + 12]
    wrmsr
    jmp 18f
17: rdmsr
    mov dword ptr [si + 8], eax
    mov dword ptr [si + 12], edx
18: add si, 16
    jmp 16b

    /* VP 1 on an AP: it sets its deadline far ahead first (stage_b_arm), or not (stage_b_spin),
       then counts, with interrupts on and without an exit. It gives up in the end, with an exit
       that writes 0, no handler's vector, so its run ends even if nothing else ends it. */
    .global stage_b_arm
stage_b_arm:
    rdtsc
    add edx, {far}
    mov dword ptr [{deadline}], eax
    mov dword ptr [{deadline} + 4], edx
    mov ecx, 0x6e0
    wrmsr
    .global stage_b_spin
stage_b_spin:
    sti
    rdtsc
    lea esi, [edx + {patience}]
5:  inc dword ptr [{count}]
    rdtsc
    cmp edx, esi
    jb 5b
    xor eax, eax
    out {port}, al
    jmp stage_b_spin

    /* VP 1 on an AP, against VP 0's IPIs on QUIET: it counts as stage_b_spin does, or it sends VP 0
       an IPI each time that it counts, and then waits until VP 0 has sent as many (stage_b_volley).
       First, it ends the interrupt whose handler it may have been in, before the EOI, when the BSP
       last stopped it. */
    .global stage_b_target
stage_b_target:
    call 8f
    jmp stage_b_spin
    .global stage_b_volley
stage_b_volley:
    call 8f
    sti
    rdtsc
    lea esi, [edx + {patience}]
6:  mov ecx, 0x830                  /* the ICR, to VP 0's x2APIC ID */
    mov edx, {vp0_id}
    mov eax, 0x4000 | {quiet}
    wrmsr
    inc dword ptr [{count}]
9:  rdtsc
    cmp edx, esi
    jae 13f
    mov eax, dword ptr [{sent}]
    sub eax, dword ptr [{count}]
    js 9b
    jmp 6b
13: xor eax, eax
    out {port}, al
    jmp stage_b_volley

8:  mov ecx, 0x80b                  /* EOI */
    xor eax, eax
    xor edx, edx
    wrmsr
    ret

    /* VP 1's handler of the IPI on QUIET: it ends the interrupt, counts it, and keeps the registers
       of the code that it interrupted, which may be about to write the ICR. */
    .global stage_b_quiet
stage_b_quiet:
    push eax
    push ecx
    push edx
    call 8b
    inc dword ptr [{took}]
    pop edx
    pop ecx
    pop eax
    iret

    /* VP 1's handlers, in VECTORS' order: each ends the interrupt, then writes its vector, so
       that one that the BSP cuts short at its OUT leaves no vector in service. */
    .global stage_b_handlers
stage_b_handlers:
    mov al, {timer}
    jmp 3f
    mov al, {ipi}
    jmp 3f
    mov al, {asserted}
    jmp 3f
    mov al, {virt}
    jmp 3f
    mov al, {kick}
    jmp 3f
3:  mov bl, al
    mov ecx, 0x80b                  /* EOI */
    xor eax, eax
    xor edx, edx
    wrmsr
    mov al, bl
    out {port}, al
    iret

    /* VP 0, in 64-bit mode with interrupts off: it enters x2APIC mode and enables its APIC,
       writes the TPR and reads CR8, writes CR8 and reads the TPR, reads the ID, the version, and
       IA32_APIC_BASE, and writes IA32_TSC_DEADLINE outside TSC-deadline mode, then reads it. Then,
       through the ICR, it sends VP 1 INIT, the SIPI to the code page, and a fixed IPI, and later
       another one, while VP 1 runs on an AP. Last, it makes the call, and sends the IPIs, that the
       BSP puts in its registers (stage_b_call, stage_b_send). The blob ends in 64-bit mode, the
       payload's own. */
    .code64
    .global stage_b_vp0
stage_b_vp0:
    mov ecx, 0x1b                   /* IA32_APIC_BASE */
    rdmsr
    or eax, 1 << 10                 /* EXTD */
    wrmsr
    mov ecx, 0x80f                  /* the SVR: software-enabled, spurious vector FFh */
    mov eax, 0x1ff
    xor edx, edx
    wrmsr
    mov ecx, 0x808                  /* the TPR: class 2 */
    mov eax, 0x20
    wrmsr
    mov rax, cr8
    mov qword ptr [{cr8}], rax
    mov eax, 5                      /* CR8: class 5 */
    mov cr8, rax
    rdmsr
    mov dword ptr [{tpr}], eax
    mov dword ptr [{tpr} + 4], edx
    mov ecx, 0x802                  /* the ID */
    rdmsr
    mov dword ptr [{id}], eax
    mov dword ptr [{id} + 4], edx
    mov ecx, 0x803                  /* the version */
    rdmsr
    mov dword ptr [{version}], eax
    mov dword ptr [{version} + 4], edx
    mov ecx, 0x1b
    rdmsr
    mov dword ptr [{base}], eax
    mov dword ptr [{base} + 4], edx
    mov ecx, 0x6e0                  /* IA32_TSC_DEADLINE, which ignores a write outside */
    mov eax, 0x9abcdef0             /* TSC-deadline mode */
    mov edx, 0x12345678
    wrmsr
    rdmsr
    mov dword ptr [{tsc_deadline}], eax
    mov dword ptr [{tsc_deadline} + 4], edx
    out {port}, al
    xor eax, eax
    mov cr8, rax
    mov ecx, 0x830                  /* the ICR, to x2APIC ID 1 */
    mov edx, 1
    mov eax, 0x4500                 /* INIT */
    wrmsr
    mov eax, 0x4600 | {code_page}   /* the SIPI */
    wrmsr
    mov eax, 0x4000 | {ipi}         /* fixed */
    wrmsr
    mov eax, 0x4000 | {kick}
    wrmsr
    out {port}, al
4:  hlt
    jmp 4b

    /* The BSP puts a TLFS call in RCX, RDX, and R8: VP 0 makes it as a guest does, through its
       hypercall page, whose instruction fits the CPU, on a stack at the data page's end. Its OUT
       then hands the BSP the call's result, in RAX. */
    .global stage_b_call
stage_b_call:
    mov esp, {data_end}
    mov eax, {hypercall}
    call rax
    out {port}, al
    jmp 4b

    /* The BSP puts the ICR in ECX and the IPI in EDX:EAX: VP 0 sends it twice in a row
       (stage_b_send_twice), or once (stage_b_send). */
    .global stage_b_send_twice
stage_b_send_twice:
    wrmsr
    .global stage_b_send
stage_b_send:
    wrmsr
    out {port}, al
    jmp 4b

    /* VP 0 on an AP: it sends the IPI in EDX:EAX, through the ICR in ECX, over and over, and counts.
       If EBX isn't 0, it waits after each one until VP 1 has sent as many (stage_b_volley). It gives
       up in the end, as VP 1 does. */
    .global stage_b_barrage
stage_b_barrage:
    mov r8d, eax
    mov r9d, edx
    rdtsc
    lea esi, [rdx + {patience}]
7:  mov eax, r8d
    mov edx, r9d
    wrmsr
    inc dword ptr [{sent}]
14: rdtsc
    cmp edx, esi
    jae 15f
    test ebx, ebx
    jz 7b
    mov eax, dword ptr [{count}]
    sub eax, dword ptr [{sent}]
    js 14b
    jmp 7b
15: out {port}, al
    jmp 4b
    .global stage_b_guest_end
stage_b_guest_end:
"#,
    port = const PORT,
    stack = const STACK,
    code_page = const CODE_PAGE,
    timer = const TIMER,
    ipi = const IPI,
    asserted = const ASSERTED,
    virt = const VIRTUAL,
    kick = const KICK,
    quiet = const QUIET,
    vp0_id = const VP0_ID,
    far = const FAR,
    patience = const PATIENCE,
    delay = const at(DELAY),
    deadline = const at(DEADLINE),
    cr8 = const at(CR8),
    tpr = const at(TPR),
    id = const at(ID),
    version = const at(VERSION),
    base = const at(BASE),
    tsc_deadline = const at(TSC_DEADLINE),
    count = const at(COUNT),
    took = const at(TOOK),
    sent = const at(SENT),
    list = const at(LIST),
    data_end = const at(PAGE_SIZE),
    hypercall = const HYPERCALL_PAGE << 12,
);

unsafe extern "C" {
    static stage_b_guest: u8;
    static stage_b_timer: u8;
    static stage_b_list: u8;
    static stage_b_arm: u8;
    static stage_b_spin: u8;
    static stage_b_target: u8;
    static stage_b_volley: u8;
    static stage_b_quiet: u8;
    static stage_b_handlers: u8;
    static stage_b_vp0: u8;
    static stage_b_call: u8;
    static stage_b_send_twice: u8;
    static stage_b_send: u8;
    static stage_b_barrage: u8;
    static stage_b_guest_end: u8;
}

/// The code, which the case copies to the code page's first byte.
pub fn code() -> &'static [u8] {
    let start = &raw const stage_b_guest;
    // SAFETY: the code lies between its two labels, in the image's text, which nothing writes.
    unsafe { core::slice::from_raw_parts(start, offset(&raw const stage_b_guest_end)) }
}

/// The offset of VP 1's code that sets its deadline, then halts, in the code page, which is its
/// code segment.
pub fn timer() -> usize {
    offset(&raw const stage_b_timer)
}

/// The offset of VP 1's code that makes the MSR accesses of the BSP's list, then halts.
pub fn list() -> usize {
    offset(&raw const stage_b_list)
}

/// The offsets of VP 1's entries for an AP in the code page: the one that sets its deadline far
/// ahead before it counts, and the one that only counts.
pub fn arm() -> usize {
    offset(&raw const stage_b_arm)
}

pub fn spin() -> usize {
    offset(&raw const stage_b_spin)
}

/// The offsets of VP 1's entries for an AP against VP 0's IPIs on [`QUIET`]: the one that only
/// counts, and the one that sends VP 0 an IPI each time, in turns with it.
pub fn target() -> usize {
    offset(&raw const stage_b_target)
}

pub fn volley() -> usize {
    offset(&raw const stage_b_volley)
}

/// The offset of VP 1's handler of the IPI on [`QUIET`].
pub fn quiet() -> usize {
    offset(&raw const stage_b_quiet)
}

/// The offset of VP 0's code that sends the IPI in its registers over and over.
pub fn barrage() -> usize {
    offset(&raw const stage_b_barrage)
}

/// The offset of VP 1's handlers in the code page.
pub fn handlers() -> usize {
    offset(&raw const stage_b_handlers)
}

/// The offset of VP 0's code in the code page.
pub fn vp0() -> usize {
    offset(&raw const stage_b_vp0)
}

/// The offset of VP 0's code that makes the TLFS call in its registers.
pub fn call() -> usize {
    offset(&raw const stage_b_call)
}

/// The offset of VP 0's code that sends the IPI in its registers: twice in a row if `twice`, or
/// once.
pub fn send(twice: bool) -> usize {
    offset(if twice {
        &raw const stage_b_send_twice
    } else {
        &raw const stage_b_send
    })
}

/// The offset of `label` from the code's start.
fn offset(label: *const u8) -> usize {
    label as usize - &raw const stage_b_guest as usize
}
