// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The child's code, in 64-bit mode at CPL 0, which the case copies to the child's code page: VP
//! 0's program, then its handlers. The program moves CR8 around the interrupts that the BSP hands
//! hv, and writes a step's number to [`PORT`] wherever the BSP acts or looks. Each handler writes
//! its vector there, so the port shows what the VP took, and between which steps.

use core::arch::global_asm;

/// The port that the VP writes.
pub const PORT: u16 = 0xe9;

/// The vectors that the VP takes: an NMI's, one of class 3, which the BSP sets as the VP's pending
/// interruption, the one that hv holds, of class 4, one of class 6, and one of class 10, which the
/// second of the held events' registers has.
pub const NMI: u8 = 0x02;
pub const PIC: u8 = 0x31;
pub const HELD: u8 = 0x41;
pub const HIGHER: u8 = 0x61;
pub const HIGHEST: u8 = 0xa1;
/// The vectors that the handlers serve, in their order: each handler takes [`HANDLER`] bytes.
pub const VECTORS: [u8; 5] = [NMI, PIC, HELD, HIGHER, HIGHEST];
pub const HANDLER: usize = 8;

/// The program's steps, in order, with what the VP did since the one before: it set CR8 to 5 and
/// turned interrupts on.
pub const RAISED: u8 = 0x81;
/// Nothing.
pub const STILL: u8 = 0x82;
/// It set CR8 to 4.
pub const LEVEL: u8 = 0x83;
/// It set CR8 to 3.
pub const LOWERED: u8 = 0x84;
/// It turned interrupts off.
pub const OFF: u8 = 0x85;
/// It set CR8 to 4 and turned interrupts on.
pub const ON: u8 = 0x86;
/// It turned interrupts off, set CR8 to 3, and ran `STI; HLT`.
pub const WOKEN: u8 = 0x87;
/// It set CR8 to 15.
pub const TOP: u8 = 0x88;
/// Nothing, twice.
pub const AFTER_NMI: u8 = 0x89;
pub const AFTER_PIC: u8 = 0x8a;
/// It set CR8 to 0.
pub const BOTTOM: u8 = 0x8b;
/// It turned interrupts off, and then nothing.
pub const MASKED: u8 = 0x8c;
pub const HOLDING: u8 = 0x8d;
/// It turned interrupts on.
pub const DROPPED: u8 = 0x8e;
/// It turned interrupts off.
pub const SAVED: u8 = 0x8f;
/// It turned interrupts on.
pub const RESTORED: u8 = 0x90;

global_asm!(
    r#"
    .section .text.held, "ax"
    /* A step, and a new CR8. The NOP after each leaves the VP an instruction to take an interrupt
       before. */
    .macro held_step number
    mov al, \number
    out {port}, al
    nop
    .endm
    .macro held_cr8 class
    mov eax, \class
    mov cr8, rax
    nop
    .endm
    .macro held_handler vector
    push rax
    mov al, \vector
    out {port}, al
    pop rax
    iretq
    .endm

    .code64
    .global held_guest
held_guest:
    held_cr8 5
    sti
    nop
    held_step {raised}
    held_step {still}
    held_cr8 4
    held_step {level}
    held_cr8 3
    held_step {lowered}
    cli
    held_step {off}
    held_cr8 4
    sti
    nop
    held_step {on}
    cli
    held_cr8 3
    sti
    hlt
    held_step {woken}
    held_cr8 15
    held_step {top}
    held_step {after_nmi}
    held_step {after_pic}
    held_cr8 0
    held_step {bottom}
    cli
    held_step {masked}
    held_step {holding}
    sti
    nop
    held_step {dropped}
    cli
    held_step {saved}
    sti
    nop
    held_step {restored}
2:  hlt
    jmp 2b

    .global held_handlers
held_handlers:
    held_handler {nmi}
    held_handler {pic}
    held_handler {held}
    held_handler {higher}
    held_handler {highest}
    .global held_guest_end
held_guest_end:
    .purgem held_step
    .purgem held_cr8
    .purgem held_handler
"#,
    port = const PORT,
    raised = const RAISED,
    still = const STILL,
    level = const LEVEL,
    lowered = const LOWERED,
    off = const OFF,
    on = const ON,
    woken = const WOKEN,
    top = const TOP,
    after_nmi = const AFTER_NMI,
    after_pic = const AFTER_PIC,
    bottom = const BOTTOM,
    masked = const MASKED,
    holding = const HOLDING,
    dropped = const DROPPED,
    saved = const SAVED,
    restored = const RESTORED,
    nmi = const NMI,
    pic = const PIC,
    held = const HELD,
    higher = const HIGHER,
    highest = const HIGHEST,
);

unsafe extern "C" {
    static held_guest: u8;
    static held_handlers: u8;
    static held_guest_end: u8;
}

/// The code, which the case copies to the code page's first byte, where the program starts.
pub fn code() -> &'static [u8] {
    let start = &raw const held_guest;
    // SAFETY: the code lies between its two labels, in the image's text, which nothing writes.
    unsafe { core::slice::from_raw_parts(start, offset(&raw const held_guest_end)) }
}

/// The offset of the handlers in the code page.
pub fn handlers() -> usize {
    offset(&raw const held_handlers)
}

/// The offset of `label` from the code's start.
fn offset(label: *const u8) -> usize {
    label as usize - &raw const held_guest as usize
}
