// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The MOV decoder on the forms that guests use for MMIO, as Linux's `readl` and `writel` compile
//! them, and on the bytes that it refuses.

use super::*;

/// The MOV that `bytes` decode to in code `mode`, as (kind, size, register or immediate, length):
/// kind 0 for a load, 1 for a store, 2 for a store of an immediate. A register is its index, plus
/// 16 for AH, CH, DH, or BH.
fn found(mode: Mode, bytes: &[u8]) -> Option<(u8, u8, u64, u8)> {
    let reg = |g: &Gpr| u64::from(g.index) + if g.high { 16 } else { 0 };
    decode(&mode, bytes).map(|d| match &d.mov {
        Mov::Load { size, dst } => (0, *size, reg(dst), d.len),
        Mov::Store { size, src } => (1, *size, reg(src), d.len),
        Mov::StoreImm { size, imm } => (2, *size, *imm, d.len),
    })
}

/// 64-bit code.
fn long() -> Mode {
    Mode::Long
}

/// `readl` and `writel` on a pointer in a register, and at an offset from it.
#[test]
fn decodes_linuxs_mmio_accesses() {
    // mov eax, [rdi]
    assert_eq!(found(long(), &[0x8b, 0x07]), Some((0, 4, 0, 2)));
    // mov eax, [rdi + 330h]
    assert_eq!(
        found(long(), &[0x8b, 0x87, 0x30, 0x03, 0, 0]),
        Some((0, 4, 0, 6))
    );
    // mov [rdi], esi
    assert_eq!(found(long(), &[0x89, 0x37]), Some((1, 4, 6, 2)));
    // mov dword [rdi + 0B0h], 0: the xAPIC's EOI
    assert_eq!(
        found(long(), &[0xc7, 0x87, 0xb0, 0, 0, 0, 0, 0, 0, 0]),
        Some((2, 4, 0, 10))
    );
    // mov r8d, [rdi], and mov rax, [rdi]
    assert_eq!(found(long(), &[0x44, 0x8b, 0x07]), Some((0, 4, 8, 3)));
    assert_eq!(found(long(), &[0x48, 0x8b, 0x07]), Some((0, 8, 0, 3)));
    // The bytes past the instruction don't matter.
    assert_eq!(found(long(), &[0x8b, 0x07, 0x90, 0x90]), Some((0, 4, 0, 2)));
}

/// Byte and word operands: AH without REX, SIL with it, and 66h's 16-bit forms.
#[test]
fn decodes_byte_and_word_operands() {
    // mov ah, [rdi], and mov sil, [rdi]
    assert_eq!(found(long(), &[0x8a, 0x27]), Some((0, 1, 16, 2)));
    assert_eq!(found(long(), &[0x40, 0x8a, 0x37]), Some((0, 1, 6, 3)));
    // mov [rdi], ax, and mov word [rdi], 1234h
    assert_eq!(found(long(), &[0x66, 0x89, 0x07]), Some((1, 2, 0, 3)));
    assert_eq!(
        found(long(), &[0x66, 0xc7, 0x07, 0x34, 0x12]),
        Some((2, 2, 0x1234, 5))
    );
    // mov byte [rdi], 0FFh: 66h doesn't change a byte's size.
    assert_eq!(
        found(long(), &[0x66, 0xc6, 0x07, 0xff]),
        Some((2, 1, 0xff, 4))
    );
    // mov qword [rdi], -1: the immediate is sign-extended.
    assert_eq!(
        found(long(), &[0x48, 0xc7, 0x07, 0xff, 0xff, 0xff, 0xff]),
        Some((2, 8, u64::MAX, 7))
    );
}

/// The memory operand's bytes: SIB, RIP-relative, memory offsets, and 16-bit addressing.
#[test]
fn takes_the_memory_operands_bytes() {
    // mov eax, [rsp]; mov eax, [0FEE00030h] through a SIB byte without a base; mov eax, [rip + d]
    assert_eq!(found(long(), &[0x8b, 0x04, 0x24]), Some((0, 4, 0, 3)));
    assert_eq!(
        found(long(), &[0x8b, 0x04, 0x25, 0x30, 0, 0xe0, 0xfe]),
        Some((0, 4, 0, 7))
    );
    assert_eq!(
        found(long(), &[0x8b, 0x05, 0x10, 0, 0, 0]),
        Some((0, 4, 0, 6))
    );
    // mov eax, [r12 + 8]: REX.B doesn't change SIB's need.
    assert_eq!(
        found(long(), &[0x41, 0x8b, 0x44, 0x24, 0x08]),
        Some((0, 4, 0, 5))
    );
    // mov eax, [moffs64], and with 67h, [moffs32]
    let moffs = [0xa1, 0x30, 0, 0xe0, 0xfe, 0, 0, 0, 0];
    assert_eq!(found(long(), &moffs), Some((0, 4, 0, 9)));
    assert_eq!(
        found(long(), &[0x67, 0xa1, 0x30, 0, 0xe0, 0xfe]),
        Some((0, 4, 0, 6))
    );
    // mov [moffs64], al
    assert_eq!(
        found(long(), &[0xa2, 0, 0, 0, 0, 0, 0, 0, 0]),
        Some((1, 1, 0, 9))
    );
    // 16-bit code: mov ax, [300h]; with 66h, mov eax, [300h]
    let real_mode = || Mode::Legacy { d: false };
    assert_eq!(
        found(real_mode(), &[0x8b, 0x06, 0, 0x03]),
        Some((0, 2, 0, 4))
    );
    assert_eq!(
        found(real_mode(), &[0x66, 0x8b, 0x06, 0, 0x03]),
        Some((0, 4, 0, 5))
    );
    // 32-bit code: mov eax, [ebx + 10h]; and 40h is INC there, not REX.
    let protected = || Mode::Legacy { d: true };
    assert_eq!(found(protected(), &[0x8b, 0x43, 0x10]), Some((0, 4, 0, 3)));
    assert_eq!(found(protected(), &[0x40, 0x8b, 0x43, 0x10]), None);
}

/// What the model leaves out, and bytes that end too soon.
#[test]
fn refuses_what_it_doesnt_cover() {
    for bytes in [
        // A register operand: mov eax, eax
        &[0x8b, 0xc0][..],
        // LOCK, and the repeat prefixes
        &[0xf0, 0x89, 0x07],
        &[0xf3, 0x89, 0x07],
        &[0xf2, 0xc7, 0x07, 0, 0, 0, 0],
        // Two segment overrides, and two operand-size overrides
        &[0x2e, 0x64, 0x89, 0x07],
        &[0x66, 0x66, 0x89, 0x07],
        // A REX that isn't right before the opcode
        &[0x48, 0x66, 0x89, 0x07],
        // C6h /1, and MOVZX
        &[0xc6, 0x4f, 0, 0],
        &[0x0f, 0xb6, 0x07],
        // Truncated: the displacement, the immediate, and the memory offset
        &[0x8b, 0x87, 0x30, 0x03],
        &[0xc7, 0x07, 0, 0],
        &[0xa1, 0, 0, 0, 0],
        &[],
    ] {
        assert_eq!(found(long(), bytes), None, "{bytes:x?}");
    }
}
