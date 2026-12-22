// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Gpr, Mov};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};

use super::super::tests::root;
use super::{code_mode, decode_mov, loaded, store_value};

const RAX: Gpr = Gpr {
    index: 0,
    high: false,
};

/// The root's code: 64-bit with EFER.LMA and CS.L, 16-bit in real mode and virtual-8086 mode, and
/// otherwise as CS.D says.
#[test]
fn decodes_in_the_roots_mode() {
    let mut b = root();
    assert!(matches!(code_mode(&b), Mode::Long));
    b.set_reg(Reg::Attributes(Segment::Cs), 0xc09b);
    assert!(matches!(code_mode(&b), Mode::Legacy { d: true }));
    b.set_reg(Reg::Efer, 0);
    b.set_reg(Reg::Rflags, 0x2_0002);
    assert!(matches!(code_mode(&b), Mode::Legacy { d: false }));
    b.set_reg(Reg::Rflags, 0x2);
    assert!(matches!(code_mode(&b), Mode::Legacy { d: true }));
    b.set_reg(Reg::Cr0, 0x10);
    assert!(matches!(code_mode(&b), Mode::Legacy { d: false }));
}

/// The same bytes are different MOVs in 64-bit and 16-bit code, and LOCK makes them none.
#[test]
fn finds_the_mov_in_the_roots_code() {
    let mut b = root();
    let rax = |index: u8, high: bool| index == 0 && !high;
    // mov rax, [rax]
    let rex_w = [0x48, 0x8b, 0x00];
    assert!(matches!(
        decode_mov(&b, &rex_w),
        Some((Mov::Load { size: 8, dst: Gpr { index, high } }, 3)) if rax(index, high)
    ));
    // mov word [rax + 4], 2
    let imm = [0x66, 0xc7, 0x40, 0x04, 0x02, 0x00];
    assert!(matches!(
        decode_mov(&b, &imm),
        Some((Mov::StoreImm { size: 2, imm: 2 }, 6))
    ));
    assert!(decode_mov(&b, &[0xf0, 0x89, 0x00]).is_none());
    assert!(decode_mov(&b, &[0x0f, 0x0b]).is_none());
    // In 16-bit code, 48h is DEC AX, and 8Bh 07h is mov ax, [bx].
    b.set_reg(Reg::Cr0, 0x10);
    b.set_reg(Reg::Efer, 0);
    b.set_reg(Reg::Attributes(Segment::Cs), 0x9b);
    assert!(decode_mov(&b, &rex_w).is_none());
    assert!(matches!(
        decode_mov(&b, &[0x8b, 0x07]),
        Some((Mov::Load { size: 2, dst: Gpr { index, high } }, 2)) if rax(index, high)
    ));
}
/// A load keeps the register's other bits for a byte or a word, zero-extends a doubleword, and
/// replaces the whole register for a quadword; AH takes bits 15:8.
#[test]
fn loads_write_their_register_as_the_processor_does() {
    let old = 0x1111_2222_3333_4444;
    let v = 0x5555_6666_7777_8899;
    let ah = Gpr {
        index: 0,
        high: true,
    };
    assert_eq!(
        [
            loaded(old, v, 1, &RAX),
            loaded(old, v, 1, &ah),
            loaded(old, v, 2, &RAX),
            loaded(old, v, 4, &RAX),
            loaded(old, v, 8, &RAX),
        ],
        [
            0x1111_2222_3333_4499,
            0x1111_2222_3333_9944,
            0x1111_2222_3333_8899,
            0x7777_8899,
            v
        ]
    );
}

/// A store writes the register's low bytes, or bits 15:8 for AH.
#[test]
fn stores_take_their_registers_low_bytes() {
    let r = 0x1111_2222_3333_4455;
    let ah = Gpr {
        index: 0,
        high: true,
    };
    assert_eq!(
        [
            store_value(1, &RAX, r),
            store_value(1, &ah, r),
            store_value(2, &RAX, r),
            store_value(4, &RAX, r),
            store_value(8, &RAX, r),
        ],
        [0x55, 0x44, 0x4455, 0x3333_4455, r]
    );
}
