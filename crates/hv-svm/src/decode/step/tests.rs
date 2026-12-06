// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::insn::Mode;

use super::{loads_rflags, skip, sysret};

#[test]
fn a_step_runs_iret_but_not_what_saves_switches_or_holds_tf() {
    let (long, legacy) = (Mode::Long, Mode::Legacy { d: true });
    // IRET, with the bytes that a decode may need after it.
    let iret = [0xcf, 0x90, 0x90];
    assert!(!skip(&long, &iret, false) && !skip(&long, &iret, true));
    // Outside 64-bit code, an IRET with NT set returns from a task, whose switch saves EFLAGS.
    assert!(!skip(&legacy, &iret, false) && skip(&legacy, &iret, true));
    // PUSHF, INT3, MOV SS (8E /2), and WRMSR.
    for bytes in [
        [0x9c, 0x90, 0x90],
        [0xcc, 0x90, 0x90],
        [0x8e, 0xd0, 0x90],
        [0x0f, 0x30, 0x90],
    ] {
        assert!(skip(&long, &bytes, false));
    }
    // A far JMP through memory (FF /5) can switch tasks only outside 64-bit code.
    let far_jmp = [0xff, 0x28, 0x90];
    assert!(skip(&legacy, &far_jmp, false) && !skip(&long, &far_jmp, false));
    // Too few bytes after the prefixes, and a REX where the opcode should be.
    assert!(skip(&long, &[0x66, 0xcf], false) && skip(&long, &[0x48, 0x48, 0xcf, 0x90], false));
}

#[test]
fn popf_iret_and_64_bit_sysret_load_rflags() {
    let (long, legacy) = (Mode::Long, Mode::Legacy { d: true });
    assert!(loads_rflags(&long, &[0x9d]) && loads_rflags(&long, &[0x48, 0xcf]));
    assert!(loads_rflags(&long, &[0x0f, 0x07]) && !loads_rflags(&legacy, &[0x0f, 0x07]));
    assert!(!loads_rflags(&long, &[0x90]) && !loads_rflags(&long, &[]));
    // Of them, only 64-bit SYSRET's loaded TF traps before the instruction after it.
    assert!(sysret(&long, &[0x0f, 0x07]) && sysret(&long, &[0x48, 0x0f, 0x07]));
    assert!(!sysret(&legacy, &[0x0f, 0x07]) && !sysret(&long, &[0x48, 0xcf]));
    assert!(!sysret(&long, &[0x0f]) && !sysret(&long, &[0x0f, 0x05]));
}
