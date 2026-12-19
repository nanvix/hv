// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::insn::{Insn, Mode};

use super::{decode, lock_allowed, operand_size, prefixes};

const LONG: Mode = Mode::Long;
const PROTECTED: Mode = Mode::Legacy { d: true };

/// The instruction that `bytes` decode to in code `mode`, and its length and LOCK.
fn decoded(mode: &Mode, bytes: &[u8]) -> Option<(Insn, u8, bool)> {
    decode(mode, bytes).map(|d| (d.insn, d.len, d.lock))
}

/// The name of instruction `i`, which the tests compare, since `Insn` has no `PartialEq`.
fn name(i: &Insn) -> &'static str {
    match i {
        Insn::Cpuid => "CPUID",
        Insn::Rdmsr => "RDMSR",
        Insn::Wrmsr => "WRMSR",
        Insn::Hlt => "HLT",
        Insn::Vmmcall => "VMMCALL",
        Insn::Xsetbv => "XSETBV",
        Insn::Monitor => "MONITOR",
        Insn::Mwait => "MWAIT",
        Insn::Monitorx => "MONITORX",
        Insn::Mwaitx => "MWAITX",
        Insn::Rdpmc => "RDPMC",
        Insn::Wbinvd => "WBINVD",
        Insn::Wbnoinvd => "WBNOINVD",
        Insn::Invd => "INVD",
        Insn::Pause => "PAUSE",
        Insn::MovFromCr { .. } => "MOV from CR",
        Insn::MovToCr { .. } => "MOV to CR",
        Insn::Clts => "CLTS",
        Insn::Lmsw { .. } => "LMSW",
        Insn::Smsw { .. } => "SMSW",
        Insn::Icebp => "ICEBP",
        Insn::IntN(_) => "INT n",
        Insn::Int3 => "INT3",
        Insn::Into => "INTO",
    }
}

#[test]
fn finds_each_instruction_and_its_length() {
    let cases: [(&[u8], &str, u8); 21] = [
        (&[0x0f, 0xa2], "CPUID", 2),
        (&[0x0f, 0x32], "RDMSR", 2),
        (&[0x0f, 0x30], "WRMSR", 2),
        (&[0xf4], "HLT", 1),
        (&[0x0f, 0x01, 0xd9], "VMMCALL", 3),
        (&[0x0f, 0x01, 0xd1], "XSETBV", 3),
        (&[0x0f, 0x01, 0xc8], "MONITOR", 3),
        (&[0x0f, 0x01, 0xc9], "MWAIT", 3),
        (&[0x0f, 0x01, 0xfa], "MONITORX", 3),
        (&[0x0f, 0x01, 0xfb], "MWAITX", 3),
        (&[0x0f, 0x33], "RDPMC", 2),
        (&[0x0f, 0x09], "WBINVD", 2),
        (&[0xf3, 0x0f, 0x09], "WBNOINVD", 3),
        (&[0x0f, 0x08], "INVD", 2),
        (&[0xf3, 0x90], "PAUSE", 2),
        (&[0x0f, 0x06, 0x90], "CLTS", 2),
        (&[0xf1], "ICEBP", 1),
        (&[0xcd, 0x80], "INT n", 2),
        (&[0xcc], "INT3", 1),
        // Prefixes from distinct groups count toward the length.
        (&[0x2e, 0x66, 0x0f, 0x32], "RDMSR", 4),
        (&[0xf2, 0x0f, 0x01, 0xd9], "VMMCALL", 4),
    ];
    for (bytes, insn, len) in cases {
        let d = decode(&LONG, bytes).expect("decodes");
        assert_eq!(
            (name(&d.insn), d.len, d.lock),
            (insn, len, false),
            "{bytes:x?}"
        );
    }
    assert!(matches!(
        decoded(&LONG, &[0xcd, 0x80]),
        Some((Insn::IntN(0x80), ..))
    ));
}

#[test]
fn reads_the_registers_of_control_register_moves() {
    // MOV RAX, CR0; with REX.R, MOV R9's CR8; and LOCK MOV CR0, AMD's MOV CR8.
    assert!(matches!(
        decoded(&LONG, &[0x0f, 0x20, 0xc0]),
        Some((Insn::MovFromCr { cr: 0, gpr: 0 }, 3, false))
    ));
    assert!(matches!(
        decoded(&LONG, &[0x45, 0x0f, 0x22, 0xc1]),
        Some((Insn::MovToCr { cr: 8, gpr: 9 }, 4, false))
    ));
    assert!(matches!(
        decoded(&PROTECTED, &[0xf0, 0x0f, 0x22, 0xc3]),
        Some((Insn::MovToCr { cr: 8, gpr: 3 }, 4, true))
    ));
    // LMSW AX and SMSW ECX in their register forms.
    assert!(matches!(
        decoded(&PROTECTED, &[0x0f, 0x01, 0xf0]),
        Some((Insn::Lmsw { gpr: 0 }, 3, false))
    ));
    assert!(matches!(
        decoded(&PROTECTED, &[0x0f, 0x01, 0xe1]),
        Some((Insn::Smsw { gpr: 1 }, 3, false))
    ));
}

#[test]
fn decodes_by_the_mode_of_the_code() {
    // 48h is REX.W in 64-bit code, and DEC EAX elsewhere.
    assert!(matches!(
        decoded(&LONG, &[0x48, 0x0f, 0xa2]),
        Some((Insn::Cpuid, 3, _))
    ));
    assert!(decoded(&PROTECTED, &[0x48, 0x0f, 0xa2]).is_none());
    // INTO is invalid in 64-bit code.
    assert!(matches!(
        decoded(&PROTECTED, &[0xce]),
        Some((Insn::Into, 1, _))
    ));
    assert!(decoded(&LONG, &[0xce]).is_none());
}

#[test]
fn refuses_what_the_model_leaves_open() {
    let refused: [&[u8]; 8] = [
        // Two operand-size overrides, from one group.
        &[0x66, 0x66, 0x0f, 0xa2],
        // XCHG R8, RAX, not PAUSE.
        &[0xf3, 0x41, 0x90],
        // NOP.
        &[0x90],
        // WBINVD's F2h form, and MCOMMIT in MONITORX's place.
        &[0xf2, 0x0f, 0x09],
        &[0xf3, 0x0f, 0x01, 0xfa],
        // VMMCALL with REX.B.
        &[0x41, 0x0f, 0x01, 0xd9],
        // Bytes that end inside the instruction.
        &[0x0f, 0x01],
        &[0x66],
    ];
    for bytes in refused {
        assert!(decode(&LONG, bytes).is_none(), "{bytes:x?}");
    }
}

#[test]
fn reads_prefixes_alone() {
    // LOCK IN AL, DX: the prefix check of an IOIO exit.
    let p = prefixes(&LONG, &[0xf0, 0xec]);
    assert_eq!((p.len, p.ok, p.lock, p.rex), (1, true, true, 0));
    let p = prefixes(&LONG, &[0x66, 0xf3, 0x4c, 0xe5, 0x10]);
    assert_eq!((p.len, p.ok, p.f3, p.rex), (3, true, true, 0x4c));
    assert!(!prefixes(&PROTECTED, &[0xf2, 0xf3, 0xec]).ok);
}

#[test]
fn counts_rex_only_in_64_bit_code_and_only_last() {
    // 48h is REX.W in 64-bit code, and DEC EAX elsewhere.
    assert_eq!(prefixes(&LONG, &[0x48, 0x0f, 0xa2]).len, 1);
    assert_eq!(prefixes(&PROTECTED, &[0x48, 0x0f, 0xa2]).len, 0);
    // The model counts the legacy prefixes, then one REX: a legacy prefix after a REX isn't
    // counted, and the decoder refuses such bytes.
    let p = prefixes(&LONG, &[0x48, 0x66, 0x0f, 0xa2]);
    assert_eq!((p.len, p.rex), (1, 0x48));
}

#[test]
fn only_control_register_moves_to_or_from_cr8_take_lock() {
    assert!(lock_allowed(&Insn::MovFromCr { cr: 8, gpr: 0 }));
    assert!(!lock_allowed(&Insn::MovToCr { cr: 0, gpr: 0 }));
    assert!(!lock_allowed(&Insn::Cpuid));
}

#[test]
fn smsws_operand_size_follows_the_default_66h_and_rex_w() {
    const REAL: Mode = Mode::Legacy { d: false };
    // SMSW EAX, then with 66h and with REX.W, in 64-bit code.
    assert_eq!(operand_size(&LONG, &[0x0f, 0x01, 0xe0]), 32);
    assert_eq!(operand_size(&LONG, &[0x66, 0x0f, 0x01, 0xe0]), 16);
    assert_eq!(operand_size(&LONG, &[0x66, 0x48, 0x0f, 0x01, 0xe0]), 64);
    // 66h selects the size that isn't the default.
    assert_eq!(operand_size(&PROTECTED, &[0x0f, 0x01, 0xe0]), 32);
    assert_eq!(operand_size(&PROTECTED, &[0x66, 0x0f, 0x01, 0xe0]), 16);
    assert_eq!(operand_size(&REAL, &[0x0f, 0x01, 0xe0]), 16);
    assert_eq!(operand_size(&REAL, &[0x66, 0x0f, 0x01, 0xe0]), 32);
}
