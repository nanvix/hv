// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::insn::Mode;

use super::prefixes;

const LONG: Mode = Mode::Long;
const PROTECTED: Mode = Mode::Legacy { d: true };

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
