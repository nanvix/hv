// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{digest, mtrrs, smrr_elsewhere};

#[test]
fn lists_the_mtrrs_that_ia32_mtrrcap_reports() {
    // QEMU's 508H: the fixed ranges, write-combining, and 8 variable ranges.
    let all: Vec<u32> = mtrrs(0x508).collect();
    assert_eq!(all.len(), 1 + 11 + 16);
    assert_eq!(all[..2], [0x2ff, 0x250]);
    assert_eq!(all[11..13], [0x26f, 0x200]);
    assert_eq!(all.last(), Some(&0x20f));
    // Without the fixed ranges' bit, the pairs follow IA32_MTRR_DEF_TYPE.
    assert!(mtrrs(0x2).eq([0x2ff, 0x200, 0x201, 0x202, 0x203]));
    // hv takes 16 variable ranges; past them, it refuses to start, and 41's pairs would reach 250H.
    assert_eq!(mtrrs(0x510).count(), 1 + 11 + 32);
    assert_eq!(mtrrs(0x529).count(), 0);
}

#[test]
fn finds_the_processors_whose_smrr_isnt_at_the_ia32_msrs() {
    // Core 2: Merom (06_0FH) and Penryn (06_17H, its model's high nibble in extended model).
    assert!(smrr_elsewhere(0x0000_06f2));
    assert!(smrr_elsewhere(0x0001_0676));
    // Atom: Diamondville (06_1CH) and Lincroft (06_26H).
    assert!(smrr_elsewhere(0x0001_06c2));
    assert!(smrr_elsewhere(0x0002_0661));
    // Alder Lake (06_9AH) and Nehalem (06_1AH), whose SMRR is IA32's.
    assert!(!smrr_elsewhere(0x0009_06a4));
    assert!(!smrr_elsewhere(0x0001_06a5));
    // Zen 2, family 17H: its base family is 0FH, not 6, whatever its model.
    assert!(!smrr_elsewhere(0x0083_0f10));
}

#[test]
fn digests_bytes_as_fnv_1a() {
    // FNV-1a's 64-bit test vectors.
    assert_eq!(digest(b""), 0xcbf2_9ce4_8422_2325);
    assert_eq!(digest(b"a"), 0xaf63_dc4c_8601_ec8c);
    assert_eq!(digest(b"foobar"), 0x8594_4171_f739_67e8);
}
