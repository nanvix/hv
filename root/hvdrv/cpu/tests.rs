// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// CPUID leaf 0's vendor registers, EBX, EDX, and ECX, on AMD's, Hygon's, and Intel's processors:
/// "AuthenticAMD", "HygonGenuine", and "GenuineIntel", four bytes each, the first in the low byte.
const AMD: [u32; 3] = [0x6874_7541, 0x6974_6e65, 0x444d_4163];
const HYGON: [u32; 3] = [0x6f67_7948, 0x6e65_476e, 0x656e_6975];
const INTEL: [u32; 3] = [0x756e_6547, 0x4965_6e69, 0x6c65_746e];

/// CPUID leaf 0 with the vendor registers `[ebx, edx, ecx]`.
fn leaf([ebx, edx, ecx]: [u32; 3]) -> CpuidResult {
    CpuidResult {
        eax: 0x10,
        ebx,
        ecx,
        edx,
    }
}

#[test]
fn takes_vmmcall_on_amds_and_hygons_processors() {
    assert!(takes_vmmcall(leaf(AMD)));
    assert!(takes_vmmcall(leaf(HYGON)));
}

#[test]
fn takes_vmcall_on_other_processors() {
    assert!(!takes_vmmcall(leaf(INTEL)));
    assert!(!takes_vmmcall(leaf([0; 3])));
    // AMD's registers in the order EBX, ECX, EDX, which isn't the vendor string's.
    let [ebx, edx, ecx] = AMD;
    assert!(!takes_vmmcall(leaf([ebx, ecx, edx])));
}
