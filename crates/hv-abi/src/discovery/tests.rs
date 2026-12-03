// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn signature_reads_as_text_in_register_order() {
    let mut bytes = [0u8; 12];
    for (i, register) in SIGNATURE.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&register.to_le_bytes());
    }
    assert_eq!(&bytes, b"Nanvix hv\0\0\0");
}

#[test]
fn privileges_allow_exactly_their_classes() {
    assert!(Privileges::ROOT.allows(CallCode(0x0001)) && Privileges::ROOT.allows(CallCode(0x0502)));
    assert!(!Privileges::ROOT.allows(CallCode(0x0601)));
    assert!(!Privileges(1 << 1).allows(CallCode(0x0001)));
    assert!(!Privileges(u32::MAX).allows(CallCode(0x2001)));
}
