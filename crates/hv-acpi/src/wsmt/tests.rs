// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::table;

/// A WSMT with the protection flags `flags`.
fn with(flags: u32) -> Wsmt {
    Wsmt::parse(&table(b"WSMT", 1, &flags.to_le_bytes())).unwrap()
}

#[test]
fn reads_the_protection_flags() {
    assert_eq!(with(0x8000_0105), Wsmt { flags: 0x8000_0105 });
    let short = table(b"WSMT", 1, &[7, 0, 0]);
    assert_eq!(Wsmt::parse(&short), Err(Error::Length));
}

/// hv takes a WSMT with all three flags, whatever the reserved bits say.
#[test]
fn takes_all_three_promises() {
    for flags in [0b111, 0xffff_ffff] {
        assert_eq!(check(Some(with(flags))), Ok(()));
    }
}

/// Without a WSMT, or with a flag missing, hv refuses, and its line names each flag that's missing.
#[test]
fn names_what_the_firmware_does_not_promise() {
    let flags = |flags: u32| Some(with(flags));
    let cases = [
        (None, "it lists no WSMT"),
        (
            flags(0b110),
            "its WSMT's flags, 0x6, lack FIXED_COMM_BUFFERS",
        ),
        (
            flags(0b101),
            "its WSMT's flags, 0x5, lack COMM_BUFFER_NESTED_PTR_PROTECTION",
        ),
        (
            flags(0b011),
            "its WSMT's flags, 0x3, lack SYSTEM_RESOURCE_PROTECTION",
        ),
        (
            flags(0),
            "its WSMT's flags, 0x0, lack FIXED_COMM_BUFFERS, COMM_BUFFER_NESTED_PTR_PROTECTION, \
             SYSTEM_RESOURCE_PROTECTION",
        ),
    ];
    for (wsmt, why) in cases {
        let refusal = check(wsmt).unwrap_err();
        assert_eq!(
            Refused(refusal).to_string(),
            format!("hv refuses to start: the firmware doesn't vouch for its SMI handlers: {why}")
        );
    }
}
