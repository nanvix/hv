// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const LOG: PhysRange = PhysRange {
    base: 0x400_0000,
    size: 68 << 10,
};

#[test]
fn appends_the_region_the_stage_and_the_boot() {
    let line = cmdline("console=ttyS0 ro", LOG, None).unwrap();
    assert_eq!(
        line,
        "console=ttyS0 ro memmap=68K$0x4000000 hv.bm.stage=native"
    );
    let line = cmdline("ro", LOG, Some(7)).unwrap();
    assert_eq!(
        line,
        "ro memmap=68K$0x4000000 hv.bm.stage=native hv.bm.seq=0007"
    );
    assert_eq!(cmdline("", PhysRange::default(), None).unwrap(), STAGE);
}

#[test]
fn refuses_what_would_lose_hvloaders_parameters() {
    let line = |user| cmdline(user, LOG, None);
    for user in ["ro --", "ro -- single", "\"--\" init=/bin/sh", "x\u{a0}--"] {
        assert_eq!(line(user), Err(Error::InitArgs), "{user:?}");
    }
    for user in ["ro --x", "--- x", "x-- y", "a=\"--\"", "a=\"b c\""] {
        assert!(line(user).is_ok(), "{user:?}");
    }
    assert_eq!(line("a=\"b c"), Err(Error::Quote));
    assert_eq!(line("ro\nsingle"), Err(Error::End));
    assert_eq!(line("ro\0single"), Err(Error::End));
}

#[test]
fn refuses_what_the_stub_would_cut() {
    let ours = " memmap=68K$0x4000000 hv.bm.stage=native".len();
    let longest = "x".repeat(MAX_LEN - ours);
    assert_eq!(cmdline(&longest, LOG, None).unwrap().len(), MAX_LEN);
    let error = cmdline(&format!("{longest}x"), LOG, None).unwrap_err();
    assert_eq!(error, Error::TooLong(MAX_LEN + 1));
    assert_eq!(
        error.to_string(),
        "the root's command line would be 2048 bytes with hvloader's parameters, more than the \
         2047 that Linux's EFI stub takes"
    );
}
