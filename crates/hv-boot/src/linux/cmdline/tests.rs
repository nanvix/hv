// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use super::{Error, SUFFIX, write};

const MAX: u64 = 0x7ff;

/// The command line that `write` puts at offset 8 of a buffer of `0xee` bytes.
fn line(user: &[u8], max: u64) -> Result<Vec<u8>, Error> {
    let mut b = vec![0xee; 8 + max as usize + 1 + 8];
    let len = write(&mut b, 8, user, max)?;
    assert!(b[..8].iter().chain(&b[8 + len + 1..]).all(|&x| x == 0xee));
    Ok(b[8..8 + len + 1].to_vec())
}

#[test]
fn appends_hvs_parameters_and_a_nul() {
    let user = b"root=PARTUUID=0123 ro console=ttyS1,115200";
    let mut want = user.to_vec();
    want.extend_from_slice(
        b" efi=noruntime nmi_watchdog=0 mem_sleep_default=s2idle nohibernate x2apic_phys\0",
    );
    assert_eq!(line(user, MAX), Ok(want));
    assert_eq!(line(b"", MAX).unwrap(), [SUFFIX.as_slice(), b"\0"].concat());
}

#[test]
fn fits_the_kernels_cmdline_size() {
    let user = vec![b'x'; MAX as usize - SUFFIX.len()];
    assert_eq!(line(&user, MAX).unwrap().len(), MAX as usize + 1);
    let user = vec![b'x'; MAX as usize - SUFFIX.len() + 1];
    assert_eq!(line(&user, MAX), Err(Error::TooLong));
    assert_eq!(line(b"", SUFFIX.len() as u64 - 1), Err(Error::TooLong));
}

#[test]
fn refuses_a_nul_byte() {
    assert_eq!(line(b"ro\0quiet", MAX), Err(Error::Nul));
}

#[test]
fn refuses_arguments_for_init() {
    for user in [
        &b"ro -- single"[..],
        b"--",
        b"ro --",
        b"-- ro",
        b"ro\t--\nx",
        b"ro \"--\"",
        b"\"--\" ro",
        b"ro\xc2\xa0--",
        b"ro\xa0\"--\"\xa0x",
    ] {
        assert_eq!(line(user, MAX), Err(Error::InitArgs), "{user:?}");
    }
    for user in [
        &b"a--b"[..],
        b"--x",
        b"x--",
        b"a --- b",
        b"-",
        b"x\"--\"",
        b"\"--x\"",
        b"\"-\"-",
    ] {
        assert!(line(user, MAX).is_ok(), "{user:?}");
    }
}

#[test]
fn refuses_an_unpaired_quote() {
    for user in [&b"foo=\"unfinished"[..], b"\"", b"a=\"b\" c=\"d"] {
        assert_eq!(line(user, MAX), Err(Error::Quote), "{user:?}");
    }
    for user in [&b"acpi_osi=\"!Windows 2020\""[..], b"a=\"\" b=\"c d\""] {
        assert!(line(user, MAX).is_ok(), "{user:?}");
    }
}
