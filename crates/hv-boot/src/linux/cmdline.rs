// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root kernel's command line: the one from `hv.toml`, followed by the parameters that hv
//! requires.
//!
//! hv appends its parameters, so they override any earlier value of the same parameter. Linux
//! hands everything after a `--` token, quoted or not, to init instead of parsing it, and reads
//! everything after an unpaired double quote as one quoted value. So hv refuses a command line
//! with either: its own parameters would land there.

use vstd::prelude::*;

use crate::bytes::{write_bytes, write_u8};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What hv appends. The root has no UEFI runtime services: hv's EFI system table, which carries
/// the SMBIOS entry points, has none. hv's cross-CPU kicks are NMIs, so the root's NMI watchdog
/// stays off. hv lets the root enter no ACPI sleep state but S5 (poweroff), and a refused
/// request hangs the root, so suspend stays in s2idle, and hibernation, whose image a freshly
/// booted hv couldn't resume anyway, is off. The root has no interrupt remapping, so a device
/// interrupt carries an 8-bit destination, which in x2APIC cluster mode reaches only the CPUs
/// with IDs below 8: the root uses physical destination mode, and hv requires every root CPU's
/// x2APIC ID to be below 255.
pub const SUFFIX: &[u8; 78] =
    b" efi=noruntime nmi_watchdog=0 mem_sleep_default=s2idle nohibernate x2apic_phys";

/// Why hv refuses a command line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// With hv's parameters, it's longer than the kernel's `cmdline_size`.
    TooLong,
    /// It holds a NUL byte, which would end it early.
    Nul,
    /// It holds a `--` token, or a quoted one, after which Linux passes the rest to init.
    InitArgs,
    /// It holds an odd number of double quotes, so Linux would read hv's parameters as part of
    /// a quoted value.
    Quote,
}

/// Writes the command line for `user` at `off` in `b`: `user`, then [`SUFFIX`], then a NUL, and
/// returns its length without the NUL. `max` is the kernel's `cmdline_size`. On an error, `b`
/// is unchanged.
pub fn write(b: &mut [u8], off: usize, user: &[u8], max: u64) -> (r: Result<usize, Error>)
    requires
        off + max + 1 <= old(b).len(),
    ensures
        match r {
            Ok(len) => {
                &&& spec::valid(user@, max as int)
                &&& len == user.len() + SUFFIX.len()
                &&& final(b)@.subrange(off as int, off + len + 1) == spec::line(user@)
                &&& crate::bytes::spec::unchanged(old(b)@, final(b)@, off as int, len + 1)
            },
            Err(_) => !spec::valid(user@, max as int) && final(b)@ == old(b)@,
        },
{
    if user.len() as u64 > max || max - (user.len() as u64) < SUFFIX.len() as u64 {
        return Err(Error::TooLong);
    }
    let mut i = 0;
    let mut quotes: usize = 0;
    assert(user@.subrange(0, 0) =~= Seq::<u8>::empty());
    while i < user.len()
        invariant
            i <= user.len(),
            quotes <= i,
            quotes as int == spec::quotes(user@.subrange(0, i as int)),
            forall|j: int| 0 <= j < i ==> #[trigger] user@[j] != 0,
            forall|j: int| 0 <= j < i ==> !#[trigger] spec::dashes(user@, j),
        decreases user.len() - i,
    {
        if user[i] == 0 {
            return Err(Error::Nul);
        }
        if dashes(user, i) {
            return Err(Error::InitArgs);
        }
        proof {
            assert(user@.subrange(0, i + 1).drop_last() =~= user@.subrange(0, i as int));
        }
        if user[i] == b'"' {
            quotes += 1;
        }
        i += 1;
    }
    assert(user@.subrange(0, user.len() as int) =~= user@);
    if quotes % 2 == 1 {
        return Err(Error::Quote);
    }
    let ghost start = b@;
    write_bytes(b, off, user);
    write_bytes(b, off + user.len(), SUFFIX.as_slice());
    let len = user.len() + SUFFIX.len();
    write_u8(b, off + len, 0);
    proof {
        assert(b@.subrange(off as int, off + len + 1) =~= spec::line(user@));
    }
    Ok(len)
}

/// Whether a token that ends the kernel's parameters starts at `i` in `s`.
fn dashes(s: &[u8], i: usize) -> (r: bool)
    requires
        i < s.len(),
    ensures
        r == spec::dashes(s@, i as int),
{
    if i > 0 && !is_space(s[i - 1]) {
        return false;
    }
    let rest = s.len() - i;
    let bare = rest >= 2 && s[i] == b'-' && s[i + 1] == b'-' && (rest == 2 || is_space(s[i + 2]));
    let quoted = rest >= 4 && s[i] == b'"' && s[i + 1] == b'-' && s[i + 2] == b'-' && s[i + 3]
        == b'"' && (rest == 4 || is_space(s[i + 4]));
    bare || quoted
}

/// Whether Linux's command-line parser takes `c` for a space (`isspace`).
fn is_space(c: u8) -> (r: bool)
    ensures
        r == spec::space(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == 0x0b || c == 0x0c || c == b'\r' || c == 0xa0
}

} // verus!
