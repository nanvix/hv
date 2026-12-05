// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's command line in native mode (docs/bare-metal.md, "Unattended runs"), which hvloader
//! passes to the kernel's EFI stub: `hv.toml`'s, then `memmap=` for the persistent log region,
//! which marks it reserved so that the kernel leaves the last boot of hv's log in it for the next,
//! then [`STAGE`] and the boot's directory's number, if it has one, for the ladder's runner.
//!
//! Like hv with its own parameters (hv-boot's `linux::cmdline`), hvloader refuses a command line
//! that would lose them: Linux hands everything after a `--` token, quoted or not, to init, and
//! reads everything after an unpaired double quote as one quoted value. The stub also ends the
//! command line at a NUL or a line feed, and cuts one that's longer than [`MAX_LEN`] bytes.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use hv_abi::boot::PhysRange;

use crate::results;

/// What hvloader appends for the ladder's runner.
pub const STAGE: &str = "hv.bm.stage=native";

/// The longest command line that Linux's EFI stub on x86 passes on whole: with its NUL, it fits
/// in `COMMAND_LINE_SIZE`, 2048 bytes.
pub const MAX_LEN: usize = 2047;

/// Why hvloader refuses a command line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// With hvloader's parameters, it's this many bytes, more than [`MAX_LEN`].
    TooLong(usize),
    /// It holds a NUL or a line feed, where the stub ends it.
    End,
    /// It holds a `--` token, or a quoted one, after which Linux passes the rest to init.
    InitArgs,
    /// It holds an odd number of double quotes, so Linux would read hvloader's parameters as
    /// part of a quoted value.
    Quote,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the root's command line ")?;
        match self {
            Self::TooLong(len) => write!(
                f,
                "would be {len} bytes with hvloader's parameters, more than the {MAX_LEN} that \
                 Linux's EFI stub takes"
            ),
            Self::End => f.write_str("holds a NUL or a line feed, where Linux's EFI stub ends it"),
            Self::InitArgs => f.write_str(
                "holds a `--` token, after which Linux would pass hvloader's parameters to init",
            ),
            Self::Quote => f.write_str(
                "holds an odd number of double quotes, so Linux would read hvloader's parameters \
                 as part of a quoted value",
            ),
        }
    }
}

/// The command line for `user`, `hv.toml`'s, with the persistent log region `log`, if it has one,
/// and the number of the boot's directory in `HVRESULTS`, `seq`, if hvloader made one.
pub fn cmdline(user: &str, log: PhysRange, seq: Option<u16>) -> Result<String, Error> {
    let bytes = user.as_bytes();
    if bytes.iter().any(|&byte| byte == 0 || byte == b'\n') {
        return Err(Error::End);
    }
    let mut tokens = bytes.split(|&byte| space(byte));
    if tokens.any(|token| token == b"--" || token == b"\"--\"") {
        return Err(Error::InitArgs);
    }
    if bytes.iter().filter(|&&byte| byte == b'"').count() % 2 == 1 {
        return Err(Error::Quote);
    }
    let memmap = (log.size != 0).then(|| format!("memmap={}K${:#x}", log.size >> 10, log.base));
    let seq = seq.map(results::param);
    let parts = [Some(user), memmap.as_deref(), Some(STAGE), seq.as_deref()];
    let parts: Vec<&str> = parts
        .into_iter()
        .flatten()
        .filter(|part| !part.is_empty())
        .collect();
    let line = parts.join(" ");
    if line.len() > MAX_LEN {
        return Err(Error::TooLong(line.len()));
    }
    Ok(line)
}

/// Whether Linux's command-line parser takes `byte` for a space (`isspace`), as hv-boot does.
fn space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | 0xa0)
}

#[cfg(test)]
mod tests;
