// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `HVRESULTS`, the unattended stick's volume for its plans and results (docs/bare-metal.md,
//! "Unattended runs"). Under `[ladder]`, hvloader finds it by its volume label on the disk that it
//! booted from, and makes each boot's directory in `\boot`, named by four decimal digits from
//! `0000`: the number after the highest directory there. The boot's command line then gets that
//! number, [`param`], for the ladder's runner.

use alloc::format;
use alloc::string::String;
use core::fmt;

/// The volume label of the results volume, which is its GPT partition name too.
pub const LABEL: &str = "HVRESULTS";

/// The directory of the boots' directories.
pub const BOOTS: &str = "boot";

/// The most boots' directories: their names have four digits.
pub const MAX: u16 = 10_000;

/// Why hvloader can't make the next boot's directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Full {
    /// `\boot` holds this many directories, `[ladder]`'s `max_boots` or more.
    Boots(u16),
    /// The highest directory is `9999`.
    Numbers,
}

impl fmt::Display for Full {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Boots(count) => write!(f, "HVRESULTS holds {count} boots, `max_boots` or more"),
            Self::Numbers => f.write_str("HVRESULTS's highest boot is 9999, the last number"),
        }
    }
}

/// The number of the next boot's directory, from the names of the entries in `\boot`.
pub fn next<'a>(names: impl IntoIterator<Item = &'a str>, max_boots: u16) -> Result<u16, Full> {
    let (count, highest) = names
        .into_iter()
        .filter_map(seq)
        .fold((0u16, None), |(count, highest), seq| {
            (count + 1, highest.max(Some(seq)))
        });
    if count >= max_boots {
        return Err(Full::Boots(count));
    }
    match highest {
        None => Ok(0),
        Some(highest) if highest + 1 < MAX => Ok(highest + 1),
        Some(_) => Err(Full::Numbers),
    }
}

/// The name of boot `seq`'s directory.
pub fn name(seq: u16) -> String {
    format!("{seq:04}")
}

/// The parameter that tells the ladder's runner which directory is the boot's.
pub fn param(seq: u16) -> String {
    format!("hv.bm.seq={seq:04}")
}

/// `cmdline`, followed by [`param`] for boot `seq`'s directory, if hvloader made one.
pub fn cmdline(cmdline: &str, seq: Option<u16>) -> String {
    match seq {
        Some(seq) if cmdline.is_empty() => param(seq),
        Some(seq) => format!("{cmdline} {}", param(seq)),
        None => cmdline.into(),
    }
}

/// The boot number that a directory's name holds, if it's four decimal digits.
fn seq(name: &str) -> Option<u16> {
    let digits = name.len() == 4 && name.bytes().all(|byte| byte.is_ascii_digit());
    digits.then(|| name.parse().ok()).flatten()
}

#[cfg(test)]
mod tests;
