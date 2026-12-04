// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The one-shot (docs/bare-metal.md, "Unattended runs"): the file `\EFI\hv\oneshot`, in which the
//! bare-metal ladder's runner chooses the next boot's stage. hvloader reads it and deletes it
//! before it acts on it, so that a boot that fails never comes back to the same choice.
//!
//! It holds one line of ASCII, with an optional line feed at its end: `native`, which boots the
//! root's kernel without hv, or `hv <variant>`, which boots hv with the variant's configuration,
//! [`config`]. A variant's name is 1 to 32 lowercase letters, digits, and hyphens, and starts with
//! a letter or a digit.

use alloc::format;
use alloc::string::String;
use core::str;

/// Where the one-shot is, on the boot volume.
pub const PATH: &str = r"\EFI\hv\oneshot";

/// The most bytes that a one-shot holds: `hv `, the longest name, and a line feed.
pub const MAX_LEN: usize = 36;

/// The boot that the one-shot chooses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The root's kernel, without hv.
    Native,
    /// hv, with this variant's configuration.
    Hv(String),
}

impl Choice {
    /// The choice in a one-shot that holds `contents`; `None` if they're neither `native` nor
    /// `hv <variant>`.
    pub fn parse(contents: &[u8]) -> Option<Self> {
        let line = contents.strip_suffix(b"\n").unwrap_or(contents);
        let line = str::from_utf8(line).ok()?;
        if line == "native" {
            return Some(Self::Native);
        }
        let variant = line.strip_prefix("hv ")?;
        named(variant).then(|| Self::Hv(variant.into()))
    }
}

/// The configuration that hvloader reads for `variant`, instead of `\EFI\hv\hv.toml`.
pub fn config(variant: &str) -> String {
    format!(r"\EFI\hv\v\{variant}\hv.toml")
}

/// Whether `name` is a variant's name.
fn named(name: &str) -> bool {
    let allowed = |byte: u8| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-';
    let first = name.bytes().next();
    first.is_some_and(|byte| byte != b'-') && name.len() <= 32 && name.bytes().all(allowed)
}

#[cfg(test)]
mod tests;
