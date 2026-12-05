// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The one-shot (docs/bare-metal.md, "Unattended runs"): the file `\EFI\hv\oneshot`, in which the
//! bare-metal ladder's runner chooses the next boot's stage. hvloader reads it and deletes it
//! before it acts on it, so that a boot that fails never comes back to the same choice.
//!
//! It holds one line of ASCII, with an optional line feed at its end: `native`, which boots the
//! root's kernel without hv, or `hv <variant>`, which boots hv with the variant's configuration,
//! [`config`]. `hv <variant> fresh` does the same, but hvloader first clears the persistent log
//! region's header, so that hv starts the region over at its boot 0. It clears it after it has
//! copied the region to the boot's record, if it keeps one, but that copy is best-effort: without
//! `[ladder]`, or after a copy that fails, the previous log is lost uncopied. A variant's name is 1
//! to 32 lowercase letters, digits, and hyphens, starts with a letter or a digit, and isn't one of
//! Windows' reserved device names, such as `con` or `com1`.

use alloc::format;
use alloc::string::String;
use core::str;

/// Where the one-shot is, on the boot volume.
pub const PATH: &str = r"\EFI\hv\oneshot";

/// The most bytes that a one-shot holds: `hv `, the longest name, ` fresh`, and a line feed.
pub const MAX_LEN: usize = 42;

/// The boot that the one-shot chooses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The root's kernel, without hv.
    Native,
    /// hv, with this variant's configuration.
    Hv {
        variant: String,
        /// Whether hvloader clears the persistent log region's header first.
        fresh: bool,
    },
}

impl Choice {
    /// The choice in a one-shot that holds `contents`; `None` if they're neither `native` nor
    /// `hv <variant>`, with or without ` fresh`.
    pub fn parse(contents: &[u8]) -> Option<Self> {
        let line = contents.strip_suffix(b"\n").unwrap_or(contents);
        let line = str::from_utf8(line).ok()?;
        if line == "native" {
            return Some(Self::Native);
        }
        let rest = line.strip_prefix("hv ")?;
        let (variant, fresh) = match rest.strip_suffix(" fresh") {
            Some(variant) => (variant, true),
            None => (rest, false),
        };
        named(variant).then(|| Self::Hv {
            variant: variant.into(),
            fresh,
        })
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
    let shaped = first.is_some_and(|byte| byte != b'-') && name.bytes().all(allowed);
    shaped && name.len() <= 32 && !reserved(name)
}

/// Whether `name` is one of Windows' reserved device names, which a variant's directory can't have
/// on the hosts that write the stick and read its bundles: `con`, `prn`, `aux`, `nul`, `com1` to
/// `com9`, and `lpt1` to `lpt9`, and, to be safe, `com0` and `lpt0`.
fn reserved(name: &str) -> bool {
    match name.as_bytes() {
        b"con" | b"prn" | b"aux" | b"nul" => true,
        [b'c', b'o', b'm', digit] | [b'l', b'p', b't', digit] => digit.is_ascii_digit(),
        _ => false,
    }
}

#[cfg(test)]
mod tests;
