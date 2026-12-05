// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-bm, the bare-metal stick's runner (docs/bare-metal.md, "Unattended runs"): it boots the test
//! machine through a plan's steps, natively and under hv's variants, with no one at the keyboard,
//! and keeps each boot's evidence on the stick's HVRESULTS volume. This crate holds its formats: the
//! plan, which says what to run, and the run's state, which the runner rewrites as it goes; its
//! decisions, the ladder, which take the run from one boot to the next; what it reads on Linux; and
//! the stick's update. The program, `hv-bm`, carries them out on Linux.

pub mod evidence;
pub mod ladder;
pub mod linux;
pub mod plan;
pub mod records;
pub mod state;
pub mod time;
pub mod update;

/// The version of the formats that this runner reads and writes, their `format` key.
pub const FORMAT: u32 = 1;

/// Checks the name of a run, a step, a variant, or a test: 1 to 32 lowercase ASCII letters, digits,
/// and `-`, from a letter or a digit, and none of Windows' reserved device names, since it becomes
/// a file name on the stick, which Windows reads too.
pub fn check_name(what: &str, name: &str) -> anyhow::Result<()> {
    let valid = (1..=32).contains(&name.len())
        && name.starts_with(|c: char| c.is_ascii_lowercase() || c.is_ascii_digit())
        && (name.chars()).all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-');
    anyhow::ensure!(
        valid,
        "invalid {what} name {name:?}: use 1 to 32 lowercase letters, digits, and '-'"
    );
    // COM0 and LPT0 too, as hvloader refuses them.
    let device = matches!(name, "con" | "prn" | "aux" | "nul")
        || (name.len() == 4
            && (name.starts_with("com") || name.starts_with("lpt"))
            && name.as_bytes()[3].is_ascii_digit());
    anyhow::ensure!(
        !device,
        "invalid {what} name {name:?}: it's a device name on Windows"
    );
    Ok(())
}

#[cfg(test)]
mod tests;
