// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the runner reads on Linux, and what it writes for hvloader (docs/bare-metal.md,
//! "Unattended runs"): this boot's parameters on the kernel's command line, the mounts, a failed
//! test's reason, and the one-shot that picks the next boot.

use anyhow::{Context, Result, bail};

use crate::plan::Stage;

/// What this boot is, from the kernel's command line.
#[derive(Debug, PartialEq, Eq)]
pub struct Params {
    pub stage: Stage,
    /// hv's variant, on a boot of hv.
    pub variant: Option<String>,
    /// The number of the boot directory that hvloader made, if it made one.
    pub seq: Option<u32>,
}

impl Params {
    /// Reads the runner's parameters on the command line `cmdline`, where the last of a repeated
    /// one counts, as with Linux's own.
    pub fn parse(cmdline: &str) -> Result<Self> {
        let param = |key: &str| {
            (cmdline.split_ascii_whitespace())
                .filter_map(|word| word.strip_prefix(key)?.strip_prefix('='))
                .next_back()
        };
        let stage = match param("hv.bm.stage") {
            Some("native") => Stage::Native,
            Some("hv") => Stage::Hv,
            other => bail!("hv.bm.stage is {other:?}, not native or hv"),
        };
        let variant = param("hv.bm.variant").map(str::to_owned);
        match (stage, &variant) {
            (Stage::Hv, None) => bail!("a boot of hv has no hv.bm.variant"),
            (Stage::Native, Some(_)) => bail!("a native boot has an hv.bm.variant"),
            _ => {}
        }
        let seq = param("hv.bm.seq")
            .map(|seq| (seq.parse()).with_context(|| format!("hv.bm.seq is {seq:?}")))
            .transpose()?;
        Ok(Self {
            stage,
            variant,
            seq,
        })
    }
}

/// Whether `mountinfo`, as `/proc/self/mountinfo` lists the mounts, has one at `path`.
pub fn mounted(mountinfo: &str, path: &str) -> bool {
    (mountinfo.lines()).any(|line| line.split(' ').nth(4) == Some(path))
}

/// A failed test's reason: the last line of its `output` that isn't blank, cut to 200 characters.
pub fn reason(output: &[u8]) -> Option<String> {
    let text = String::from_utf8_lossy(output);
    let line = (text.lines().map(str::trim)).rfind(|line| !line.is_empty())?;
    Some(line.chars().take(200).collect())
}

/// The one-shot, `\EFI\hv\oneshot`, that boots `stage` next, and hv's `variant` there. With
/// `fresh`, hvloader clears the persistent log region before it starts hv.
pub fn oneshot(stage: Stage, variant: Option<&str>, fresh: bool) -> String {
    match (stage, variant) {
        (Stage::Hv, Some(variant)) if fresh => format!("hv {variant} fresh\n"),
        (Stage::Hv, Some(variant)) => format!("hv {variant}\n"),
        _ => "native\n".to_owned(),
    }
}

#[cfg(test)]
mod tests;
