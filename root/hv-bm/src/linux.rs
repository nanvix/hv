// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the runner reads on Linux, and what it writes for hvloader (docs/bare-metal.md,
//! "Unattended runs"): this boot's parameters on the kernel's command line, the mounts, a failed
//! test's reason, and the one-shot that picks the next boot.

use anyhow::{Context, Result, bail, ensure};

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

/// The URL that the bundle's file `file` goes to: the directory URL `base`, from
/// `HVRESULTS\upload.conf`, with `/<file>` appended to its path and its query unchanged. The URL
/// carries a write token, so the errors never show it.
pub fn upload_url(base: &str, file: &str) -> Result<String> {
    let base = base.trim();
    ensure!(
        base.starts_with("https://"),
        "upload.conf's URL doesn't start with https://"
    );
    let odd = |c: char| c.is_whitespace() || c.is_control() || matches!(c, '"' | '\\' | '#');
    ensure!(
        !base.contains(odd),
        "upload.conf's URL has a space, a quote, a backslash, or a #"
    );
    let (path, query) =
        (base.split_once('?')).map_or((base, None), |(path, query)| (path, Some(query)));
    let path = path.trim_end_matches('/');
    Ok(match query {
        Some(query) => format!("{path}/{file}?{query}"),
        None => format!("{path}/{file}"),
    })
}

#[cfg(test)]
mod tests;
