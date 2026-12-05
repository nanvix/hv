// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the runner reads on Linux, and what it writes for hvloader (docs/bare-metal.md,
//! "Unattended runs"): this boot's parameters on the kernel's command line, the mounts, a failed
//! test's reason, and the one-shot that picks the next boot.

use std::io::{self, Read, Seek, SeekFrom};

use anyhow::{Context, Result, bail, ensure};

use crate::plan::Stage;

/// The most characters of a failed test's reason.
const REASON_CHARS: usize = 200;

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

/// A failed test's reason: the last line of its output, `log`, that isn't blank, cut to 200
/// characters. It reads `log` backward, a chunk at a time, so that neither a long last line nor a
/// long run of blank lines after it costs more memory than that.
pub fn reason(log: &mut (impl Read + Seek)) -> io::Result<Option<String>> {
    let len = log.seek(SeekFrom::End(0))?;
    let Some(last) = rfind(log, len, |byte| !byte.is_ascii_whitespace())? else {
        return Ok(None);
    };
    let start = rfind(log, last, |byte| byte == b'\n')?.map_or(0, |at| at + 1);
    // The line's first byte that isn't blank, however long its indentation.
    let start = find(log, start, last, |byte| !byte.is_ascii_whitespace())?.unwrap_or(last);
    // A character takes at most 4 bytes in UTF-8.
    let mut line = vec![0; (last + 1 - start).min(4 * REASON_CHARS as u64) as usize];
    log.seek(SeekFrom::Start(start))?;
    log.read_exact(&mut line)?;
    let line = String::from_utf8_lossy(&line);
    Ok(Some(line.trim().chars().take(REASON_CHARS).collect()))
}

/// Where the first byte of `log` in `start..end` that `matches` is, if there's one.
fn find(
    log: &mut (impl Read + Seek),
    mut start: u64,
    end: u64,
    matches: impl Fn(u8) -> bool,
) -> io::Result<Option<u64>> {
    let mut chunk = [0; 4096];
    while start < end {
        let bytes = &mut chunk[..(end - start).min(4096) as usize];
        log.seek(SeekFrom::Start(start))?;
        log.read_exact(bytes)?;
        if let Some(at) = bytes.iter().position(|&byte| matches(byte)) {
            return Ok(Some(start + at as u64));
        }
        start += bytes.len() as u64;
    }
    Ok(None)
}

/// Where the last byte of `log` before `end` that `matches` is, if there's one.
fn rfind(
    log: &mut (impl Read + Seek),
    mut end: u64,
    matches: impl Fn(u8) -> bool,
) -> io::Result<Option<u64>> {
    let mut chunk = [0; 4096];
    while end > 0 {
        let start = end.saturating_sub(chunk.len() as u64);
        let bytes = &mut chunk[..(end - start) as usize];
        log.seek(SeekFrom::Start(start))?;
        log.read_exact(bytes)?;
        if let Some(at) = bytes.iter().rposition(|&byte| matches(byte)) {
            return Ok(Some(start + at as u64));
        }
        end = start;
    }
    Ok(None)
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
