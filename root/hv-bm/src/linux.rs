// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the runner reads on Linux, and what it writes for hvloader (docs/bare-metal.md,
//! "Unattended runs"): this boot's parameters on the kernel's command line, the mounts, a failed
//! test's reason, the one-shot that picks the next boot, and the wired NICs that Wake-on-LAN arms;
//! and the transfers to and from the URLs that HVRESULTS holds.

use std::ffi::OsStr;
use std::fs;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::process::{Command, Stdio};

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

/// The URL of the file `file` in the directory whose URL `base` is, from the configuration file
/// `conf` on HVRESULTS (`upload.conf` or `update.conf`): `base` with `/<file>` appended to its path
/// and its query unchanged. The URL may carry a token, so the errors never show it.
pub fn file_url(conf: &str, base: &str, file: &str) -> Result<String> {
    let base = base.trim();
    ensure!(
        base.starts_with("https://"),
        "{conf}'s URL doesn't start with https://"
    );
    let odd = |c: char| c.is_whitespace() || c.is_control() || matches!(c, '"' | '\\' | '#');
    ensure!(
        !base.contains(odd),
        "{conf}'s URL has a space, a quote, a backslash, or a #"
    );
    let (path, query) =
        (base.split_once('?')).map_or((base, None), |(path, query)| (path, Some(query)));
    let path = path.trim_end_matches('/');
    Ok(match query {
        Some(query) => format!("{path}/{file}?{query}"),
        None => format!("{path}/{file}"),
    })
}

/// The wired NICs among the network interfaces in `net`, as `/sys/class/net` lists them: Ethernet
/// interfaces (type 1) of a device, which aren't wireless.
pub fn wired_nics(net: &Path) -> Vec<String> {
    let Ok(entries) = fs::read_dir(net) else {
        return Vec::new();
    };
    let mut nics: Vec<String> = (entries.filter_map(Result::ok))
        .filter(|entry| {
            let nic = entry.path();
            let ether = fs::read_to_string(nic.join("type")).is_ok_and(|kind| kind.trim() == "1");
            let wireless = nic.join("wireless").exists() || nic.join("phy80211").exists();
            ether && nic.join("device").exists() && !wireless
        })
        .filter_map(|entry| entry.file_name().into_string().ok())
        .collect();
    nics.sort();
    nics
}

/// Runs curl on `url`, as [`file_url`] makes it, with `args`, which say what it sends and where the
/// answer's body goes (`--output`). The URL may carry a token, so curl reads it from its standard
/// input, never from its command line, takes it literally, and its own messages, which could show
/// it, go nowhere: only its exit status and the answer's HTTP status do. It retries every error for
/// 5 minutes, with a connect timeout and a speed floor, and gets 30 minutes in all, transfers
/// included. Only a 2xx answer counts.
pub fn curl<S: AsRef<OsStr>>(url: &str, args: impl IntoIterator<Item = S>) -> Result<()> {
    let mut curl = Command::new("timeout")
        .args([
            "--kill-after=10s",
            "30m",
            "curl",
            "--config",
            "-",
            "--globoff",
        ])
        .args(["--fail", "--silent", "--retry", "100", "--retry-all-errors"])
        .args(["--retry-delay", "10", "--retry-max-time", "300"])
        .args([
            "--connect-timeout",
            "30",
            "--speed-limit",
            "1024",
            "--speed-time",
            "60",
        ])
        .args(["--write-out", "%{http_code}"])
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .context("curl")?;
    let mut stdin = curl.stdin.take().expect("curl's standard input is a pipe");
    let written = stdin.write_all(format!("url = \"{url}\"\n").as_bytes());
    // curl reads its configuration to the end of its input.
    drop(stdin);
    let output = curl.wait_with_output()?;
    written?;
    // timeout exits 124 when the 30 minutes run out, or 137 when curl then needs killing; any
    // other failure is curl's own exit status.
    let status = output.status;
    ensure!(status.success(), "curl (or its 30 minutes): {status}");
    // --fail fails only on 400 or above, and curl doesn't follow a redirect, so only a 2xx answer
    // means that the transfer happened.
    let code = String::from_utf8_lossy(&output.stdout);
    ensure!(
        code.len() == 3 && code.starts_with('2'),
        "the server answered {code}, not 2xx"
    );
    Ok(())
}

#[cfg(test)]
mod tests;
