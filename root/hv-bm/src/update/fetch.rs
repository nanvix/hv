// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A self-update's download (docs/bare-metal.md, "Self-update"): the manifest and its signature,
//! within their limits as they arrive, the signature's check against the stick's key, and each
//! file that differs from the stick's, staged, flushed, and checked, before [`super::commit`].

use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Read, Write};
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};

use super::{MANIFEST_BYTES, Manifest, SIGNATURE_BYTES, Stick, Target, check_hv_toml, staging};
use crate::plan::Plan;
use crate::state::State;
use crate::{linux, records};

/// The stick's update key: an `allowed_signers` file in the root filesystem, which `cargo xtask
/// image usb --update-key` writes. A stick without it never updates itself.
pub const KEY: &str = "/etc/hv/bm/allowed_signers";

/// HVRESULTS's file that holds the update's directory URL.
pub const CONF: &str = "update.conf";

/// The namespace and the signer's identity of a manifest's signature.
const SIGNER: &str = "hv-bm-update";

/// The room that each volume keeps beyond an update's files, in bytes.
const MARGIN: u64 = 1 << 20;

/// Copies `from` into `to` to its end, and fails once it has more than `limit` bytes, before it
/// writes any of them. Returns the bytes' count and their SHA-256, in hex.
pub fn copy_limited(
    from: &mut impl Read,
    to: &mut impl Write,
    limit: u64,
) -> io::Result<(u64, String)> {
    let (mut digest, mut count, mut chunk) = (Sha256::new(), 0_u64, vec![0; 64 << 10]);
    loop {
        let read = match from.read(&mut chunk) {
            Ok(0) => break,
            Ok(read) => read,
            Err(error) if error.kind() == ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        };
        count += read as u64;
        if count > limit {
            return Err(io::Error::other(format!("more than {limit} bytes")));
        }
        digest.update(&chunk[..read]);
        to.write_all(&chunk[..read])?;
    }
    let digest = digest
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    Ok((count, digest))
}

/// How an update's file reaches the stick: [`Download`]`(path, to, limit)` fetches the update
/// directory's file at `path` into the file at `to`, at most `limit` bytes, and returns its size
/// and SHA-256.
pub type Download<'a> = dyn FnMut(&str, &Path, u64) -> Result<(u64, String)> + 'a;

/// Takes the update in the directory whose URL is `conf`'s, if it brings a run new to the stick:
/// fetches and checks its manifest and signature against the stick's key, `key`, then each file
/// that differs from the stick's, checks the plan and the variants' `hv.toml` as they'll be, and
/// commits. Returns the run that it brought, or `None` if the directory has none new to the stick.
/// Whatever stops it before the commit leaves the stick as it was.
pub fn take(
    stick: &Stick,
    key: &Path,
    conf: &str,
    plan: &Plan,
    state: Option<&State>,
) -> Result<Option<String>> {
    let base = conf.lines().next().unwrap_or_default();
    take_from(stick, key, plan, state, &mut |path, to, limit| {
        download(base, path, to, limit)
    })
}

/// [`take`], with the update's files from `download`.
pub fn take_from(
    stick: &Stick,
    key: &Path,
    plan: &Plan,
    state: Option<&State>,
    download: &mut Download,
) -> Result<Option<String>> {
    let taken = fetch(stick, key, plan, state, download);
    if !matches!(taken, Ok(Some(_))) {
        super::recover(stick)?;
    }
    taken
}

/// [`take_from`], up to and including its commit.
fn fetch(
    stick: &Stick,
    key: &Path,
    plan: &Plan,
    state: Option<&State>,
    download: &mut Download,
) -> Result<Option<String>> {
    let manifest = staging(&stick.results.join("manifest.toml"));
    let signature = staging(&stick.results.join("manifest.toml.sig"));
    download("manifest.toml", &manifest, MANIFEST_BYTES)?;
    download("manifest.toml.sig", &signature, SIGNATURE_BYTES)?;
    verify(key, &manifest, &signature)?;
    let manifest = Manifest::parse(&fs::read_to_string(&manifest)?)?;
    if !super::new_run(&manifest.run, plan, state, stick.results)? {
        return Ok(None);
    }
    // The files that differ from the stick's: a file that the stick holds already checks out too.
    let mut changed = Vec::new();
    for file in &manifest.files {
        let target = stick.target(&file.path);
        ensure!(
            !target.is_dir(),
            "the stick holds {} as a directory",
            file.path
        );
        let held = File::open(&target)
            .and_then(|mut held| copy_limited(&mut held, &mut io::sink(), file.size));
        if !held.is_ok_and(|(size, sha256)| {
            size == file.size && sha256.eq_ignore_ascii_case(&file.sha256)
        }) {
            changed.push(file);
        }
    }
    for (volume, root) in [("HVRESULTS", stick.results), ("the ESP", stick.esp)] {
        let needed = (changed.iter())
            .filter(|file| stick.target(&file.path).starts_with(root))
            .try_fold(0_u64, |needed, file| needed.checked_add(file.size))
            .with_context(|| format!("the update's files for {volume} are too big"))?;
        let free = available(root)?;
        let room = free.checked_sub(MARGIN).is_some_and(|room| needed <= room);
        ensure!(
            needed == 0 || room,
            "{volume} has {free} bytes free, and the update needs {needed}"
        );
    }
    for file in &changed {
        let target = stick.target(&file.path);
        records::make_dirs(target.parent().unwrap_or(stick.esp))?;
        let (size, sha256) = download(&file.path, &staging(&target), file.size)?;
        let matches = size == file.size && sha256.eq_ignore_ascii_case(&file.sha256);
        ensure!(
            matches,
            "{}'s size or SHA-256 isn't the manifest's",
            file.path
        );
    }
    // The plan and the variants' hv.toml, as the commit will leave them: the staged copy of a file
    // that changed, and the stick's own of one that didn't.
    let text = |path: &str| {
        let target = stick.target(path);
        let staged = changed.iter().any(|file| file.path == path);
        fs::read_to_string(if staged { staging(&target) } else { target })
            .with_context(|| path.to_owned())
    };
    let new = Plan::parse(&text("plan.toml")?).context("the update's plan.toml")?;
    manifest.check_plan(&new)?;
    for file in &manifest.files {
        if let Some(Target::Variant(variant, "hv.toml")) = file.target() {
            check_hv_toml(variant, &text(&file.path)?)?;
        }
    }
    super::commit(stick, &manifest.run)?;
    Ok(Some(manifest.run))
}

/// Downloads `path` from the directory whose URL is `base` into the file at `to`, at most `limit`
/// bytes, and flushes it with its directory. curl stops a file that goes past `limit` as it
/// arrives (curl 8.4 or later), and [`linux::curl`] tries again for 5 minutes, as the upload does,
/// each time from the file's start, and keeps the URL's token out of every message. Returns the
/// file's size and SHA-256.
pub fn download(base: &str, path: &str, to: &Path, limit: u64) -> Result<(u64, String)> {
    let url = linux::file_url(CONF, base, path)?;
    // 0 would be no limit.
    let limit_arg = limit.max(1).to_string();
    let args: [&OsStr; 4] = [
        "--max-filesize".as_ref(),
        limit_arg.as_ref(),
        "--output".as_ref(),
        to.as_ref(),
    ];
    linux::curl(&url, args).with_context(|| path.to_owned())?;
    let mut file = File::open(to)?;
    let fetched =
        copy_limited(&mut file, &mut io::sink(), limit).with_context(|| path.to_owned())?;
    file.sync_all()?;
    records::sync_dir(to.parent().unwrap_or(Path::new("")))?;
    Ok(fetched)
}

/// Checks the manifest at `manifest` against its signature at `signature`, with the stick's key
/// `key` (docs/bare-metal.md: `ssh-keygen -Y verify`).
pub fn verify(key: &Path, manifest: &Path, signature: &Path) -> Result<()> {
    let output = Command::new("ssh-keygen")
        .args(["-Y", "verify", "-f"])
        .arg(key)
        .args(["-I", SIGNER, "-n", SIGNER, "-s"])
        .arg(signature)
        .stdin(File::open(manifest)?)
        .output()
        .context("ssh-keygen")?;
    let why = String::from_utf8_lossy(&output.stderr);
    ensure!(
        output.status.success(),
        "manifest.toml's signature doesn't check out: {}",
        why.trim()
    );
    Ok(())
}

/// The bytes free on the volume at `path`, as df counts them.
fn available(path: &Path) -> Result<u64> {
    let output = Command::new("df")
        .args(["--output=avail", "-B1"])
        .arg(path)
        .output()
        .context("df")?;
    ensure!(output.status.success(), "df: {}", output.status);
    let text = String::from_utf8_lossy(&output.stdout);
    (text
        .lines()
        .nth(1)
        .and_then(|line| line.trim().parse().ok()))
    .context("df's output")
}

#[cfg(test)]
mod tests;
