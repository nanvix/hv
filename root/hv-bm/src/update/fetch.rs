// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A self-update's download (docs/bare-metal.md, "Self-update"): each file of the update's
//! directory, within its limit as it arrives, and the manifest's signature, checked against the
//! stick's key.

use std::ffi::OsStr;
use std::fs::File;
use std::io::{self, ErrorKind, Read, Write};
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};

use crate::{linux, records};

/// The stick's update key: an `allowed_signers` file in the root filesystem, which `cargo xtask
/// image usb --update-key` writes. A stick without it never updates itself.
pub const KEY: &str = "/etc/hv/bm/allowed_signers";

/// HVRESULTS's file that holds the update's directory URL.
pub const CONF: &str = "update.conf";

/// The namespace and the signer's identity of a manifest's signature.
const SIGNER: &str = "hv-bm-update";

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

#[cfg(test)]
mod tests;
