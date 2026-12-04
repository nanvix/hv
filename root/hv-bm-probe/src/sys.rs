// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine's files, read-only, under a root that tests point at a fixture tree. A file that
//! doesn't exist means the machine doesn't have what it would report, so it reads as `None`; any
//! other failure is an error, which names the file.

#[cfg(test)]
mod tests;

use std::fs;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

/// `path`, an absolute path on the machine, under `root`.
pub fn path(root: &Path, path: &str) -> PathBuf {
    root.join(path.trim_start_matches('/'))
}

/// The bytes of the file at `path` under `root`, or `None` if there's no such file.
pub fn read(root: &Path, path: &str) -> Result<Option<Vec<u8>>> {
    absent(fs::read(self::path(root, path))).with_context(|| format!("failed to read {path}"))
}

/// The text of the file at `path` under `root`, without the whitespace around it, or `None` if
/// there's no such file.
pub fn text(root: &Path, path: &str) -> Result<Option<String>> {
    let Some(bytes) = read(root, path)? else {
        return Ok(None);
    };
    let text = String::from_utf8(bytes).with_context(|| format!("{path} doesn't hold text"))?;
    Ok(Some(text.trim().to_owned()))
}

/// Whether there's a file or a directory at `path` under `root`.
pub fn exists(root: &Path, path: &str) -> Result<bool> {
    let metadata = absent(fs::metadata(self::path(root, path)));
    Ok(metadata
        .with_context(|| format!("failed to look up {path}"))?
        .is_some())
}

/// `result`, with a missing file as `None`.
fn absent<T>(result: io::Result<T>) -> io::Result<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}
