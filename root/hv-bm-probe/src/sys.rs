// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine's files, read-only, under a root that tests point at a fixture tree.

#[cfg(test)]
mod tests;

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

/// `path`, an absolute path on the machine, under `root`.
pub fn path(root: &Path, path: &str) -> PathBuf {
    root.join(path.trim_start_matches('/'))
}

/// The bytes of the file at `path` under `root`.
pub fn read(root: &Path, path: &str) -> io::Result<Vec<u8>> {
    fs::read(self::path(root, path))
}

/// The text of the file at `path` under `root`, without the whitespace around it.
pub fn text(root: &Path, path: &str) -> io::Result<String> {
    let text = fs::read_to_string(self::path(root, path))?;
    Ok(text.trim().to_owned())
}
