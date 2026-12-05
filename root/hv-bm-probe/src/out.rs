// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The probe's records: files under its output directory, which is on the stick's FAT32 results
//! partition on bare metal (docs/bare-metal.md). Each file goes to a temporary name, reaches the
//! disk, and only then takes its own name, so a crash or a reset leaves a record whole or absent.

#[cfg(test)]
mod tests;

use std::fmt::LowerHex;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde::Serialize;

/// The version of the records' formats, which every JSON record carries as its `format` key: a
/// reader refuses a format it doesn't know (docs/bare-metal.md, "Formats").
pub const FORMAT: u32 = 1;

/// A register's value, or an MSR's index, as a JSON record writes it: in hexadecimal, with "0x".
pub fn hex(value: impl LowerHex) -> String {
    format!("{value:#x}")
}

/// The output directory.
pub struct Out {
    dir: PathBuf,
}

/// A JSON record, with its format's version.
#[derive(Serialize)]
struct Versioned<'a, T> {
    format: u32,
    #[serde(flatten)]
    record: &'a T,
}

impl Out {
    pub fn new(dir: PathBuf) -> Out {
        Out { dir }
    }

    /// Writes `bytes` to `name`, a relative path under the output directory, whose directories it
    /// makes as needed.
    pub fn bytes(&self, name: &str, bytes: &[u8]) -> Result<()> {
        let path = self.dir.join(name);
        let temporary = self.dir.join(format!("{name}.tmp"));
        let write = || -> io::Result<()> {
            let dir = path.parent().unwrap_or(&self.dir);
            make_dirs(dir)?;
            let mut file = File::create(&temporary)?;
            file.write_all(bytes)?;
            file.sync_all()?;
            fs::rename(&temporary, &path)?;
            sync_dir(dir)
        };
        write().with_context(|| format!("failed to write {}", path.display()))
    }

    /// Writes `text` to `name`.
    pub fn text(&self, name: &str, text: &str) -> Result<()> {
        self.bytes(name, text.as_bytes())
    }

    /// Writes `record`, which serializes as a JSON object, to `name`, as pretty-printed JSON whose
    /// `format` key comes first.
    pub fn json(&self, name: &str, record: &impl Serialize) -> Result<()> {
        let versioned = Versioned {
            format: FORMAT,
            record,
        };
        let mut text = serde_json::to_string_pretty(&versioned)
            .with_context(|| format!("failed to encode {name}"))?;
        text.push('\n');
        self.text(name, &text)
    }

    /// Removes the directory `name` under the output directory, with every record in it, if there
    /// is one: a collector that writes a set of records there starts afresh, so that an earlier
    /// run's records that this run doesn't write again can't pass for this run's.
    pub fn clear(&self, name: &str) -> Result<()> {
        let path = self.dir.join(name);
        let clear = || -> io::Result<()> {
            match fs::remove_dir_all(&path) {
                Err(error) if error.kind() == ErrorKind::NotFound => return Ok(()),
                result => result?,
            }
            sync_dir(path.parent().unwrap_or(&self.dir))
        };
        clear().with_context(|| format!("failed to remove {}", path.display()))
    }

    /// Removes the record `name` under the output directory, if there is one, for a collector that
    /// may fail before it writes the record again: an earlier run's record can't pass for this
    /// run's.
    pub fn remove(&self, name: &str) -> Result<()> {
        let path = self.dir.join(name);
        let remove = || -> io::Result<()> {
            match fs::remove_file(&path) {
                Err(error) if error.kind() == ErrorKind::NotFound => return Ok(()),
                result => result?,
            }
            sync_dir(path.parent().unwrap_or(&self.dir))
        };
        remove().with_context(|| format!("failed to remove {}", path.display()))
    }
}

/// Makes the directory `dir` and its missing ancestors, and syncs each new one's parent, so that a
/// reset doesn't lose the new directories with the records in them.
fn make_dirs(dir: &Path) -> io::Result<()> {
    if dir.as_os_str().is_empty() || dir.is_dir() {
        return Ok(());
    }
    let parent = dir.parent().unwrap_or(Path::new(""));
    make_dirs(parent)?;
    if let Err(error) = fs::create_dir(dir)
        && error.kind() != ErrorKind::AlreadyExists
    {
        return Err(error);
    }
    sync_dir(parent)
}

/// Syncs the directory `dir`, the current one if `dir` is empty, so that its entries reach the disk.
fn sync_dir(dir: &Path) -> io::Result<()> {
    let dir = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    File::open(dir)?.sync_all()
}
