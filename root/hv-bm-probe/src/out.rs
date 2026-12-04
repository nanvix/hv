// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The probe's records: files under its output directory, which is on the stick's FAT32 results
//! partition on bare metal (docs/bare-metal.md). Each file goes to a temporary name, reaches the
//! disk, and only then takes its own name, so a crash or a reset leaves a record whole or absent.

#[cfg(test)]
mod tests;

use std::fs::{self, File};
use std::io::{self, Write};
use std::path::PathBuf;

use anyhow::{Context, Result};
use serde::Serialize;

/// The version of the records' formats, which every JSON record carries as its `format` key: a
/// reader refuses a format it doesn't know (docs/bare-metal.md, "Formats").
pub const FORMAT: u32 = 1;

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
            fs::create_dir_all(dir)?;
            let mut file = File::create(&temporary)?;
            file.write_all(bytes)?;
            file.sync_all()?;
            fs::rename(&temporary, &path)?;
            File::open(dir)?.sync_all()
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
}
