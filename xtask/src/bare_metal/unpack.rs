// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A packed bundle (docs/bare-metal.md, "The bundle"): `<run>.tar.gz`, a gzip-compressed tar
//! archive of the run's directory, with `<run>.sha256` beside it in `sha256sum`'s format.

use std::fs::{self, File};
use std::io::{self, ErrorKind, Read};
use std::path::{Component, Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use flate2::read::GzDecoder;
use sha2::{Digest, Sha256};
use tar::{Archive, EntryType};

use crate::image::MAX_RESULTS_GIB;

/// The most that the report lets a bundle unpack to: the largest stick's `HVRESULTS`, which held
/// it.
pub const MAX_BYTES: u64 = MAX_RESULTS_GIB << 30;

/// The most members that a bundle may hold, far more than a run's boots and their files.
const MAX_MEMBERS: usize = 65_536;

/// Unpacks the bundle `packed` into `into`, which it empties first, once the bundle checks out
/// against the `.sha256` file beside it, and returns the run's directory there. Only plain files
/// and directories under the archive's one top-level directory unpack, so nothing lands outside
/// `into`: at most `MAX_MEMBERS` of them and `max_bytes` in all. Each gets the host's default
/// permissions, whatever mode the archive names, which could otherwise lock its own files out.
pub fn unpack(packed: &Path, into: &Path, max_bytes: u64) -> Result<PathBuf> {
    check(packed)?;
    match fs::remove_dir_all(into) {
        Err(error) if error.kind() != ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
    .with_context(|| format!("emptying {}", into.display()))?;
    fs::create_dir_all(into).with_context(|| format!("creating {}", into.display()))?;
    let file = File::open(packed).with_context(|| format!("opening {}", packed.display()))?;
    let mut archive = Archive::new(GzDecoder::new(file));
    let (mut top, mut bytes) = (None, 0u64);
    for (count, entry) in (1..).zip(archive.entries().context("reading the bundle")?) {
        ensure!(
            count <= MAX_MEMBERS,
            "the bundle holds more than {MAX_MEMBERS} members"
        );
        let mut entry = entry.context("reading the bundle")?;
        let path = entry.path()?.into_owned();
        let shown = path.display();
        let kind = entry.header().entry_type();
        ensure!(
            matches!(kind, EntryType::Regular | EntryType::Directory),
            "{shown}: the bundle holds only files and directories"
        );
        let mut parts = path.components();
        let Some(Component::Normal(first)) = parts.next() else {
            bail!("{shown}: not a path within the bundle");
        };
        ensure!(
            parts.all(|part| matches!(part, Component::Normal(_))),
            "{shown}: not a path within the bundle"
        );
        let first = first.to_owned();
        ensure!(
            *top.get_or_insert_with(|| first.clone()) == first,
            "{shown}: outside the run's directory"
        );
        bytes = bytes.saturating_add(entry.header().size()?);
        ensure!(
            bytes <= max_bytes,
            "the bundle unpacks to more than {max_bytes} bytes"
        );
        let dest = into.join(&path);
        let unpacked = match kind {
            EntryType::Directory => fs::create_dir_all(&dest),
            _ => write(&dest, &mut entry),
        };
        unpacked.with_context(|| format!("{shown}: unpacking it into {}", into.display()))?;
    }
    let top = top.context("the bundle is empty")?;
    Ok(into.join(top))
}

/// Writes `contents` to a new file at `path`, under the directories that it needs.
fn write(path: &Path, contents: &mut impl Read) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    io::copy(contents, &mut File::create(path)?).map(drop)
}

/// Checks `packed` against the SHA-256 in `<run>.sha256` beside it, if there is one: the bundle is
/// usable without it, as when only the archive was copied.
fn check(packed: &Path) -> Result<()> {
    let name = packed.file_name().and_then(|name| name.to_str());
    let run = name
        .and_then(|name| name.strip_suffix(".tar.gz"))
        .with_context(|| format!("{}: not a bundle, <run>.tar.gz", packed.display()))?;
    let sums = packed.with_file_name(format!("{run}.sha256"));
    let text = match fs::read_to_string(&sums) {
        Ok(text) => text,
        Err(error) if error.kind() == ErrorKind::NotFound => {
            eprintln!("{}: no checksum beside it", packed.display());
            return Ok(());
        }
        Err(error) => return Err(error).with_context(|| format!("reading {}", sums.display())),
    };
    let expected = text.split_whitespace().next().unwrap_or_default();
    let mut file = File::open(packed).with_context(|| format!("opening {}", packed.display()))?;
    let (mut digest, mut buffer) = (Sha256::new(), vec![0; 1 << 20]);
    loop {
        match file.read(&mut buffer)? {
            0 => break,
            read => digest.update(&buffer[..read]),
        }
    }
    let actual: String = (digest.finalize().iter())
        .map(|byte| format!("{byte:02x}"))
        .collect();
    ensure!(
        actual.eq_ignore_ascii_case(expected),
        "{}: its SHA-256 is {actual}, but {} says {expected}",
        packed.display(),
        sums.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests;
