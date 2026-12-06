// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A packed bundle (docs/bare-metal.md, "The bundle"): `<run>.tar.gz`, a gzip-compressed tar
//! archive of the run's directory, with `<run>.sha256` beside it in `sha256sum`'s format.

use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Read, Seek};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use flate2::read::MultiGzDecoder;
use sha2::{Digest, Sha256};
use tar::{Archive, EntryType};

use crate::image::MAX_RESULTS_GIB;

/// The most that the report lets a bundle unpack to: the largest stick's `HVRESULTS`, which held
/// it.
pub const MAX_BYTES: u64 = MAX_RESULTS_GIB << 30;

/// The most members that a bundle may hold, far more than a run's boots and their files.
const MAX_MEMBERS: usize = 65_536;

/// The longest path that a member may have, which bounds what the unpacker keeps of each: far more
/// than a bundle's paths, of some 50 bytes.
const MAX_PATH: usize = 255;

/// The most that the gzip stream may hold after the archive's end: its zero blocks and the padding
/// of its last record.
const MAX_TRAILER: u64 = 1 << 20;

/// The most that `<run>.sha256` may hold: one line of `sha256sum`'s, with room to spare.
const MAX_SUMS: u64 = 1024;

/// Unpacks the bundle `packed` into `into`, which it empties first, once the bundle checks out
/// against the `.sha256` file beside it, and returns the run's directory there. Only plain files
/// and directories under the archive's one top-level directory unpack, so nothing lands outside
/// `into`: at most `MAX_MEMBERS` of them and `max_bytes` in all. Each gets the host's default
/// permissions, whatever mode the archive names, which could otherwise lock its own files out.
///
/// It reads the archive once, raw, through every gzip member to the last one's footer: tar
/// interprets none of the archive's metadata, and the one kind that a bundle may need, GNU's long
/// names, is read here, bounded. Anything else, pax headers included, is refused, so that nothing
/// that these checks don't see decides what unpacks. A bundle that fails leaves nothing in `into`.
pub fn unpack(packed: &Path, into: &Path, max_bytes: u64) -> Result<PathBuf> {
    if let (Ok(source), Ok(target)) = (fs::canonicalize(packed), fs::canonicalize(into)) {
        ensure!(
            !source.starts_with(target),
            "{}: within {}, which unpacking empties",
            packed.display(),
            into.display()
        );
    }
    // One handle throughout, so that what unpacks is what the checksum covers, even if something
    // replaces the file meanwhile.
    let mut file = File::open(packed).with_context(|| format!("opening {}", packed.display()))?;
    check(packed, &mut file)?;
    file.rewind()?;
    match fs::remove_dir_all(into) {
        Err(error) if error.kind() != ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
    .with_context(|| format!("emptying {}", into.display()))?;
    fs::create_dir_all(into).with_context(|| format!("creating {}", into.display()))?;
    let unpacked = extract(file, into, max_bytes);
    if unpacked.is_err() {
        let _ = fs::remove_dir_all(into);
    }
    unpacked
}

/// Unpacks the bundle that `file` holds into `into`, as [`unpack`] says.
fn extract(file: File, into: &Path, max_bytes: u64) -> Result<PathBuf> {
    // Every gzip member, as concatenated gzip files hold.
    let mut archive = Archive::new(MultiGzDecoder::new(file));
    let (mut top, mut members, mut bytes, mut long_name) = (None, 0, 0u64, None);
    let mut spellings = Spellings::new(MAX_MEMBERS);
    for entry in archive.entries().context("reading the bundle")?.raw(true) {
        let mut entry = entry.context("reading the bundle")?;
        let size = entry.header().size()?;
        bytes = bytes.saturating_add(size);
        ensure!(
            bytes <= max_bytes,
            "the bundle unpacks to more than {max_bytes} bytes"
        );
        let kind = entry.header().entry_type();
        if kind == EntryType::GNULongName {
            // Each names the member after it, which the member count bounds.
            ensure!(
                long_name.is_none(),
                "the bundle has a long name of no member"
            );
            // With the NUL that GNU tar ends the name with.
            ensure!(
                usize::try_from(size).is_ok_and(|size| size <= MAX_PATH + 1),
                "the bundle has a long name of more than {MAX_PATH} bytes"
            );
            let mut name = Vec::new();
            entry.read_to_end(&mut name).context("reading the bundle")?;
            // GNU tar ends the name with a NUL.
            let name = name.strip_suffix(b"\0").unwrap_or(&name);
            long_name =
                Some(String::from_utf8(name.to_vec()).context("a long name in the bundle")?);
            continue;
        }
        members += 1;
        ensure!(
            members <= MAX_MEMBERS,
            "the bundle holds more than {MAX_MEMBERS} members"
        );
        // The path's own bytes, split at tar's separator, `/`, on every host: a `\` stays within a
        // name, which then isn't portable, rather than splitting it on Windows only.
        let raw = match long_name.take() {
            Some(name) => name,
            None => String::from_utf8(entry.path_bytes().into_owned())
                .context("a path in the bundle")?,
        };
        let shown = raw.as_str();
        ensure!(
            raw.len() <= MAX_PATH,
            "{shown}: a path of more than {MAX_PATH} bytes"
        );
        ensure!(
            matches!(kind, EntryType::Regular | EntryType::Directory),
            "{shown}: the bundle holds only files and directories"
        );
        // Plain names only, each one that Windows and Linux both take as a plain file's, so that
        // nothing lands outside `into`, or in an NTFS stream or a device there; a directory's path
        // may end with `/`.
        let names: Vec<_> = raw.strip_suffix('/').unwrap_or(&raw).split('/').collect();
        ensure!(
            names.iter().all(|name| portable(name)),
            "{shown}: not a path within the bundle, of portable names"
        );
        let first = names[0].to_owned();
        ensure!(
            *top.get_or_insert_with(|| first.clone()) == first,
            "{shown}: outside the run's directory"
        );
        spellings.add(&names).with_context(|| shown.to_owned())?;
        let dest = into.join(names.iter().collect::<PathBuf>());
        let unpacked = match kind {
            EntryType::Directory => fs::create_dir_all(&dest),
            _ => write(&dest, &mut entry),
        };
        unpacked.with_context(|| format!("{shown}: unpacking it into {}", into.display()))?;
    }
    ensure!(
        long_name.is_none(),
        "the bundle ends with a long name of no member"
    );
    // tar stops at the archive's first zero block, before gzip reaches the last member's footer.
    let mut rest = archive.into_inner();
    let trailer = io::copy(&mut (&mut rest).take(MAX_TRAILER + 1), &mut io::sink())
        .context("reading the bundle's end")?;
    ensure!(
        trailer <= MAX_TRAILER,
        "the bundle holds more than {MAX_TRAILER} bytes after its archive"
    );
    let top = top.context("the bundle is empty")?;
    Ok(into.join(top))
}

/// The files and directories that unpacking makes, implicit directories included, each by its
/// path's case-folded spelling: at most `limit` of them.
struct Spellings {
    known: HashMap<String, String>,
    limit: usize,
}

impl Spellings {
    fn new(limit: usize) -> Self {
        Self {
            known: HashMap::new(),
            limit,
        }
    }

    /// Adds the path of `names` and each of its directories. Windows doesn't tell names apart by
    /// case, so none may differ from another only in case.
    fn add(&mut self, names: &[&str]) -> Result<()> {
        for end in 1..=names.len() {
            let spelled = names[..end].join("/");
            let known =
                (self.known.entry(spelled.to_ascii_lowercase())).or_insert_with(|| spelled.clone());
            ensure!(
                *known == spelled,
                "it differs from {known} only in case, which Windows doesn't tell apart"
            );
        }
        ensure!(
            self.known.len() <= self.limit,
            "the bundle makes more than {} files and directories",
            self.limit
        );
        Ok(())
    }
}

/// Whether `name` names the same plain file on Windows as on Linux: only POSIX's portable filename
/// characters, so no NTFS stream (`:`); no trailing dot, which Windows drops; and no Windows device
/// name, with or without an extension.
fn portable(name: &str) -> bool {
    let stem = name
        .split('.')
        .next()
        .unwrap_or_default()
        .to_ascii_lowercase();
    let device = matches!(stem.as_str(), "con" | "prn" | "aux" | "nul")
        || (stem.len() == 4
            && (stem.starts_with("com") || stem.starts_with("lpt"))
            && stem.as_bytes()[3].is_ascii_digit());
    (1..=255).contains(&name.len())
        && (name.bytes()).all(|byte| byte.is_ascii_alphanumeric() || b".-_".contains(&byte))
        && !name.ends_with('.')
        && !device
}

/// Writes `contents` to a new file at `path`, under the directories that it needs.
fn write(path: &Path, contents: &mut impl Read) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    io::copy(contents, &mut File::create(path)?).map(drop)
}

/// Checks the bundle `packed`, which `file` holds, against the SHA-256 in `<run>.sha256` beside
/// it, if there is one: the bundle is usable without it, as when only the archive was copied.
fn check(packed: &Path, file: &mut File) -> Result<()> {
    let name = packed.file_name().and_then(|name| name.to_str());
    let run = name
        .and_then(|name| name.strip_suffix(".tar.gz"))
        .with_context(|| format!("{}: not a bundle, <run>.tar.gz", packed.display()))?;
    let sums = packed.with_file_name(format!("{run}.sha256"));
    let mut text = String::new();
    match File::open(&sums) {
        Ok(file) => file.take(MAX_SUMS + 1).read_to_string(&mut text),
        Err(error) if error.kind() == ErrorKind::NotFound => {
            eprintln!("{}: no checksum beside it", packed.display());
            return Ok(());
        }
        Err(error) => Err(error),
    }
    .with_context(|| format!("reading {}", sums.display()))?;
    ensure!(
        u64::try_from(text.len()).is_ok_and(|len| len <= MAX_SUMS),
        "{}: more than {MAX_SUMS} bytes, not one line of sha256sum's",
        sums.display()
    );
    let expected = text.split_whitespace().next().unwrap_or_default();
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
