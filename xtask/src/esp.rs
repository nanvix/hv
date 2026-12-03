//! FAT images for EFI system partitions (ESPs), built in memory with the `fatfs` crate.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Cursor, Write};
use std::path::PathBuf;

use anyhow::{Context, Result, bail};
use fatfs::{Date, DateTime, FileSystem, FormatVolumeOptions, FsOptions, Time, TimeProvider};

const MIB: usize = 1 << 20;

/// The earliest DOS time. Stamping every file with it keeps images reproducible (without chrono,
/// fatfs's default time provider writes an invalid date).
const EPOCH: DateTime = DateTime {
    date: Date {
        year: 1980,
        month: 1,
        day: 1,
    },
    time: Time {
        hour: 0,
        min: 0,
        sec: 0,
        millis: 0,
    },
};

#[derive(Debug)]
struct Epoch;

impl TimeProvider for Epoch {
    fn get_current_date(&self) -> Date {
        EPOCH.date
    }

    fn get_current_date_time(&self) -> DateTime {
        EPOCH
    }
}

/// The files that every hv ESP holds (docs/PLAN.md section 4.2): the image of the bare-metal
/// package `boot` as the removable-media loader, and hv.
pub fn hv_files(images: &BTreeMap<String, PathBuf>, boot: &str) -> Result<Vec<(String, Vec<u8>)>> {
    let read = |package: &str| -> Result<Vec<u8>> {
        let path = images
            .get(package)
            .with_context(|| format!("{package} isn't a bare-metal package"))?;
        fs::read(path).with_context(|| format!("failed to read {}", path.display()))
    };
    Ok(vec![
        ("EFI/BOOT/BOOTX64.EFI".to_owned(), read(boot)?),
        ("EFI/hv/hv.elf".to_owned(), read("hv")?),
    ])
}

/// A FAT image that holds `files`, each a `/`-separated path and its contents. FAT names are
/// case-insensitive, so no two paths may differ only in case.
pub fn build(files: &[(String, Vec<u8>)]) -> Result<Vec<u8>> {
    let mut paths = BTreeMap::new();
    for (path, _) in files {
        if let Some(first) = paths.insert(path.to_uppercase(), path) {
            bail!("{first} and {path} name the same file on the ESP");
        }
    }
    let content: usize = files.iter().map(|(_, data)| data.len()).sum();
    let size = (content + content / 4 + 16 * MIB).max(64 * MIB);
    let mut image = Cursor::new(vec![0; size.next_multiple_of(MIB)]);
    let label = FormatVolumeOptions::new().volume_label(*b"HV-ESP     ");
    fatfs::format_volume(&mut image, label).context("failed to format the ESP")?;
    image.set_position(0);
    let fs = FileSystem::new(&mut image, FsOptions::new().time_provider(&Epoch))?;
    for (path, data) in files {
        let write = || -> std::io::Result<()> {
            for (end, _) in path.match_indices('/') {
                fs.root_dir().create_dir(&path[..end])?;
            }
            fs.root_dir().create_file(path)?.write_all(data)
        };
        write().with_context(|| format!("failed to write {path} to the ESP"))?;
    }
    fs.unmount()?;
    Ok(image.into_inner())
}

#[cfg(test)]
mod tests;
