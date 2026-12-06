// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `HVRESULTS` (`hvloader_core::results`): hvloader finds it on the disk that it booted from, makes
//! the boot's directory, and writes its files there, each as `<name>.tmp`, flushed, then renamed,
//! so that a reset loses at most the file being written.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use hvloader_core::results::{self, LABEL};
use uefi::boot::{self, ScopedProtocol, SearchType};
use uefi::proto::device_path::{DevicePath, DevicePathNode, DeviceSubType, DeviceType};
use uefi::proto::loaded_image::LoadedImage;
use uefi::proto::media::file::{
    Directory, File as _, FileAttribute, FileInfo, FileMode, FileSystemVolumeLabel,
};
use uefi::proto::media::fs::SimpleFileSystem;
use uefi::{CStr16, CString16, Identify, Status};

use crate::console::{self, println};
use crate::error::{Context, Error, Result};
use crate::tco::Watchdog;

/// What `[ladder]` gives a boot: its directory, `HVRESULTS\boot\<seq>`, and the platform's
/// watchdog, which hvloader arms right before hand-over.
pub struct Results {
    pub seq: u16,
    pub watchdog: Watchdog,
    dir: Directory,
    _file_system: ScopedProtocol<SimpleFileSystem>,
}

impl Results {
    /// Finds `HVRESULTS` and makes the boot's directory, unless `\boot` holds `max_boots` boots'
    /// directories already.
    pub fn open(max_boots: u16, watchdog: Watchdog) -> Result<Self> {
        let mut file_system = find()?;
        let mut root = file_system.open_volume().context(LABEL)?;
        let mut boots = subdirectory(&mut root, results::BOOTS)?;
        let mut names = Vec::new();
        while let Some(entry) = boots
            .read_entry_boxed()
            .context("listing HVRESULTS\\boot")?
        {
            if entry.is_directory() {
                names.push(entry.file_name().to_string());
            }
        }
        let seq = results::next(names.iter().map(String::as_str), max_boots).map_err(Error::new)?;
        let dir = subdirectory(&mut boots, &results::name(seq))?;
        Ok(Self {
            seq,
            watchdog,
            dir,
            _file_system: file_system,
        })
    }

    /// Keeps hvloader's console lines so far in `hvloader.log`. A failure shows on the console
    /// only: the boot goes on without it.
    pub fn write_log(&mut self) {
        if let Err(error) = self.write("hvloader.log", &console::lines()) {
            println!("hvloader: {error}");
        }
    }

    /// Writes `bytes` to the file `name` in the boot's directory, in place of an earlier one: as
    /// `<name>.tmp`, flushed, then renamed, so that a reset loses at most this file.
    pub fn write(&mut self, name: &str, bytes: &[u8]) -> Result<()> {
        let path = format!(r"HVRESULTS\boot\{}\{name}", results::name(self.seq));
        let tmp = utf16(&format!("{name}.tmp"))?;
        let name16 = utf16(name)?;
        // Opening a file keeps its bytes, so a `.tmp` that an earlier write left, longer than
        // this one, would keep its tail.
        self.delete(&tmp, &format!("{path}.tmp"))?;
        let mode = FileMode::CreateReadWrite;
        let mut file = (self.dir.open(&tmp, mode, FileAttribute::empty()))
            .context(&path)?
            .into_regular_file()
            .ok_or_else(|| Error::new(format_args!("{path}.tmp: not a file")))?;
        file.write(bytes)
            .map_err(|error| Error::new(format_args!("{path}.tmp: {}", error.status())))?;
        file.flush().context(&path)?;
        self.delete(&name16, &path)?;
        let info = file.get_boxed_info::<FileInfo>().context(&path)?;
        let mut storage = Storage([0; 512]);
        let renamed = FileInfo::new(
            &mut storage.0,
            info.file_size(),
            info.physical_size(),
            *info.create_time(),
            *info.last_access_time(),
            *info.modification_time(),
            info.attribute(),
            &name16,
        )
        .map_err(|_| Error::new(format_args!("{path}: the name is too long")))?;
        file.set_info(renamed)
            .context(format_args!("renaming {path}.tmp"))?;
        file.flush().context(&path)
    }

    /// Deletes the file `name` in the boot's directory, whose path is `path`, if there's one. Only
    /// a file that isn't there needs no deletion: any other failure to open it fails, since the
    /// file may still be there.
    fn delete(&mut self, name: &CStr16, path: &str) -> Result<()> {
        let mode = FileMode::ReadWrite;
        match self.dir.open(name, mode, FileAttribute::empty()) {
            Err(error) if error.status() == Status::NOT_FOUND => Ok(()),
            file => file
                .context(format_args!("opening {path}"))?
                .delete()
                .context(format_args!("deleting {path}")),
        }
    }
}

/// Room for a `FileInfo` with a name, aligned as it must be.
#[repr(C, align(8))]
struct Storage([u8; 512]);

/// `HVRESULTS`'s file system: the volume labeled so, on the disk that hvloader was booted from.
fn find() -> Result<ScopedProtocol<SimpleFileSystem>> {
    let image = boot::open_protocol_exclusive::<LoadedImage>(boot::image_handle())
        .context("opening hvloader's image")?;
    let device = (image.device()).ok_or_else(|| Error::new("hvloader's image has no device"))?;
    drop(image);
    let boot_path: Box<DevicePath> = boot::open_protocol_exclusive::<DevicePath>(device)
        .context("opening the boot volume's device path")?
        .to_boxed();
    let handles = boot::locate_handle_buffer(SearchType::ByProtocol(&SimpleFileSystem::GUID))
        .context("listing the file systems")?;
    for &handle in handles.iter().filter(|&&handle| handle != device) {
        let Ok(path) = boot::open_protocol_exclusive::<DevicePath>(handle) else {
            continue;
        };
        if disk(&path) != disk(&boot_path) {
            continue;
        }
        drop(path);
        let Ok(mut file_system) = boot::open_protocol_exclusive::<SimpleFileSystem>(handle) else {
            continue;
        };
        let label = (file_system.open_volume().ok())
            .and_then(|mut root| root.get_boxed_info::<FileSystemVolumeLabel>().ok());
        if label.is_some_and(|label| label.volume_label().to_string().trim_end() == LABEL) {
            return Ok(file_system);
        }
    }
    Err(Error::new("no volume labeled HVRESULTS on the boot disk"))
}

/// The nodes of `path` that name its disk: all but a last hard drive (partition) node.
fn disk(path: &DevicePath) -> Vec<&DevicePathNode> {
    let mut nodes: Vec<_> = path.node_iter().collect();
    let partition = (DeviceType::MEDIA, DeviceSubType::MEDIA_HARD_DRIVE);
    if nodes
        .last()
        .is_some_and(|node| node.full_type() == partition)
    {
        nodes.pop();
    }
    nodes
}

/// Opens the directory `name` in `parent`, which it makes if there's none.
fn subdirectory(parent: &mut Directory, name: &str) -> Result<Directory> {
    let attributes = FileAttribute::DIRECTORY;
    (parent.open(&utf16(name)?, FileMode::CreateReadWrite, attributes))
        .context(format_args!("making HVRESULTS's {name}"))?
        .into_directory()
        .ok_or_else(|| Error::new(format_args!("HVRESULTS's {name} isn't a directory")))
}

fn utf16(name: &str) -> Result<CString16> {
    CString16::try_from(name).map_err(|_| Error::new(format_args!("{name}: not a UEFI name")))
}
