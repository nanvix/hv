//! The boot volume: the file system that hvloader was started from.

use hv_abi::boot::PhysRange;
use uefi::CString16;
use uefi::boot::{self, ScopedProtocol};
use uefi::proto::media::file::{Directory, File as _, FileAttribute, FileInfo, FileMode};
use uefi::proto::media::fs::SimpleFileSystem;

use crate::error::{Context, Error, Result};
use crate::memory::{Handover, Pages};

pub struct Volume {
    root: Directory,
    _file_system: ScopedProtocol<SimpleFileSystem>,
}

/// A file's contents, in pages of their own.
pub struct File {
    pages: Pages,
    size: usize,
}

impl Volume {
    pub fn open() -> Result<Self> {
        let mut file_system =
            boot::get_image_file_system(boot::image_handle()).context("opening the boot volume")?;
        let root = file_system
            .open_volume()
            .context("opening the boot volume")?;
        Ok(Self {
            root,
            _file_system: file_system,
        })
    }

    pub fn read(&mut self, path: &str) -> Result<File> {
        let name = CString16::try_from(path)
            .map_err(|_| Error::new(format_args!("{path}: not a valid UEFI path")))?;
        let mut file = self
            .root
            .open(&name, FileMode::Read, FileAttribute::empty())
            .context(path)?
            .into_regular_file()
            .ok_or_else(|| Error::new(format_args!("{path}: not a file")))?;
        let size = file.get_boxed_info::<FileInfo>().context(path)?.file_size() as usize;
        let mut pages = Pages::allocate(size as u64)?;
        let read = file.read(&mut pages.as_mut_slice()[..size]).context(path)?;
        if read != size {
            return Err(Error::new(format_args!(
                "{path}: read {read} of {size} bytes"
            )));
        }
        Ok(File { pages, size })
    }
}

impl File {
    pub fn bytes(&mut self) -> &[u8] {
        &self.pages.as_mut_slice()[..self.size]
    }

    /// Hands the file's pages over for hv, and returns where the contents are.
    pub fn hand_over(self, handover: &mut Handover) -> PhysRange {
        PhysRange {
            base: handover.add(self.pages).base,
            size: self.size as u64,
        }
    }
}
