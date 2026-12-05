// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Native mode, the bare-metal ladder's stage without hv (docs/bare-metal.md, "Unattended runs"):
//! hvloader starts the root's kernel itself, through the kernel's EFI stub, which exits boot
//! services on its own. Like a boot loader, hvloader hands the stub its command line as the
//! image's load options, and its initramfs through the LoadFile2 protocol on the device path that
//! the stub looks for it on (Linux's `LINUX_EFI_INITRD_MEDIA_GUID`).

use alloc::boxed::Box;
use alloc::format;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::ffi::c_void;
use core::ptr;

use hv_abi::boot::PhysRange;
use hvloader_core::config::Root;
use uefi::boot::{self, LoadImageSource};
use uefi::proto::loaded_image::LoadedImage;
use uefi::{CString16, Status, println};
use uefi_raw::Boolean;
use uefi_raw::protocol::device_path::DevicePathProtocol;
use uefi_raw::protocol::media::LoadFile2Protocol;

use crate::error::{Context, Error, Result};
use crate::volume::{File, Volume};

/// What hvloader adds to the root's command line in native mode, for the ladder's runner.
pub const STAGE: &str = "hv.bm.stage=native";

/// The initramfs's device path: a vendor-defined media node (type 4, subtype 3, 20 bytes) for
/// `LINUX_EFI_INITRD_MEDIA_GUID`, 5568e427-68fc-4f3d-ac74-ca555231cc68, in its byte order, then
/// the end of the path (type 0x7f, subtype 0xff, 4 bytes).
static INITRD_PATH: [u8; 24] = [
    0x04, 0x03, 0x14, 0x00, 0x27, 0xe4, 0x68, 0x55, 0xfc, 0x68, 0x3d, 0x4f, 0xac, 0x74, 0xca, 0x55,
    0x52, 0x31, 0xcc, 0x68, 0x7f, 0xff, 0x04, 0x00,
];

/// The initramfs, as LoadFile2 serves it to the stub.
#[repr(C)]
struct Initrd {
    /// First, so that the protocol's interface is the structure's address.
    protocol: LoadFile2Protocol,
    bytes: *const u8,
    size: usize,
    _file: File,
}

/// Starts the root's kernel as `root` says. After its command line come `memmap=` for the
/// persistent log region `persistent_log`, if there's one, which marks it reserved so that the
/// kernel leaves the last boot of hv's log in it for the next, then [`STAGE`]. It returns only if
/// the kernel couldn't start, or if it returned.
pub fn boot(volume: &mut Volume, root: &Root, persistent_log: PhysRange) -> Result<Infallible> {
    let mut kernel = volume.read(&root.kernel)?;
    let initrd = root
        .initrd
        .as_deref()
        .map(|path| volume.read(path))
        .transpose()?;
    let memmap = (persistent_log.size != 0).then(|| {
        let PhysRange { base, size } = persistent_log;
        format!("memmap={}K${base:#x}", size >> 10)
    });
    let parts = [Some(root.cmdline.as_str()), memmap.as_deref(), Some(STAGE)];
    let parts: Vec<&str> = parts
        .into_iter()
        .flatten()
        .filter(|part| !part.is_empty())
        .collect();
    let cmdline = parts.join(" ");
    let options = CString16::try_from(cmdline.as_str())
        .map_err(|_| Error::new("the root's command line isn't valid UCS-2"))?;
    let source = LoadImageSource::FromBuffer {
        buffer: kernel.bytes(),
        file_path: None,
    };
    let image = boot::load_image(boot::image_handle(), source).context(&root.kernel)?;
    drop(kernel);
    let mut loaded = boot::open_protocol_exclusive::<LoadedImage>(image).context(&root.kernel)?;
    let size = u32::try_from(options.num_bytes())
        .map_err(|_| Error::new("the root's command line is too long"))?;
    // SAFETY: `options` outlives the kernel's start, which is when the stub reads them.
    unsafe { loaded.set_load_options(options.as_ptr().cast(), size) };
    drop(loaded);
    if let Some(initrd) = initrd {
        serve(initrd)?;
    }
    println!("hvloader: starting the root's kernel without hv ({cmdline})");
    let status = boot::start_image(image)
        .err()
        .map_or(Status::SUCCESS, |error| error.status());
    Err(Error::new(format_args!(
        "{}: returned {status}",
        root.kernel
    )))
}

/// Serves `file` to the stub as its initramfs, through LoadFile2 on [`INITRD_PATH`]. The file
/// stays allocated for good, as the protocol does.
fn serve(mut file: File) -> Result<()> {
    let bytes = file.bytes();
    let (bytes, size) = (bytes.as_ptr(), bytes.len());
    let initrd = Box::leak(Box::new(Initrd {
        protocol: LoadFile2Protocol { load_file },
        bytes,
        size,
        _file: file,
    }));
    // SAFETY: `INITRD_PATH` is a whole device path, static, and so is the leaked `initrd`, whose
    // first field is the protocol's interface, which `load_file` implements.
    unsafe {
        let path = INITRD_PATH.as_ptr().cast();
        let handle = boot::install_protocol_interface(None, &DevicePathProtocol::GUID, path)
            .context("installing the initramfs's device path")?;
        let protocol = ptr::from_ref(&initrd.protocol).cast();
        boot::install_protocol_interface(Some(handle), &LoadFile2Protocol::GUID, protocol)
            .context("installing the initramfs's LoadFile2")?;
    }
    Ok(())
}

/// LoadFile2's LoadFile: copies the initramfs to `buffer` if it holds `*size` bytes or more, and
/// sets `*size` to the initramfs's size.
unsafe extern "efiapi" fn load_file(
    this: *mut LoadFile2Protocol,
    _path: *const DevicePathProtocol,
    boot_policy: Boolean,
    size: *mut usize,
    buffer: *mut c_void,
) -> Status {
    if boot_policy != Boolean::FALSE {
        return Status::UNSUPPORTED;
    }
    if this.is_null() || size.is_null() {
        return Status::INVALID_PARAMETER;
    }
    // SAFETY: the firmware calls this with the interface that `serve` installed, the first field
    // of an `Initrd` that lives for good, and with `size` valid, as LoadFile2 requires.
    let (initrd, room) = unsafe { (&*this.cast::<Initrd>(), size.read()) };
    // SAFETY: as above, for `size`.
    unsafe { size.write(initrd.size) };
    if buffer.is_null() || room < initrd.size {
        return Status::BUFFER_TOO_SMALL;
    }
    // SAFETY: `initrd.bytes` holds `initrd.size` bytes, and the caller's `buffer` holds `room`,
    // which is at least as many; hvloader's pages and the caller's buffer don't overlap.
    unsafe { ptr::copy_nonoverlapping(initrd.bytes, buffer.cast(), initrd.size) };
    Status::SUCCESS
}
