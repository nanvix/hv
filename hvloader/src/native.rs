// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Native mode, the bare-metal ladder's stage without hv (docs/bare-metal.md, "Unattended runs"):
//! hvloader starts the root's kernel itself, through the kernel's EFI stub, which exits boot
//! services on its own. Like a boot loader, hvloader hands the stub its command line as the
//! image's load options, and its initramfs through the LoadFile2 protocol on the device path that
//! the stub looks for it on (Linux's `LINUX_EFI_INITRD_MEDIA_GUID`).

use alloc::boxed::Box;
use core::convert::Infallible;
use core::ffi::c_void;
use core::mem::ManuallyDrop;
use core::ptr;

use hv_abi::boot::PhysRange;
use hvloader_core::config::Root;
use hvloader_core::native;
use uefi::boot::{self, LoadImageSource};
use uefi::proto::loaded_image::LoadedImage;
use uefi::{CStr16, CString16, Handle, Status};
use uefi_raw::Boolean;
use uefi_raw::protocol::device_path::DevicePathProtocol;
use uefi_raw::protocol::media::LoadFile2Protocol;

use crate::console::println;
use crate::error::{Context, Error, Result};
use crate::record;
use crate::results::Results;
use crate::volume::{File, Volume};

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

/// Starts the root's kernel as `root` says, with the command line of [`native::cmdline`], which
/// keeps the persistent log region `persistent_log` from the kernel, and names the boot's
/// directory, `results`, if there's one, where hvloader keeps its log and `bootinfo.bin` right
/// before the start. It returns only if the kernel couldn't start, or if it returned.
pub fn boot(
    volume: &mut Volume,
    root: &Root,
    persistent_log: PhysRange,
    results: Option<&mut Results>,
) -> Result<Infallible> {
    let seq = results.as_ref().map(|results| results.seq);
    let cmdline = native::cmdline(&root.cmdline, persistent_log, seq).map_err(Error::new)?;
    let options = CString16::try_from(cmdline.as_str())
        .map_err(|_| Error::new("the root's command line isn't valid UCS-2"))?;
    let mut kernel = volume.read(&root.kernel)?;
    let initrd = root
        .initrd
        .as_deref()
        .map(|path| volume.read(path))
        .transpose()?;
    let source = LoadImageSource::FromBuffer {
        buffer: kernel.bytes(),
        file_path: None,
    };
    let image = boot::load_image(boot::image_handle(), source).context(&root.kernel)?;
    drop(kernel);
    let served = prepare(image, &options, initrd).inspect_err(|_| {
        // Unstarted, the image stays loaded.
        let _ = boot::unload_image(image);
    })?;
    println!("hvloader: starting the root's kernel without hv ({cmdline})");
    if let Some(results) = results {
        results.write_log();
        // An unattended stick never hands over without the watchdog. hvloader writes the record
        // before it arms it, so that a boot that dies arming it still leaves one, then again with
        // the watchdog as armed (section 12), whether or not that succeeded.
        record::write_native(results);
        let armed = results.watchdog.arm();
        record::write_native(results);
        if let Err(error) = armed {
            crate::power_off(
                &error,
                "hvloader can't arm the platform's watchdog",
                Some(results),
            );
        }
    }
    let status = boot::start_image(image)
        .err()
        .map_or(Status::SUCCESS, |error| error.status());
    drop(served);
    Err(Error::new(format_args!(
        "{}: returned {status}",
        root.kernel
    )))
}

/// Gives the kernel's `image` its command line, `options`, which must outlive its start, and
/// serves it `initrd`, if there's one.
fn prepare(image: Handle, options: &CStr16, initrd: Option<File>) -> Result<Option<Served>> {
    let mut loaded = boot::open_protocol_exclusive::<LoadedImage>(image)
        .context("opening the kernel's LoadedImage")?;
    // At most `native::MAX_LEN` characters, 2 bytes each, and a NUL.
    let size = options.num_bytes() as u32;
    // SAFETY: `options` outlives the kernel's start, which is when the stub reads them.
    unsafe { loaded.set_load_options(options.as_ptr().cast(), size) };
    drop(loaded);
    initrd.map(Served::new).transpose()
}

/// The initramfs, which the stub reads through LoadFile2 on [`INITRD_PATH`], until it's dropped.
struct Served {
    handle: Handle,
    /// Kept for good if the firmware won't let go of the protocol.
    initrd: ManuallyDrop<Box<Initrd>>,
}

impl Served {
    fn new(mut file: File) -> Result<Self> {
        let bytes = file.bytes();
        let (bytes, size) = (bytes.as_ptr(), bytes.len());
        let initrd = Box::new(Initrd {
            protocol: LoadFile2Protocol { load_file },
            bytes,
            size,
            _file: file,
        });
        let path = INITRD_PATH.as_ptr().cast();
        // SAFETY: `INITRD_PATH` is a whole device path, and static.
        let handle =
            unsafe { boot::install_protocol_interface(None, &DevicePathProtocol::GUID, path) }
                .context("installing the initramfs's device path")?;
        let protocol = ptr::from_ref(&initrd.protocol).cast();
        // SAFETY: the interface is the first field of `initrd`, which `load_file` implements, and
        // which `Served` keeps until the interface is gone.
        let installed = unsafe {
            boot::install_protocol_interface(Some(handle), &LoadFile2Protocol::GUID, protocol)
        };
        if let Err(error) = installed {
            // SAFETY: only hvloader knows of the handle, which has the device path alone.
            let _ = unsafe {
                boot::uninstall_protocol_interface(handle, &DevicePathProtocol::GUID, path)
            };
            return Err(error).context("installing the initramfs's LoadFile2");
        }
        Ok(Self {
            handle,
            initrd: ManuallyDrop::new(initrd),
        })
    }
}

impl Drop for Served {
    fn drop(&mut self) {
        let protocol = ptr::from_ref(&self.initrd.protocol).cast();
        let path = INITRD_PATH.as_ptr().cast();
        // SAFETY: `new` installed both interfaces on the handle. Only the firmware references
        // them, and it refuses an uninstall while anything has them open.
        let gone = unsafe {
            boot::uninstall_protocol_interface(self.handle, &LoadFile2Protocol::GUID, protocol)
                .is_ok()
                && boot::uninstall_protocol_interface(self.handle, &DevicePathProtocol::GUID, path)
                    .is_ok()
        };
        if gone {
            // SAFETY: nothing can reach the initramfs any more, and this is its only drop.
            unsafe { ManuallyDrop::drop(&mut self.initrd) };
        }
    }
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
    // SAFETY: the firmware calls this with the interface that `Served::new` installed, the first
    // field of an `Initrd` that lives while it's installed, and with `size` valid, as LoadFile2
    // requires.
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
