// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `/dev/hv`: the misc device that hvdrv registers under hv, and the files that open it
//! (docs/hvdrv.md, "The /dev/hv interface").

use kernel::{
    bindings, c_str, container_of,
    error::to_result,
    fs::File,
    ioctl::_IOC_SIZE,
    miscdevice::{MiscDevice, MiscDeviceOptions, MiscDeviceRegistration},
    prelude::*,
    types::Opaque,
    uaccess::{UserSlice, UserSliceWriter},
};

use crate::{discovery::Hv, uapi};

/// `/dev/hv`, and what its files share.
#[pin_data(PinnedDrop)]
pub(crate) struct Device {
    hv: Hv,
    /// The kernel crate's file operations for [`HvFile`], with this module as their owner, so that
    /// each open file holds a reference to the module. The kernel crate's own registration leaves
    /// the owner unset, and the module could then be unloaded while a file is open.
    #[pin]
    fops: Opaque<bindings::file_operations>,
    /// The misc device, which uses `fops`: registered last, and deregistered first.
    #[pin]
    misc: Opaque<bindings::miscdevice>,
}

// SAFETY: After registration, only the kernel's misc core, which serializes its accesses, uses the
// misc device and its file operations; files only read `hv`.
unsafe impl Send for Device {}
// SAFETY: As for `Send`.
unsafe impl Sync for Device {}

impl Device {
    /// Registers `/dev/hv`, for the `hv` that discovery found.
    pub(crate) fn register(hv: Hv) -> impl PinInit<Self, Error> {
        let raw = MiscDeviceOptions { name: c_str!("hv") }.into_raw::<HvFile>();
        let fops = bindings::file_operations {
            owner: crate::THIS_MODULE.as_ptr(),
            // SAFETY: `into_raw` points `fops` at the kernel crate's static file operations.
            ..unsafe { *raw.fops }
        };
        try_pin_init!(&this in Self {
            hv,
            fops: Opaque::new(fops),
            misc <- Opaque::try_ffi_init(move |misc: *mut bindings::miscdevice| {
                // SAFETY: `fops` is initialized, and it's pinned until the device is dropped,
                // after `misc` is deregistered.
                let fops = unsafe { Opaque::cast_into(&raw const (*this.as_ptr()).fops) };
                // SAFETY: The initializer may write to `misc`, which stays pinned until it's
                // deregistered, when the device is dropped.
                to_result(unsafe {
                    misc.write(bindings::miscdevice { fops, ..raw });
                    bindings::misc_register(misc)
                })
            }),
        })
    }
}

#[pinned_drop]
impl PinnedDrop for Device {
    fn drop(self: Pin<&mut Self>) {
        // SAFETY: The initializer registered `misc`.
        unsafe { bindings::misc_deregister(self.misc.get()) };
    }
}

/// An open `/dev/hv`.
pub(crate) struct HvFile {
    device: &'static Device,
}

#[vtable]
impl MiscDevice for HvFile {
    type Ptr = KBox<Self>;

    fn open(_file: &File, misc: &MiscDeviceRegistration<Self>) -> Result<KBox<Self>> {
        // SAFETY: `capable` only reads the current task's credentials.
        if !unsafe { bindings::capable(bindings::CAP_SYS_ADMIN as c_int) } {
            return Err(EPERM);
        }
        let misc = Opaque::cast_from(misc.as_raw()).cast_mut();
        // SAFETY: Only a `Device` registers `HvFile`'s misc device, as its `misc` field, and the
        // kernel crate's registration is a transparent wrapper of it. The file holds a reference
        // to the module, which drops its `Device` only when it's unloaded, after every file closes.
        let device = unsafe { &*container_of!(misc, Device, misc) };
        Ok(KBox::new(Self { device }, GFP_KERNEL)?)
    }

    fn ioctl(me: &Self, _file: &File, cmd: u32, arg: usize) -> Result<isize> {
        let user = UserSlice::new(UserPtr::from_addr(arg), _IOC_SIZE(cmd));
        match cmd {
            uapi::GET_INFO => me.info(user.writer()),
            _ => Err(ENOTTY),
        }
    }
}

impl HvFile {
    fn info(&self, mut writer: UserSliceWriter) -> Result<isize> {
        let hv = &self.device.hv;
        writer.write(&uapi::Info {
            version: uapi::VERSION,
            abi_version: hv.version,
            features: hv.features.0,
            max_vps: hv.max_vps,
            gpa_width: hv.gpa_width,
            max_partitions: hv.max_partitions,
            tsc_frequency: hv.tsc_frequency,
        })?;
        Ok(0)
    }
}
