// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spike: a throwaway Rust-for-Linux module that tries out, on kernel-hv, what hvdrv needs
//! (docs/r4l-notes.md): a root-only misc device, an `mmap`ed run page, pinned user memory, and a
//! VMCALL stub on hv-abi.

use kernel::{
    bindings, c_str,
    fs::File,
    ioctl::{_IO, _IOR, _IOWR},
    miscdevice::{MiscDevice, MiscDeviceOptions, MiscDeviceRegistration},
    mm::virt::{VmaNew, flags},
    new_mutex,
    page::{PAGE_SIZE, Page},
    prelude::*,
    sync::Mutex,
    transmute::{AsBytes, FromBytes},
    uaccess::UserSlice,
};

// hvdrv builds hv-abi with the kernel's rustc (docs/PLAN.md §4.8): its crate root becomes a module,
// whose `#![no_std]` means nothing here. The module uses a few of its items, and none outside this
// crate.
#[allow(dead_code, unreachable_pub, unused_attributes)]
#[path = "../../crates/hv-abi/src/lib.rs"]
mod hv_abi;
mod pin;
mod shim;
mod uapi;
mod vmcall;

// The interface's plain-Rust encodings match the kernel's, and its structs have no padding.
const _: () = {
    let ty = b'h' as u32;
    assert!(uapi::PAGE_SIZE == PAGE_SIZE);
    assert!(uapi::PIN == _IOWR::<uapi::PinRange>(ty, 0x01));
    assert!(uapi::UNPIN == _IO(ty, 0x02));
    assert!(uapi::RUN_PAGE == _IOR::<u64>(ty, 0x03));
    assert!(uapi::VMCALL == _IOR::<uapi::Vmcall>(ty, 0x04));
    assert!(size_of::<uapi::Vmcall>() == 3 * 4 + 4 + 8);
};

module! {
    type: HvSpike,
    name: "hv_spike",
    authors: ["The Maintainers of Nanvix"],
    description: "hv's Rust-for-Linux spike",
    license: "Dual MIT/GPL",
}

#[pin_data]
struct HvSpike {
    #[pin]
    _misc: MiscDeviceRegistration<SpikeFile>,
}

impl kernel::InPlaceModule for HvSpike {
    fn init(_module: &'static ThisModule) -> impl PinInit<Self, Error> {
        let options = MiscDeviceOptions {
            name: c_str!("hv-spike"),
        };
        try_pin_init!(Self {
            _misc <- MiscDeviceRegistration::register(options),
        })
    }
}

/// An open `/dev/hv-spike`: its run page, and the user pages that it pinned.
#[pin_data]
struct SpikeFile {
    run_page: [Page; 2],
    #[pin]
    pinned: Mutex<pin::Pinned>,
}

#[vtable]
impl MiscDevice for SpikeFile {
    type Ptr = Pin<KBox<Self>>;

    fn open(_file: &File, _misc: &MiscDeviceRegistration<Self>) -> Result<Self::Ptr> {
        // SAFETY: `capable` only checks the current task's credentials.
        if !unsafe { bindings::capable(bindings::CAP_SYS_ADMIN as c_int) } {
            return Err(EPERM);
        }
        let run_page = [
            Page::alloc_page(GFP_KERNEL | __GFP_ZERO)?,
            Page::alloc_page(GFP_KERNEL | __GFP_ZERO)?,
        ];
        // SAFETY: The page is valid, and the word is within it.
        unsafe { shim::write_word(run_page[0].as_ptr(), 0, uapi::RUN_PAGE_MAGIC) };
        KBox::try_pin_init(
            try_pin_init!(Self {
                run_page,
                pinned <- new_mutex!(pin::Pinned::new()),
            }),
            GFP_KERNEL,
        )
    }

    /// Maps the run page, shared and not executable, as hvdrv will map a VP's run page.
    fn mmap(me: Pin<&Self>, _file: &File, vma: &VmaNew) -> Result {
        // SAFETY: The area is being set up, so nothing else writes its offset.
        let offset = unsafe { (*vma.as_ptr()).vm_pgoff };
        if offset != 0
            || vma.end() - vma.start() != uapi::RUN_PAGE_SIZE
            || vma.flags() & flags::SHARED == 0
        {
            return Err(EINVAL);
        }
        vma.try_clear_mayexec()?;
        vma.set_dontexpand();
        let vma = vma.set_mixedmap();
        for (index, page) in me.run_page.iter().enumerate() {
            vma.vm_insert_page(vma.start() + index * PAGE_SIZE, page)?;
        }
        Ok(())
    }

    fn ioctl(me: Pin<&Self>, _file: &File, cmd: u32, arg: usize) -> Result<isize> {
        // The argument of a known `cmd`, whose size the interface fixes.
        let user = |size| UserSlice::new(UserPtr::from_addr(arg), size);
        match cmd {
            uapi::PIN => me.pinned.lock().pin(user(size_of::<uapi::PinRange>())),
            uapi::UNPIN => Ok(me.pinned.lock().unpin()),
            uapi::RUN_PAGE => {
                // SAFETY: The page is valid, and the word is within it.
                let word = unsafe { shim::read_word(me.run_page[1].as_ptr(), 0) };
                user(size_of::<u64>()).writer().write(&word)?;
                Ok(0)
            }
            uapi::VMCALL => vmcall::probe(user(size_of::<uapi::Vmcall>()).writer()),
            _ => Err(ENOTTY),
        }
    }
}

// SAFETY: `PinRange` is `repr(C)` with only `u64` fields, so any bytes are a valid value.
unsafe impl FromBytes for uapi::PinRange {}
// SAFETY: `PinRange` is `repr(C)` with only `u64` fields, so it has no padding.
unsafe impl AsBytes for uapi::PinRange {}
// SAFETY: `Vmcall` is `repr(C)`, and its fields leave no padding (checked above): 12 bytes, 4,
// and 8.
unsafe impl AsBytes for uapi::Vmcall {}
