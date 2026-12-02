// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `/dev/hv-spike` interface, which the module and its user-space test both include with
//! `#[path]`, as hvdrv and hv include hv-abi: plain Rust without dependencies, which builds with the
//! kernel's rustc and with hv's.

/// Reads the first word of the run page's second page, as the module sees it: a `u64`.
pub(crate) const RUN_PAGE: u32 = ioc(DIR_READ, 0x03, size_of::<u64>());
/// Issues the VMCALL stub's probe call: [`Vmcall`].
pub(crate) const VMCALL: u32 = ioc(DIR_READ, 0x04, size_of::<Vmcall>());

/// The size of the run page, which a file maps at offset 0: two pages, as hv's run pages.
pub(crate) const RUN_PAGE_SIZE: usize = 2 * PAGE_SIZE;
/// The first word of the run page, which the module writes when the device is opened.
pub(crate) const RUN_PAGE_MAGIC: u64 = u64::from_le_bytes(*b"hv-spike");
/// The page size.
pub(crate) const PAGE_SIZE: usize = 4096;

/// `VMCALL`'s result.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Vmcall {
    /// The hypervisor's vendor signature: EBX, ECX, and EDX of CPUID 4000_0000h.
    pub(crate) signature: [u32; 3],
    /// 1 if the module issued the probe call, which it does only under hv or Hyper-V.
    pub(crate) called: u32,
    /// The probe call's result, from `RAX`.
    pub(crate) result: u64,
}

const DIR_READ: u32 = 2;
/// The device's ioctl type.
const TYPE: u32 = b'h' as u32;

/// Linux's `_IOC` encoding of an ioctl number.
const fn ioc(dir: u32, nr: u32, size: usize) -> u32 {
    dir << 30 | (size as u32) << 16 | TYPE << 8 | nr
}
