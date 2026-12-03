// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `/dev/hv-spike` interface, which the module and its user-space test both include with
//! `#[path]`, as hvdrv and hv include hv-abi: plain Rust without dependencies, which builds with the
//! kernel's rustc and with hv's.

/// Pins a range of the caller's memory: [`PinRange`]. A file holds one pinned range at a time.
pub(crate) const PIN: u32 = ioc(DIR_READ | DIR_WRITE, 0x01, size_of::<PinRange>());
/// Unpins the file's range, and returns how many pages were pinned.
pub(crate) const UNPIN: u32 = ioc(DIR_NONE, 0x02, 0);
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
/// The most pages that one `PIN` takes: 1 GiB.
pub(crate) const MAX_PIN_PAGES: u64 = 1 << 18;
/// The first word of each page that the test pins holds this, xored with the page's index.
pub(crate) const PATTERN: u64 = 0x7465_7374_7061_6765;
/// The module writes this, xored with the page's index, to the second word of each pinned page.
pub(crate) const MARKER: u64 = 0x6d6f_6475_6c65_6b6d;

/// `PIN`'s argument.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct PinRange {
    /// In: the range's start, page aligned.
    pub(crate) addr: u64,
    /// In: the range's length in bytes, a multiple of the page size.
    pub(crate) len: u64,
    /// Out: the pages pinned.
    pub(crate) pages: u64,
    /// Out: the pages whose first word held [`PATTERN`].
    pub(crate) matched: u64,
    /// Out: how many of the range's 2 MiB chunks, at 2 MiB-aligned addresses, have physically
    /// contiguous and 2 MiB-aligned frames, as a large-page `MapGpaPages` entry needs.
    pub(crate) large: u64,
    /// Out: the largest order of the folios that hold the pinned pages.
    pub(crate) max_order: u64,
}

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

const DIR_NONE: u32 = 0;
const DIR_WRITE: u32 = 1;
const DIR_READ: u32 = 2;
/// The device's ioctl type.
const TYPE: u32 = b'h' as u32;

/// Linux's `_IOC` encoding of an ioctl number.
const fn ioc(dir: u32, nr: u32, size: usize) -> u32 {
    dir << 30 | (size as u32) << 16 | TYPE << 8 | nr
}
