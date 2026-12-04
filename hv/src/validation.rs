// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The glue around BootInfo validation: it hands hv-boot's verified checks the bytes that BootInfo
//! locates, stops hv if the record is invalid, and sorts the memory map of a valid one into
//! regions.

use alloc::vec;
use alloc::vec::Vec;
use core::slice;

use hv_abi::boot::BootInfo;
use hv_boot::info::{self, Layout};
use hv_boot::map::Kind;
use hv_boot::regions::{self, Region};
use hv_intrinsics::cpu;
use hv_mm::table::platform;

use crate::log::error;
use crate::{memory, stop};

/// The longest memory map or command line that hv reads: anything longer is a bogus size.
const MAX_BYTES: u64 = 1 << 32;

unsafe extern "C" {
    /// The start and the end of hv's image, from the linker script.
    static __hv_start: u8;
    static __hv_end: u8;
}

/// Validates `boot`, which hvloader handed over at the address `boot_info`, or stops hv with the
/// reason.
pub fn validate(boot: &BootInfo, boot_info: u64) -> Layout {
    let readable = readable(boot);
    let map = boot.memory_map;
    // SAFETY: hvloader wrote the memory map there, and the entry page tables identity-map every
    // byte below `readable`.
    let map = unsafe { bytes(map.base, map.size, readable) };
    let cmdline = boot.root.cmdline;
    // SAFETY: hvloader wrote the command line and its NUL there, and the entry page tables
    // identity-map every byte below `readable`.
    let cmdline = unsafe { bytes(cmdline.base, cmdline.size.saturating_add(1), readable) };
    let (start, end) = (&raw const __hv_start as u64, &raw const __hv_end as u64);
    match info::validate(
        boot,
        boot_info,
        map,
        cmdline,
        platform::frame_limit(address_sizes()),
        start,
        end - start,
    ) {
        Ok(layout) => layout,
        Err(reason) => stop::fatal(|| error!("BootInfo is invalid: {reason:?}")),
    }
}

/// The regions of the memory map of `boot`, which [`validate`] accepted, sorted by address.
pub fn regions(boot: &BootInfo) -> Vec<Region> {
    let map = boot.memory_map;
    // SAFETY: as in `validate`: the memory map is still there, and nothing changes it.
    let bytes = unsafe { bytes(map.base, map.size, readable(boot)) };
    let n = (map.size / u64::from(map.descriptor_size)) as usize;
    let empty = Region {
        start: 0,
        pages: 0,
        kind: Kind::Ram,
    };
    let mut sorted = vec![empty; n];
    match regions::sort(bytes, map.descriptor_size, n, &mut sorted) {
        Some(count) => {
            sorted.truncate(count);
            sorted
        }
        None => stop::fatal(|| error!("the memory map has more regions than descriptors")),
    }
}

/// CPUID 80000008H:EAX, whose bits 7:0 give the width of the processor's physical addresses:
/// hv-mm's verified `platform::frame_limit` decodes the frames that they reach, for validation
/// and for the frame table alike.
pub fn address_sizes() -> u32 {
    cpu::cpuid(0x8000_0008, 0).eax
}

/// The end of what hv reads of `boot`'s memory before validation: the entry identity map, which
/// validation checks to stay in the lower half of the address space.
fn readable(boot: &BootInfo) -> u64 {
    boot.entry.identity_end.min(info::LOWER_HALF_END)
}

/// The `len` bytes at `base`: none if `base` is null, `len` is bogus, or the bytes don't all lie
/// below `readable`, which validation then rejects.
///
/// # Safety
///
/// Every byte below `readable` is mapped, and the bytes stay unchanged for as long as the slice
/// lives.
unsafe fn bytes<'a>(base: u64, len: u64, readable: u64) -> &'a [u8] {
    if base == 0 || len > MAX_BYTES || base.checked_add(len).is_none_or(|end| end > readable) {
        return &[];
    }
    // SAFETY: the bytes lie below `readable`, without wrapping around, and the caller guarantees
    // that those are mapped and stay unchanged.
    unsafe { slice::from_raw_parts(memory::virt(base), len as usize) }
}
