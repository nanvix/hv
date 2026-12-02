// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where hv puts the root kernel and its boot data in the root's RAM.
//!
//! The choice is deterministic: each object goes at the lowest address that its constraints and
//! the objects placed before it allow, given the root's free RAM in ascending order, in this
//! order:
//! - the kernel's window, `init_size` bytes from its load address: aligned to `kernel_alignment`,
//!   at or above `pref_address`, so the kernel runs where hv loaded it;
//! - a copy of the initrd, only if the kernel can't use it where hvloader loaded it;
//! - the boot block: the boot parameters, the command line, `setup_data`, the GDT, and the page
//!   tables that the kernel starts with;
//! - the firmware block: the tables that stand in for firmware, which the e820 map reserves.
//!
//! Nothing goes below 1 MiB, which the root needs for its real-mode trampolines, and nothing
//! overlaps what hvloader loaded. Without `XLF_CAN_BE_LOADED_ABOVE_4G`, the kernel stays below
//! 4 GiB, and the initrd below `initrd_addr_max`. The boot and firmware blocks always do, since
//! `cmd_line_ptr` and the RSDT hold 32-bit addresses.

use vstd::prelude::*;

use super::header::{SetupHeader, XLF_CAN_BE_LOADED_ABOVE_4G};
use super::place::{Request, Span, place};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The end of the memory that hv leaves to the root: 1 MiB.
pub const LOW_END: u64 = 0x10_0000;

/// The end of 32-bit addresses: 4 GiB.
pub const END_4G: u64 = 0x1_0000_0000;

/// The end of the memory where hv places anything for the root: 512 GiB, which one page of
/// page-directory pointers maps.
pub const PLACE_END: u64 = 0x80_0000_0000;

/// The alignment of the initrd's copy, the boot block, and the firmware block.
pub const PAGE: u64 = 0x1000;

/// What hvloader loaded for the root. hv reads them while it builds the root's memory, so
/// nothing it places overlaps them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loaded {
    /// The kernel image.
    pub kernel: Span,
    /// The initrd; empty if there's none.
    pub initrd: Span,
    /// The command line.
    pub cmdline: Span,
}

/// Where hv puts each object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The kernel's window: it starts at the load address, where hv copies the protected-mode
    /// code, and it's `init_size` bytes long.
    pub kernel: Span,
    /// The initrd that the kernel gets: where hvloader loaded it, or hv's copy; empty if there's
    /// none.
    pub initrd: Span,
    /// The boot block.
    pub boot: Span,
    /// The firmware block.
    pub firmware: Span,
}

/// The object that has no room in the root's free RAM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Kernel,
    Initrd,
    Boot,
    Firmware,
}

/// Places the kernel described by `header`, the initrd in `loaded`, a boot block of `boot_size`
/// bytes, and a firmware block of `firmware_size` bytes in `free`, the root's free RAM. Its spans
/// are in ascending order: [`place`] takes the first span with room, so that's the lowest place.
pub fn plan(
    header: &SetupHeader,
    free: &[Span],
    loaded: Loaded,
    boot_size: u64,
    firmware_size: u64,
) -> (r: Result<Layout, Error>)
    requires
        header.loadable(),
        spec::ascending(free@),
        boot_size > 0,
        firmware_size > 0,
    ensures
        r matches Ok(layout) ==> spec::valid(
            *header,
            free@,
            loaded,
            boot_size,
            firmware_size,
            layout,
        ),
{
    let above_4g = header.xloadflags & XLF_CAN_BE_LOADED_ABOVE_4G != 0;
    let empty = Span { start: 0, end: 0 };
    let mut taken = [loaded.kernel, loaded.initrd, loaded.cmdline, empty, empty, empty];
    let window = Request {
        size: header.init_size,
        align: header.kernel_alignment,
        min: if header.pref_address > LOW_END {
            header.pref_address
        } else {
            LOW_END
        },
        end: if above_4g {
            PLACE_END
        } else {
            END_4G
        },
    };
    let kernel = match place(free, taken.as_slice(), window) {
        Some(start) => Span { start, end: start + header.init_size },
        None => return Err(Error::Kernel),
    };
    proof {
        proofs::lemma_clear(taken@, kernel);
    }
    taken[3] = kernel;
    let initrd_end = if above_4g {
        PLACE_END
    } else {
        header.initrd_addr_max + 1
    };
    let initrd = if loaded.initrd.start >= loaded.initrd.end || (LOW_END <= loaded.initrd.start
        && loaded.initrd.end <= initrd_end) {
        loaded.initrd
    } else {
        let size = loaded.initrd.end - loaded.initrd.start;
        let copy = Request { size, align: PAGE, min: LOW_END, end: initrd_end };
        match place(free, taken.as_slice(), copy) {
            Some(start) => {
                let copy = Span { start, end: start + size };
                proof {
                    proofs::lemma_clear(taken@, copy);
                }
                copy
            },
            None => return Err(Error::Initrd),
        }
    };
    taken[4] = initrd;
    let block = Request { size: boot_size, align: PAGE, min: LOW_END, end: END_4G };
    let boot = match place(free, taken.as_slice(), block) {
        Some(start) => Span { start, end: start + boot_size },
        None => return Err(Error::Boot),
    };
    proof {
        proofs::lemma_clear(taken@, boot);
    }
    taken[5] = boot;
    let block = Request { size: firmware_size, align: PAGE, min: LOW_END, end: END_4G };
    let firmware = match place(free, taken.as_slice(), block) {
        Some(start) => Span { start, end: start + firmware_size },
        None => return Err(Error::Firmware),
    };
    proof {
        proofs::lemma_clear(taken@, firmware);
    }
    Ok(Layout { kernel, initrd, boot, firmware })
}

} // verus!
