// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How hv lays out the boot and firmware blocks, and what the boot block holds.

use vstd::prelude::*;

use super::{CMDLINE, GDT, Root, TABLES};
use crate::linux::cmdline::{self, SUFFIX};
use crate::linux::e820::{self, Region, ZEROPAGE_ENTRIES};
use crate::linux::efi::{DESC_SIZE, MEMMAP};
use crate::linux::entry::{self, Entry};
use crate::linux::params::{self, Pointers};

verus! {

/// Where the `SETUP_E820_EXT` node lies for a kernel whose `cmdline_size` is `max`.
pub open spec fn ext(max: int) -> int {
    (CMDLINE + max + 8) / 8 * 8
}

/// The boot block's size, for a kernel whose `cmdline_size` is `max` and an e820 map of
/// `entries` entries.
pub open spec fn size(max: int, entries: int) -> int {
    if entries <= ZEROPAGE_ENTRIES {
        ext(max)
    } else {
        ext(max) + e820::spec::ext_size(entries)
    }
}

/// `x` rounded up to a page boundary.
pub open spec fn page_up(x: int) -> int {
    (x + 0xfff) / 0x1000 * 0x1000
}

/// Where hv's EFI tables lie in the firmware block, after a root ACPI view of at most `acpi`
/// bytes, at the next page boundary, and the block's size, with an EFI memory map of `entries`
/// descriptors, up to a page boundary.
pub open spec fn firmware(acpi: int, entries: int) -> (u64, u64) {
    let tables = page_up(acpi);
    (tables as u64, page_up(tables + MEMMAP + entries * DESC_SIZE) as u64)
}

/// What the boot parameters point at in the boot block at `base`: its command line, its
/// `SETUP_E820_EXT` node if the e820 map has more than the boot parameters' entries, and the rest
/// as `root` says.
pub open spec fn pointers(base: int, entries: int, root: Root) -> Pointers {
    Pointers {
        cmdline: (base + CMDLINE) as u64,
        initrd: root.layout.initrd,
        setup_data: if entries > ZEROPAGE_ENTRIES {
            (base + ext(root.header.cmdline_size as int)) as u64
        } else {
            0
        },
        acpi_rsdp: root.acpi_rsdp,
        efi: root.efi,
    }
}

/// `b`, the boot block at `base`, holds the boot parameters for the kernel `image`, hv's page
/// tables and GDT, the command line for `user`, and the `SETUP_E820_EXT` node of `map` if it's
/// long.
pub open spec fn valid(
    b: Seq<u8>,
    base: int,
    image: Seq<u8>,
    user: Seq<u8>,
    map: Seq<Region>,
    root: Root,
) -> bool {
    &&& params::spec::valid(
        b,
        image,
        root.header,
        pointers(base, map.len() as int, root),
        map,
        root.framebuffer,
    )
    &&& entry::spec::tables(b, TABLES as int, base + TABLES, root.layout.kernel)
    &&& entry::spec::gdt(b, GDT as int)
    &&& b.subrange(CMDLINE as int, CMDLINE + user.len() + SUFFIX@.len() + 1) == cmdline::spec::line(
        user,
    )
    &&& map.len() > ZEROPAGE_ENTRIES ==> e820::spec::ext(
        b,
        ext(root.header.cmdline_size as int),
        map,
    )
}

/// The state in which the kernel that `root` places starts from the boot block at `base`.
pub open spec fn entry(base: u64, root: Root) -> Entry {
    entry::spec::entry(root.layout.kernel.start, base, (base + TABLES) as u64, (base + GDT) as u64)
}

} // verus!
