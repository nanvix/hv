// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The boot block: the root kernel's boot parameters, hv's page tables and GDT, the command line,
//! and the `SETUP_E820_EXT` node of a long e820 map, in one page-aligned block of the root's RAM
//! below 4 GiB. Before the kernel allocates any memory, it has copied the boot parameters and the
//! command line, reserved the `setup_data` nodes, and left hv's page tables and GDT, so the block
//! stays RAM in the e820 map.
//!
//! The firmware block, which the e820 map reserves, holds the root's ACPI view, then hv's EFI
//! tables from the next page boundary.

use hv_abi_verus::boot::Framebuffer;
use vstd::prelude::*;

use super::cmdline;
use super::e820::{self, ENTRY_SIZE, Region, SETUP_HEADER_SIZE, ZEROPAGE_ENTRIES};
use super::efi::{self, Info};
use super::entry::{self, Entry};
use super::header::SetupHeader;
use super::layout::Layout;
use super::params::{self, Pointers};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use super::e820::MAX_ENTRIES;
#[cfg(verus_only)]
use super::layout::END_4G;

verus! {

/// Where hv's page tables lie in the boot block, after the boot parameters.
pub const TABLES: usize = 0x1000;

/// Where hv's GDT lies, after the page tables.
pub const GDT: usize = 0xc000;

/// Where the command line lies, after the GDT.
pub const CMDLINE: usize = 0xc020;

/// What the boot block describes besides the e820 map and the command line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Root {
    /// The kernel's setup header.
    pub header: SetupHeader,
    /// Where hv put the kernel, the initrd, and the blocks.
    pub layout: Layout,
    pub framebuffer: Framebuffer,
    /// The root's RSDP.
    pub acpi_rsdp: u64,
    /// hv's EFI tables in the firmware block.
    pub efi: Info,
}

/// Why hv can't write the boot block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// hv refuses the command line.
    Cmdline(cmdline::Error),
    /// The e820 map has fewer than two entries, which Linux takes for a missing map.
    Map,
}

/// Where the `SETUP_E820_EXT` node lies for a kernel whose `cmdline_size` is `max`: at the first
/// multiple of 8 past the command line's `max + 1` bytes.
pub fn ext(max: u64) -> (r: u64)
    requires
        max <= u32::MAX,
    ensures
        r == spec::ext(max as int),
{
    (CMDLINE as u64 + max + 8) / 8 * 8
}

/// The boot block's size, for a kernel whose `cmdline_size` is `max` and an e820 map of `entries`
/// entries. It's a `u64`: a kernel may declare a command line too long for the block to fit in
/// memory, and then hv's layout finds no room for it.
pub fn size(max: u64, entries: usize) -> (r: u64)
    requires
        max <= u32::MAX,
        entries <= MAX_ENTRIES,
    ensures
        r == spec::size(max as int, entries as int),
{
    let ext = ext(max);
    if entries <= ZEROPAGE_ENTRIES {
        return ext;
    }
    proof {
        proofs::lemma_ext_size(entries as int);
    }
    ext + (SETUP_HEADER_SIZE + (entries - ZEROPAGE_ENTRIES) * ENTRY_SIZE) as u64
}

/// `x` rounded up to a page boundary.
fn page_up(x: u64) -> (r: u64)
    requires
        x <= u32::MAX * 2,
    ensures
        r == spec::page_up(x as int),
{
    if x.is_multiple_of(0x1000) {
        x
    } else {
        x - x % 0x1000 + 0x1000
    }
}

/// Where hv's EFI tables lie in the firmware block, after a root ACPI view of at most `acpi`
/// bytes, and the block's size, with an EFI memory map of `entries` descriptors. Both are
/// page-aligned, so the e820 map can give the view's pages and the tables' pages their own types.
pub fn firmware(acpi: u64, entries: usize) -> (r: (u64, u64))
    requires
        acpi <= u32::MAX,
        entries <= MAX_ENTRIES,
    ensures
        r == spec::firmware(acpi as int, entries as int),
{
    let tables = page_up(acpi);
    (tables, page_up(tables + efi::size(entries) as u64))
}

/// Writes the boot block into `b`, which is all zeros, [`size`] bytes long, and lies at the
/// physical address `base`, for the kernel `image` that `root` describes: the boot parameters,
/// which point at the command line for `user`, the initrd, the e820 map `map`, the framebuffer,
/// the root's RSDP, and hv's EFI tables; hv's page tables and GDT; and, if `map` is long, its
/// `SETUP_E820_EXT` node. Returns the kernel's entry state. On an error, `b` is unchanged.
pub fn write(b: &mut [u8], base: u64, image: &[u8], user: &[u8], map: &[Region], root: &Root) -> (r:
    Result<Entry, Error>)
    requires
        root.header.wf(image@.len()),
        e820::spec::sorted(map@),
        map.len() <= MAX_ENTRIES,
        old(b)@.len() == spec::size(root.header.cmdline_size as int, map.len() as int),
        forall|i: int| 0 <= i < old(b)@.len() ==> #[trigger] old(b)@[i] == 0,
        base % 0x1000 == 0,
        base + old(b)@.len() <= END_4G,
        entry::spec::window(root.layout.kernel),
    ensures
        r is Ok <==> map.len() >= 2 && cmdline::spec::valid(user@, root.header.cmdline_size as int),
        r matches Ok(e) ==> spec::valid(final(b)@, base as int, image@, user@, map@, *root) && e
            == spec::entry(base, *root),
        r is Err ==> final(b)@ == old(b)@,
{
    let header = &root.header;
    if map.len() < 2 {
        return Err(Error::Map);
    }
    if let Err(e) = cmdline::write(b, CMDLINE, user, header.cmdline_size) {
        return Err(Error::Cmdline(e));
    }
    let ghost lined = b@;
    entry::write_tables(b, TABLES, base + TABLES as u64, root.layout.kernel);
    let ghost tabled = b@;
    entry::write_gdt(b, GDT);
    let ext = ext(header.cmdline_size);
    proof {
        // The block holds the node, so its offset fits in a usize.
        assert(ext <= b@.len());
    }
    let setup_data = if map.len() > ZEROPAGE_ENTRIES {
        e820::write_ext(b, ext as usize, map);
        base + ext
    } else {
        0
    };
    let ghost extended = b@;
    let ptrs = Pointers {
        cmdline: base + CMDLINE as u64,
        initrd: root.layout.initrd,
        setup_data,
        acpi_rsdp: root.acpi_rsdp,
        efi: root.efi,
    };
    // The map has two entries or more, so this succeeds.
    let _ = params::write(b, image, header, ptrs, map, &root.framebuffer);
    proof {
        entry::proofs::lemma_tables_kept(
            tabled,
            b@,
            TABLES as int,
            base + TABLES,
            root.layout.kernel,
        );
        if map.len() > ZEROPAGE_ENTRIES {
            proofs::lemma_ext_kept(extended, b@, ext as int, map@);
        }
        proofs::lemma_line_kept(lined, b@, user@);
    }
    Ok(entry::entry(root.layout.kernel.start, base, base + TABLES as u64, base + GDT as u64))
}

} // verus!
