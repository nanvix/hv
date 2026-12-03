// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's boot setup end to end, from the setup header of a real kernel
//! (`fixtures/linux`): placement, the e820 map, hv's EFI tables, and the boot block, for the
//! machines that the boot protocol's checklist names.

use hv_abi_verus::boot::Framebuffer;
use hv_boot::bytes::{read_u32, read_u64};
use hv_boot::linux::block::{self, Root};
use hv_boot::linux::e820::{self, Kind, Region, ZEROPAGE_COUNT, ZEROPAGE_TABLE};
use hv_boot::linux::efi::{self, Tables};
use hv_boot::linux::entry::Entry;
use hv_boot::linux::header::{self, XLF_CAN_BE_LOADED_ABOVE_4G};
use hv_boot::linux::layout::{self, Layout, Loaded};
use hv_boot::linux::params::{
    CMD_LINE_PTR, EFI_MEMMAP_SIZE, EFI_SYSTAB, EXT_RAMDISK_IMAGE, RAMDISK_IMAGE, RAMDISK_SIZE,
    SETUP_DATA,
};
use hv_boot::linux::place::Span;

const AZL4: &[u8] = include_bytes!("fixtures/linux/azl4-6.18.64-1.1.bin");

/// The kernel image's size, which its header's `syssize` describes.
const AZL4_SIZE: usize = 16_403_304;

const MIB: u64 = 1 << 20;

const GIB: u64 = 1 << 30;

/// The Azure Linux 4 kernel, with its real setup header and zeros elsewhere: the setup reads
/// nothing else.
fn kernel() -> Vec<u8> {
    let mut image = vec![0; AZL4_SIZE];
    image[0x1f1..0x1f1 + AZL4.len()].copy_from_slice(AZL4);
    image
}

fn region(start: u64, end: u64, kind: Kind) -> Region {
    Region { start, end, kind }
}

fn span(start: u64, size: u64) -> Span {
    Span {
        start,
        end: start + size,
    }
}

/// A machine with RAM up to 9 GiB: the legacy hole; hv's 256 MiB at 3 GiB, above the payloads;
/// then RAM, the firmware's ACPI tables, and MMIO below 4 GiB.
fn machine() -> Vec<Region> {
    vec![
        region(0, 0x9_f000, Kind::Ram),
        region(0x9_f000, MIB, Kind::Reserved),
        region(MIB, 3 * GIB, Kind::Ram),
        region(3 * GIB, 3 * GIB + 256 * MIB, Kind::Reserved),
        region(3 * GIB + 256 * MIB, 0xdf00_0000, Kind::Ram),
        region(0xdf00_0000, 0xdf10_0000, Kind::Acpi),
        region(0xdf10_0000, 0xdf20_0000, Kind::Nvs),
        region(0xe000_0000, 0xf000_0000, Kind::Reserved),
        region(4 * GIB, 9 * GIB, Kind::Ram),
    ]
}

/// `regions` are nonempty, sorted, and disjoint, as `e820::build` requires.
fn assert_sorted(regions: &[Region]) {
    for r in regions {
        assert!(r.start < r.end, "{r:?}");
    }
    for pair in regions.windows(2) {
        assert!(pair[0].end <= pair[1].start, "{pair:?}");
    }
}

/// Payloads where UEFI's top-down allocator tends to put them.
fn loaded(initrd: Span) -> Loaded {
    Loaded {
        kernel: span(0xb000_0000, 16 * MIB),
        initrd,
        cmdline: span(0xb100_0000, 0x1000),
    }
}

/// What hv writes for the root.
struct Boot {
    layout: Layout,
    map: Vec<Region>,
    block: Vec<u8>,
    entry: Entry,
    tables: Vec<u8>,
}

/// Places and writes everything for `image` on a machine with the regions `machine`, an ACPI
/// view of at most `acpi` bytes, and the payloads `loaded`.
fn boot(image: &[u8], machine: &[Region], acpi: u64, loaded: Loaded) -> Boot {
    let header = header::parse(image).unwrap();
    assert_sorted(machine);
    let base = e820::build(machine);
    // The firmware block splits one RAM region into four at most.
    let most = base.len() + 3;
    let (tables, firmware) = block::firmware(acpi, most);
    let free: Vec<Span> = base
        .iter()
        .filter(|r| r.kind == Kind::Ram)
        .map(|r| Span {
            start: r.start,
            end: r.end,
        })
        .collect();
    let boot_size = block::size(header.cmdline_size, most);
    let layout = layout::plan(&header, &free, loaded, boot_size, firmware).unwrap();
    let view = layout.firmware.start + tables;
    let mut regions: Vec<Region> = Vec::new();
    for &r in &base {
        if r.start <= layout.firmware.start && layout.firmware.end <= r.end {
            regions.push(region(r.start, layout.firmware.start, r.kind));
            regions.push(region(layout.firmware.start, view, Kind::Acpi));
            regions.push(region(view, layout.firmware.end, Kind::Reserved));
            regions.push(region(layout.firmware.end, r.end, r.kind));
        } else {
            regions.push(r);
        }
    }
    regions.retain(|r| r.start < r.end);
    assert_sorted(&regions);
    let map = e820::build(&regions);
    assert!(map.len() <= most);
    let mut efi_tables = vec![0; efi::size(map.len())];
    let rsdp = layout.firmware.start;
    let t = Tables {
        acpi_rsdp: rsdp,
        smbios3: 0xdf05_0000,
        smbios: 0,
    };
    let info = efi::write(&mut efi_tables, view, t, &map);
    let root = Root {
        header,
        layout,
        framebuffer: Framebuffer::default(),
        acpi_rsdp: rsdp,
        efi: info,
    };
    let mut block = vec![0; block::size(header.cmdline_size, map.len()) as usize];
    let user = b"console=ttyS1 root=PARTUUID=6e7b1d2a-02";
    let entry = block::write(&mut block, layout.boot.start, image, user, &map, &root).unwrap();
    Boot {
        layout,
        map,
        block,
        entry,
        tables: efi_tables,
    }
}

/// The e820 entries in the boot parameters.
fn zeropage_map(b: &[u8]) -> Vec<(u64, u64, u32)> {
    (0..b[ZEROPAGE_COUNT] as usize)
        .map(|j| ZEROPAGE_TABLE + 20 * j)
        .map(|at| (read_u64(b, at), read_u64(b, at + 8), read_u32(b, at + 16)))
        .collect()
}

#[test]
fn boots_the_kernel_at_its_preferred_address() {
    let image = kernel();
    let initrd = span(0xa000_0000, 64 * MIB);
    let boot = boot(&image, &machine(), 0x3000, loaded(initrd));
    // The window sits at pref_address, 16 MiB, and the blocks fill the RAM from 1 MiB below it.
    assert_eq!(boot.layout.kernel, span(16 * MIB, 0x3ea_9000));
    assert_eq!(boot.layout.initrd, initrd);
    assert_eq!(boot.layout.boot.start, MIB);
    assert_eq!(boot.entry.rip, 16 * MIB + 0x200);
    assert_eq!(boot.entry.rsi, MIB);
    assert_eq!(read_u32(&boot.block, CMD_LINE_PTR) as u64, MIB + 0xc020);
    assert_eq!(read_u32(&boot.block, RAMDISK_IMAGE) as u64, initrd.start);
    assert_eq!(read_u32(&boot.block, RAMDISK_SIZE) as u64, 64 * MIB);
    assert_eq!(read_u64(&boot.block, SETUP_DATA), 0);
    // The firmware block is reserved: the view's pages as ACPI tables, and hv's EFI tables.
    let fw = boot.layout.firmware;
    let e820 = zeropage_map(&boot.block);
    assert!(e820.contains(&(fw.start, 0x3000, 3)));
    assert!(e820.contains(&(fw.start + 0x3000, fw.end - fw.start - 0x3000, 2)));
    assert_eq!(read_u32(&boot.block, EFI_SYSTAB) as u64, fw.start + 0x3000);
    assert_eq!(
        read_u32(&boot.block, EFI_MEMMAP_SIZE) as usize,
        40 * boot.map.len()
    );
    assert_eq!(&boot.tables[..8], b"IBI SYST");
}

#[test]
fn moves_the_kernel_when_its_preferred_address_is_taken() {
    let image = kernel();
    let mut machine = machine();
    machine.splice(
        2..3,
        [
            region(MIB, 15 * MIB, Kind::Ram),
            region(15 * MIB, 99 * MIB, Kind::Reserved),
            region(99 * MIB, 3 * GIB, Kind::Ram),
        ],
    );
    let boot = boot(&image, &machine, 0x3000, loaded(span(0xa000_0000, MIB)));
    // The next 2 MiB boundary in free RAM above pref_address.
    assert_eq!(boot.layout.kernel.start, 100 * MIB);
    assert_eq!(boot.entry.rip, 100 * MIB + 0x200);
    assert_eq!(boot.layout.boot.start, MIB);
}

#[test]
fn copies_a_large_initrd_the_kernel_cannot_reach() {
    let mut image = kernel();
    let initrd = span(5 * GIB, GIB);
    let reached = boot(&image, &machine(), 0x3000, loaded(initrd));
    assert_eq!(reached.layout.initrd, initrd);
    assert_eq!(read_u32(&reached.block, EXT_RAMDISK_IMAGE), 1);
    // Without XLF_CAN_BE_LOADED_ABOVE_4G, the kernel gets a copy below initrd_addr_max.
    let xloadflags = u16::from_le_bytes([image[0x236], image[0x237]]) & !XLF_CAN_BE_LOADED_ABOVE_4G;
    image[0x236..0x238].copy_from_slice(&xloadflags.to_le_bytes());
    let copied = boot(&image, &machine(), 0x3000, loaded(initrd));
    let copy = copied.layout.initrd;
    assert_eq!(copy.end - copy.start, GIB);
    assert!(copy.end <= 0x8000_0000);
    assert_eq!(read_u32(&copied.block, RAMDISK_IMAGE) as u64, copy.start);
    assert_eq!(read_u32(&copied.block, EXT_RAMDISK_IMAGE), 0);
}

#[test]
fn chains_a_fragmented_map_through_setup_data() {
    let image = kernel();
    let mut machine = machine();
    let high: Vec<Region> = (0..300)
        .map(|i| {
            let start = 4 * GIB + i * 4 * MIB;
            let kind = if i % 2 == 0 {
                Kind::Ram
            } else {
                Kind::Reserved
            };
            region(start, start + 4 * MIB, kind)
        })
        .collect();
    machine.splice(8..9, high);
    let boot = boot(&image, &machine, 0x3000, loaded(span(0xa000_0000, MIB)));
    assert!(boot.map.len() > 300);
    assert_eq!(boot.block[ZEROPAGE_COUNT], 128);
    let node = read_u64(&boot.block, SETUP_DATA) - boot.layout.boot.start;
    let node = node as usize;
    assert_eq!(read_u64(&boot.block, node), 0);
    assert_eq!(read_u32(&boot.block, node + 8), 1);
    assert_eq!(
        read_u32(&boot.block, node + 12) as usize,
        20 * (boot.map.len() - 128)
    );
    let last = boot.map[boot.map.len() - 1];
    let at = node + 16 + 20 * (boot.map.len() - 129);
    assert_eq!(read_u64(&boot.block, at), last.start);
    assert_eq!(
        read_u32(&boot.block, EFI_MEMMAP_SIZE) as usize,
        40 * boot.map.len()
    );
}

#[test]
fn fits_the_acpi_view_of_a_machine_with_many_cpus() {
    let image = kernel();
    // An MADT with 1024 local x2APIC entries, the XSDT, the RSDT, and the RSDP's slot.
    let acpi = 40 + (44 + 1024 * 16) + 7 + (36 + 8 * 32) + 7 + (36 + 4 * 32);
    let boot = boot(&image, &machine(), acpi, loaded(span(0xa000_0000, MIB)));
    let fw = boot.layout.firmware;
    let view = 0x5000;
    assert_eq!(fw.start % 0x1000, 0);
    assert!(fw.end <= 4 * GIB);
    let e820 = zeropage_map(&boot.block);
    assert!(e820.contains(&(fw.start, view, 3)));
    assert_eq!(read_u32(&boot.block, EFI_SYSTAB) as u64, fw.start + view);
}
