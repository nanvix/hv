use hv_boot::map::FirmwareKind;

use super::*;

const MIB: u64 = 1 << 20;
const GIB: u64 = 1 << 30;
const TIB: u64 = 1 << 40;
/// The physical address of the tables.
const BASE: u64 = 0x7f00_0000;
const IMAGE: u64 = 0xffff_ffff_8000_0000;
const IMAGE_PHYS: u64 = 0x1234_5000;

const RESERVED: Kind = Kind::Firmware(FirmwareKind::Reserved);
const MMIO: Kind = Kind::Firmware(FirmwareKind::Mmio);

/// The entry that maps `virt`, as the MMU finds it, with its level, and whether every level allows
/// writes.
fn leaf(tables: &[Table], virt: u64) -> Option<(u64, usize, bool)> {
    let mut table = 0;
    let mut writable = true;
    for level in (0..4).rev() {
        let entry = tables[table][index(virt, level)];
        if entry & PRESENT == 0 {
            return None;
        }
        writable &= entry & WRITABLE != 0;
        if level == 0 || entry & LARGE != 0 {
            assert!(level <= 2, "large pages are 2 MiB or 1 GiB");
            return Some((entry, level, writable));
        }
        table = (((entry & ADDRESS) - BASE) / PAGE_SIZE) as usize;
    }
    unreachable!()
}

/// `virt`'s physical address, and whether every level allows writes.
fn walk(tables: &[Table], virt: u64) -> Option<(u64, bool)> {
    let (entry, level, writable) = leaf(tables, virt)?;
    Some(((entry & ADDRESS) + virt % ENTRY_SPAN[level], writable))
}

/// The identity map with RAM up to `memory_end`, and nothing past it.
fn ram(memory_end: u64) -> Identity {
    Identity::new([(Kind::Ram, 0..memory_end)], 0..0, true).unwrap()
}

/// Builds tables that map what `identity` says and the image's segments.
fn build(identity: &Identity, segments: &[(Range<u64>, bool)]) -> Vec<Table> {
    let start = segments.first().map_or(IMAGE, |first| first.0.start);
    let end = segments.last().map_or(IMAGE, |last| last.0.end);
    let mut tables = vec![[0; 512]; table_count(identity, start..end)];
    let mut builder = Builder::new(&mut tables, BASE);
    builder.identity_map(identity);
    for (virt, writable) in segments {
        let phys = IMAGE_PHYS + (virt.start - start);
        builder.map_pages(virt.clone(), phys, *writable);
    }
    tables
}

fn check(tables: &[Table], cases: &[(u64, Option<(u64, bool)>)]) {
    for &(virt, expected) in cases {
        assert_eq!(walk(tables, virt), expected, "{virt:#x}");
    }
}

/// Checks that `tables` identity-map each address of `cases` with a page of its level, through PAT
/// entry 3 if that's a 1 GiB page, and else through entry 0.
fn check_pages(tables: &[Table], cases: &[(u64, usize)]) {
    for &(address, level) in cases {
        assert_eq!(walk(tables, address), Some((address, true)));
        let (entry, found, _) = leaf(tables, address).unwrap();
        // PWT, PCD, and a large page's PAT bit, from the entry's lowest index bit up.
        let pat = entry >> 3 & 3 | (entry >> 12 & 1) << 2;
        let expected = if level == 2 { 3 } else { 0 };
        assert_eq!((found, pat), (level, expected), "{address:#x}");
    }
}

#[test]
fn identity_maps_with_large_pages() {
    // The map's end is a multiple of 2 MiB, wherever the memory ends.
    let identity = ram(4 * GIB + PAGE_SIZE);
    let end = 4 * GIB + 2 * MIB;
    assert_eq!(identity.end(), end);
    let cases = [
        (0, Some((0, true))),
        (0x9_f123, Some((0x9_f123, true))),
        (0xfee0_0000, Some((0xfee0_0000, true))),
        (end - 1, Some((end - 1, true))),
        (end, None),
        (IMAGE, None),
    ];
    check(&build(&identity, &[]), &cases);
}

#[test]
fn maps_each_gigabyte_past_the_memory_with_one_uncached_page() {
    // An EPYC 9554's map: RAM up to 513 GiB, and 64 MiB of MMIO just below 64 TiB.
    let (ram_end, mmio) = (0x80_4d9c_0000, 0x3ffc_0000_0000);
    let ranges = [
        (Kind::Ram, 4 * GIB..ram_end),
        (RESERVED, ram_end..0x80_5000_0000),
        (MMIO, mmio..mmio + 64 * MIB),
    ];
    let identity = Identity::new(ranges.clone(), 0..0, true).unwrap();
    assert_eq!(identity.end(), mmio + 64 * MIB);
    let tables = build(&identity, &[]);
    // Page directories for the RAM's 514 gigabytes, and for the last one, which the map ends within.
    assert_eq!(tables.len(), 1 + 128 + (514 + 1));
    let cases = [
        (0, 1),
        (0xfee0_0000, 1),
        (ram_end - 1, 1),
        (514 * GIB - 1, 1),
        (514 * GIB, 2),
        (mmio - 1, 2),
        (mmio, 1),
    ];
    check_pages(&tables, &cases);
    check(&tables, &[(identity.end(), None)]);
    // A processor without 1 GiB pages takes 2 MiB pages for all of it.
    let identity = Identity::new(ranges, 0..0, false).unwrap();
    assert_eq!(table_count(&identity, 0..0), 1 + 128 + 65_521);
}

#[test]
fn keeps_2_mib_pages_below_4_gib_wherever_the_memory_ends() {
    let ranges = [(Kind::Ram, 0..2 * GIB), (MMIO, 5 * GIB..6 * GIB)];
    let tables = build(&Identity::new(ranges, 0..0, true).unwrap(), &[]);
    let cases = [
        (2 * GIB, 1),
        (4 * GIB - 1, 1),
        (4 * GIB, 2),
        (6 * GIB - 1, 2),
    ];
    check_pages(&tables, &cases);
}

#[test]
fn keeps_the_type_that_the_mtrrs_give_a_framebuffer_past_the_memory() {
    // 9 MiB that cross into the next gigabyte.
    let framebuffer = 257 * GIB - MIB..257 * GIB + 8 * MIB;
    let ranges = [(Kind::Ram, 0..16 * GIB), (MMIO, 512 * GIB..513 * GIB)];
    let tables = build(&Identity::new(ranges, framebuffer, true).unwrap(), &[]);
    let cases = [
        (16 * GIB - 1, 1),
        (16 * GIB, 2),
        (256 * GIB - 1, 2),
        (256 * GIB, 1),
        (257 * GIB, 1),
        (258 * GIB, 2),
        (513 * GIB - 1, 2),
    ];
    check_pages(&tables, &cases);
    // The map reaches a framebuffer past everything else too.
    let framebuffer = 256 * GIB..256 * GIB + 8 * MIB;
    let identity = Identity::new([(Kind::Ram, 0..16 * GIB)], framebuffer, true).unwrap();
    assert_eq!(identity.end(), 256 * GIB + 8 * MIB);
    check_pages(
        &build(&identity, &[]),
        &[(256 * GIB - 1, 2), (256 * GIB, 1)],
    );
}

#[test]
fn stops_at_128_tib_and_refuses_memory_past_it() {
    let past = 128 * TIB..128 * TIB + GIB;
    let listed = |kind, range| Identity::new([(kind, range)], 0..0, true);
    for kind in [RESERVED, MMIO, Kind::Firmware(FirmwareKind::Unusable)] {
        assert_eq!(listed(kind, past.clone()).unwrap().end(), 4 * GIB);
        let crossing = 127 * TIB..129 * TIB;
        assert_eq!(listed(kind, crossing).unwrap().end(), 128 * TIB);
    }
    for kind in [
        Kind::Ram,
        Kind::Firmware(FirmwareKind::AcpiReclaim),
        Kind::Firmware(FirmwareKind::AcpiNvs),
        Kind::Firmware(FirmwareKind::Persistent),
        Kind::Firmware(FirmwareKind::SoftReserved),
    ] {
        assert_eq!(
            listed(kind, past.clone()).unwrap_err().to_string(),
            "memory at 0x800000000000..0x800040000000 ends above 128 TiB"
        );
        assert_eq!(listed(kind, 0..128 * TIB).unwrap().end(), 128 * TIB);
    }
    assert_eq!(
        Identity::new([], past, true).unwrap_err().to_string(),
        "the framebuffer at 0x800000000000..0x800040000000 ends above 128 TiB"
    );
}

#[test]
fn maps_the_image_with_its_permissions() {
    let text = IMAGE..IMAGE + 0x2000;
    let data = IMAGE + 0x3000..IMAGE + 0x5000;
    let cases = [
        (IMAGE + 0x10, Some((IMAGE_PHYS + 0x10, false))),
        (IMAGE + 0x1fff, Some((IMAGE_PHYS + 0x1fff, false))),
        (IMAGE + 0x2000, None),
        (IMAGE + 0x4008, Some((IMAGE_PHYS + 0x4008, true))),
        (IMAGE + 0x5000, None),
        (0x1234, Some((0x1234, true))),
    ];
    check(
        &build(&ram(4 * GIB), &[(text, false), (data, true)]),
        &cases,
    );
}

#[test]
fn maps_images_across_table_boundaries() {
    // Two pages on either side of a 1 GiB boundary: they need two page directories and two page
    // tables.
    let virt = IMAGE + GIB - PAGE_SIZE..IMAGE + GIB + PAGE_SIZE;
    let tables = build(&ram(4 * GIB), &[(virt.clone(), true)]);
    assert_eq!(tables.len(), 1 + (1 + 4) + (1 + 2 + 2));
    let cases = [
        (virt.start, Some((IMAGE_PHYS, true))),
        (virt.end - 1, Some((IMAGE_PHYS + 0x1fff, true))),
    ];
    check(&tables, &cases);
}

#[test]
fn counts_tables() {
    let image = IMAGE..IMAGE + 0x5000;
    assert_eq!(table_count(&ram(4 * GIB), image), 1 + (1 + 4) + (1 + 1 + 1));
    let count = table_count(&ram(LOWER_HALF_END), 0..0);
    assert_eq!(count, 1 + 256 + 256 * 512);
}
