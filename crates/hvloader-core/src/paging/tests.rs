use super::*;

const GIB: u64 = 1 << 30;
/// The physical address of the tables.
const BASE: u64 = 0x7f00_0000;
const IMAGE: u64 = 0xffff_ffff_8000_0000;
const IMAGE_PHYS: u64 = 0x1234_5000;

/// Walks the tables like the MMU: `virt`'s physical address, and whether every level allows writes.
fn walk(tables: &[Table], virt: u64) -> Option<(u64, bool)> {
    let mut table = 0;
    let mut writable = true;
    for level in (0..4).rev() {
        let entry = tables[table][index(virt, level)];
        if entry & PRESENT == 0 {
            return None;
        }
        writable &= entry & WRITABLE != 0;
        let address = entry & ADDRESS;
        if level == 0 || entry & LARGE != 0 {
            assert!(level <= 1, "large pages are 2 MiB");
            return Some((address + virt % ENTRY_SPAN[level], writable));
        }
        table = ((address - BASE) / PAGE_SIZE) as usize;
    }
    unreachable!()
}

/// Builds tables that identity-map `[0, identity_end)` and map the image's segments.
fn build(identity_end: u64, segments: &[(Range<u64>, bool)]) -> Vec<Table> {
    let start = segments.first().map_or(IMAGE, |first| first.0.start);
    let end = segments.last().map_or(IMAGE, |last| last.0.end);
    let mut tables = vec![[0; 512]; table_count(identity_end, start..end)];
    let mut builder = Builder::new(&mut tables, BASE);
    builder.identity_map(identity_end);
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

#[test]
fn identity_maps_with_large_pages() {
    let end = 4 * GIB + LARGE_PAGE_SIZE;
    let cases = [
        (0, Some((0, true))),
        (0x9_f123, Some((0x9_f123, true))),
        (0xfee0_0000, Some((0xfee0_0000, true))),
        (end - 1, Some((end - 1, true))),
        (end, None),
        (IMAGE, None),
    ];
    check(&build(end, &[]), &cases);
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
    check(&build(4 * GIB, &[(text, false), (data, true)]), &cases);
}

#[test]
fn maps_images_across_table_boundaries() {
    // Two pages on either side of a 1 GiB boundary: they need two page directories and two page
    // tables.
    let virt = IMAGE + GIB - PAGE_SIZE..IMAGE + GIB + PAGE_SIZE;
    let tables = build(2 * LARGE_PAGE_SIZE, &[(virt.clone(), true)]);
    assert_eq!(tables.len(), 1 + (1 + 1) + (1 + 2 + 2));
    let cases = [
        (virt.start, Some((IMAGE_PHYS, true))),
        (virt.end - 1, Some((IMAGE_PHYS + 0x1fff, true))),
    ];
    check(&tables, &cases);
}

#[test]
fn counts_tables() {
    assert_eq!(table_count(0, 0..0), 1);
    let image = IMAGE..IMAGE + 0x5000;
    assert_eq!(table_count(4 * GIB, image), 1 + (1 + 4) + (1 + 1 + 1));
    assert_eq!(table_count(LOWER_HALF_END, 0..0), 1 + 256 + 256 * 512);
}
