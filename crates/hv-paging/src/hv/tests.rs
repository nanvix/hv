// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const fn segment(virt: u64, phys: u64, pages: u64, access: Access) -> Segment {
    Segment {
        virt,
        phys,
        pages,
        access,
        cache: Cache::WriteBack,
        global: true,
    }
}

impl Segment {
    fn with_pages(self, pages: u64) -> Segment {
        Segment { pages, ..self }
    }
}

const TEXT: Segment = segment(0xffff_ffff_8000_0000, 0x20_0000, 16, Access::ReadExecute);
const RODATA: Segment = segment(0xffff_ffff_8001_0000, 0x21_0000, 8, Access::Read);
/// After a guard page.
const DATA: Segment = segment(0xffff_ffff_8001_9000, 0x21_9000, 32, Access::ReadWrite);
const TRAMPOLINE: Segment = segment(0x8000, 0x8000, 1, Access::ReadExecute);
const IMAGE: [Segment; 4] = [TEXT, RODATA, DATA, TRAMPOLINE];

const CAPS: Caps = Caps {
    page_1g: true,
    maxphyaddr: 39,
};

fn range(phys: u64, end: u64) -> Range {
    let pages = (end - phys) / 0x1000;
    let cache = Cache::WriteBack;
    Range { phys, pages, cache }
}

/// RAM without the trampoline's frame and the image's.
fn ram() -> [Range; 3] {
    [
        range(0, 0x8000),
        range(0x9000, 0x20_0000),
        range(0x24_0000, 0x4000_0000),
    ]
}

fn ok(segments: &[Segment], direct: &[Range], caps: Caps) -> bool {
    check(&Layout { segments, direct }, caps)
}

fn segments_ok(segments: &[Segment]) -> bool {
    ok(segments, &ram(), CAPS)
}

fn ranges_ok(direct: &[Range]) -> bool {
    ok(&IMAGE, direct, CAPS)
}

#[test]
fn check_accepts_hvs_layout() {
    assert!(segments_ok(&IMAGE));
    assert!(segments_ok(&[TRAMPOLINE, DATA, TEXT]));
    assert!(ok(&[], &[], CAPS));
    let top = Segment {
        virt: 0xffff_ffff_ffff_f000,
        pages: 1,
        ..DATA
    };
    assert!(segments_ok(&[TEXT, top]));
}

#[test]
fn check_wants_aligned_segments_with_pages() {
    let virt = TEXT.virt + 0x800;
    let phys = TEXT.phys + 0x800;
    for bad in [
        Segment { virt, ..TEXT },
        Segment { phys, ..TEXT },
        Segment { pages: 0, ..TEXT },
    ] {
        assert!(!segments_ok(&[bad]));
    }
}

#[test]
fn check_wants_segments_in_one_half_outside_the_direct_map() {
    for virt in [
        0x0000_8000_0000_0000,
        0x7fff_ffff_f000,
        0xffff_7fff_ffff_f000,
        DIRECT_BASE,
        DIRECT_END - 0x1000,
        0xffff_ffff_ffff_f000,
    ] {
        assert!(!segments_ok(
            &[Segment { virt, ..TRAMPOLINE }.with_pages(2)]
        ));
    }
    assert!(segments_ok(&[Segment {
        virt: DIRECT_END,
        ..DATA
    }]));
    assert!(segments_ok(&[Segment {
        virt: 0x7fff_ffff_e000,
        ..DATA
    }
    .with_pages(2)]));
}

#[test]
fn check_wants_frames_below_maxphyaddr() {
    let last = Segment {
        phys: (1 << 39) - 0x1000,
        ..DATA
    };
    assert!(segments_ok(&[last.with_pages(1)]));
    assert!(!segments_ok(&[last.with_pages(2)]));
    assert!(!ranges_ok(&[range(0x4000_0000, (1 << 39) + 0x1000)]));
    for maxphyaddr in [12, 53] {
        assert!(!ok(&[], &[], Caps { maxphyaddr, ..CAPS }));
    }
}

#[test]
fn check_wants_disjoint_segments() {
    let overlap = Segment {
        virt: RODATA.virt + 0x1000,
        ..DATA
    };
    assert!(!segments_ok(&[TEXT, RODATA, overlap]));
    assert!(!segments_ok(&[overlap, TEXT, RODATA]));
    assert!(!segments_ok(&[TEXT, TEXT]));
}

#[test]
fn check_wants_sorted_disjoint_ranges_in_the_direct_map() {
    let [a, b, c] = ram();
    assert!(!ranges_ok(&[a, c, b]));
    assert!(!ranges_ok(&[a, range(0x7000, 0x8000)]));
    assert!(ranges_ok(&[a, range(0x9000, 0xa000)]));
    assert!(!ranges_ok(&[Range { pages: 0, ..a }]));
    assert!(!ranges_ok(&[Range { phys: 0x800, ..a }]));
    let caps = Caps {
        maxphyaddr: 52,
        ..CAPS
    };
    let window = DIRECT_END - DIRECT_BASE;
    assert!(ok(&[], &[range(window - 0x1000, window)], caps));
    assert!(!ok(&[], &[range(window - 0x1000, window + 0x1000)], caps));
}

#[test]
fn direct_offsets_physical_addresses() {
    assert_eq!(direct(0), DIRECT_BASE);
    assert_eq!(direct(0x1234_5000), 0xffff_8000_1234_5000);
}
