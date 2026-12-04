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
fn check_wants_no_writable_alias_of_code() {
    let alias = Segment {
        virt: 0xffff_ffff_9000_0000,
        phys: TEXT.phys + 0x1000,
        ..DATA
    }
    .with_pages(1);
    assert!(!segments_ok(&[TEXT, alias]));
    assert!(!segments_ok(&[alias, TEXT]));
    let constants = Segment {
        access: Access::Read,
        ..alias
    };
    assert!(segments_ok(&[TEXT, constants]));
    assert!(!ranges_ok(&[range(0x9000, TEXT.phys + 0x1000)]));
    assert!(!ranges_ok(&[range(0, 0x9000)]));
    assert!(ranges_ok(&[range(RODATA.phys, DATA.phys + 0x1000)]));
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

extern crate std;
use crate::mem::{Bump, DirectMem};
use std::alloc::{self, Layout as Buffer};

/// Frames for tables: a heap buffer that stands for the physical frames from `BASE` on.
struct Arena {
    buffer: *mut u8,
    frames: u64,
}

const BASE: u64 = 0x10_0000_0000;

impl Arena {
    fn new(frames: u64) -> Arena {
        // SAFETY: the buffer has at least one frame.
        let buffer = unsafe { alloc::alloc_zeroed(Arena::layout(frames)) };
        assert!(!buffer.is_null());
        Arena { buffer, frames }
    }

    fn layout(frames: u64) -> Buffer {
        Buffer::from_size_align((frames.max(1) * 0x1000) as usize, 0x1000).unwrap()
    }

    fn build(&self, segments: &[Segment], direct: &[Range], caps: Caps) -> Built {
        let mut bump = Bump::new(BASE, self.frames).unwrap();
        // SAFETY: `bump` hands out only frames of the buffer, which the tables alone use.
        let mem = unsafe { DirectMem::new((self.buffer as u64).wrapping_sub(BASE)) };
        let layout = Layout { segments, direct };
        build(&layout, caps, mem, &mut bump).map(|table| (table, self.frames - bump.left()))
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        // SAFETY: `new` allocated the buffer with this layout.
        unsafe { alloc::dealloc(self.buffer, Arena::layout(self.frames)) };
    }
}

/// The tables, and the number of frames that they took.
type Built = Result<(PageTable<X64, DirectMem>, u64), Error>;

/// Where `table` translates `va` to, with what, and the level of the page.
fn translate(table: &PageTable<X64, DirectMem>, va: u64) -> Option<(u64, Attrs, u64)> {
    let leaf = table.lookup(va)?;
    let size = 1 << (12 + 9 * (leaf.level - 1));
    Some((leaf.addr + va % size, leaf.attrs, leaf.level))
}

const fn rights(access: Access, pat: u8, global: bool) -> Attrs {
    Attrs {
        writable: matches!(access, Access::ReadWrite),
        user: false,
        no_execute: !matches!(access, Access::ReadExecute),
        global,
        pat,
    }
}

const WB_RW: Attrs = rights(Access::ReadWrite, 0, false);

fn uncached(range: Range) -> Range {
    let cache = Cache::Uncacheable;
    Range { cache, ..range }
}

/// The RAM of `ram`, a framebuffer, and RAM above 4 GiB, for 1 GiB pages.
fn direct_map() -> [Range; 5] {
    let [a, b, c] = ram();
    let framebuffer = uncached(range(0xfd00_0000, 0xfd30_0000));
    [a, b, c, framebuffer, range(0x1_0000_0000, 0x2_0000_0000)]
}

#[test]
fn build_maps_each_segment_with_its_rights() {
    let arena = Arena::new(32);
    let (table, _) = arena.build(&IMAGE, &direct_map(), CAPS).unwrap();
    let code = rights(Access::ReadExecute, 0, true);
    assert_eq!(translate(&table, TEXT.virt), Some((TEXT.phys, code, 1)));
    let last = TEXT.virt + 0xf123;
    assert_eq!(translate(&table, last), Some((TEXT.phys + 0xf123, code, 1)));
    let constants = rights(Access::Read, 0, true);
    assert_eq!(
        translate(&table, RODATA.virt + 0x7fff),
        Some((0x21_7fff, constants, 1))
    );
    let guard = RODATA.virt + 0x8000;
    assert_eq!(translate(&table, guard), None);
    let data = rights(Access::ReadWrite, 0, true);
    assert_eq!(translate(&table, DATA.virt), Some((DATA.phys, data, 1)));
    assert_eq!(translate(&table, DATA.virt + 0x2_0000), None);
    assert_eq!(translate(&table, 0x8000), Some((0x8000, code, 1)));
    assert_eq!(translate(&table, 0x7000), None);
}

#[test]
fn build_maps_the_direct_map_with_the_largest_pages() {
    let arena = Arena::new(32);
    let (table, _) = arena.build(&IMAGE, &direct_map(), CAPS).unwrap();
    assert_eq!(translate(&table, direct(0x1000)), Some((0x1000, WB_RW, 1)));
    for hole in [0x8000, 0x20_0000, 0x23_f000, 0x4000_0000, 0x2_0000_0000] {
        assert_eq!(translate(&table, direct(hole)), None);
    }
    assert_eq!(
        translate(&table, direct(0x3fff_f000)),
        Some((0x3fff_f000, WB_RW, 2))
    );
    let framebuffer = rights(Access::ReadWrite, 3, false);
    assert_eq!(
        translate(&table, direct(0xfd2f_f000)),
        Some((0xfd2f_f000, framebuffer, 1))
    );
    assert_eq!(
        translate(&table, direct(0x1_4000_1234)),
        Some((0x1_4000_1234, WB_RW, 3))
    );
    let caps = Caps {
        page_1g: false,
        ..CAPS
    };
    let arena = Arena::new(32);
    let (table, _) = arena.build(&IMAGE, &direct_map(), caps).unwrap();
    assert_eq!(
        translate(&table, direct(0x1_4000_1234)),
        Some((0x1_4000_1234, WB_RW, 2))
    );
}

#[test]
fn build_checks_the_layout_and_needs_frames() {
    let arena = Arena::new(32);
    let overlap = [TEXT, TEXT];
    assert_eq!(
        arena.build(&overlap, &[], CAPS).err(),
        Some(Error::InvalidLayout)
    );
    for frames in [0, 1, 3] {
        let arena = Arena::new(frames);
        assert_eq!(
            arena.build(&IMAGE, &[], CAPS).err(),
            Some(Error::OutOfMemory)
        );
    }
}

/// Builds the layout with as many frames as `frames_needed` says, and checks the first and last
/// address of each segment and range. Returns that number.
fn build_with_frames_needed(segments: &[Segment], direct: &[Range], caps: Caps) -> u64 {
    let needed = frames_needed(&Layout { segments, direct }, caps).unwrap();
    let arena = Arena::new(needed);
    let (table, used) = arena.build(segments, direct, caps).unwrap();
    let pa = |va| translate(&table, va).map(|(pa, ..)| pa);
    for s in segments {
        let last = s.pages * 0x1000 - 1;
        assert_eq!(pa(s.virt), Some(s.phys));
        assert_eq!(pa(s.virt + last), Some(s.phys + last));
    }
    for r in direct {
        let last = r.phys + r.pages * 0x1000 - 1;
        assert_eq!(pa(super::direct(r.phys)), Some(r.phys));
        assert_eq!(pa(super::direct(last)), Some(last));
    }
    assert!(used <= needed);
    needed
}

#[test]
fn frames_needed_covers_hvs_layout() {
    assert!(build_with_frames_needed(&IMAGE, &direct_map(), CAPS) <= 32);
    let caps = Caps {
        page_1g: false,
        ..CAPS
    };
    build_with_frames_needed(&IMAGE, &direct_map(), caps);
    let overlap = Layout {
        segments: &[TEXT, TEXT],
        direct: &[],
    };
    assert_eq!(frames_needed(&overlap, CAPS), None);
}

/// xorshift64*: pseudo-random numbers, the same in every run.
struct Random(u64);

/// Where random layouts put the frames of executable segments: above the other segments' frames
/// and the direct map's ranges.
const CODE: u64 = 0x40_0000_0000;

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
    }

    /// 4 KiB, 2 MiB, or 1 GiB.
    fn alignment(&mut self) -> u64 {
        [0x1000, 0x20_0000, 0x4000_0000][self.below(3) as usize]
    }
}

/// Segments in 8 GiB slots above the direct map, and sorted ranges, at random alignments; some
/// of the time, a segment's addresses share an offset into larger pages. The frames of executable
/// segments lie above everything writable, in 8 GiB slots from [`CODE`].
fn random_layout(random: &mut Random) -> (std::vec::Vec<Segment>, std::vec::Vec<Range>) {
    let segments = (0..random.below(6))
        .map(|slot| {
            let (align, shared) = (random.alignment(), random.below(512) * 0x1000);
            let virt = DIRECT_END + slot * 0x2_0000_0000 + random.below(4) * align + shared;
            let access = [Access::ReadExecute, Access::Read, Access::ReadWrite][slot as usize % 3];
            let phys = match access {
                Access::ReadExecute => {
                    CODE + slot * 0x2_0000_0000 + random.below(4) * align + shared
                }
                _ => random.below(0x40_0000_0000 / align) * align + shared,
            };
            segment(virt, phys, 1 + random.below(0x8000), access)
        })
        .collect();
    let mut next = 0;
    let direct = (0..random.below(6))
        .map(|_| {
            let align = random.alignment();
            let phys = (next + random.below(4) * align).next_multiple_of(align);
            let phys = phys + random.below(512) * 0x1000;
            let pages = 1 + random.below(0x8_0000);
            next = phys + pages * 0x1000;
            Range {
                phys,
                pages,
                cache: Cache::WriteBack,
            }
        })
        .collect();
    (segments, direct)
}

#[test]
fn frames_needed_covers_random_layouts() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    for _ in 0..40 {
        let (segments, direct) = random_layout(&mut random);
        let page_1g = random.below(2) == 0;
        build_with_frames_needed(&segments, &direct, Caps { page_1g, ..CAPS });
    }
}

/// The memory type in entry `i` of PAT value `pat`.
fn pat_entry(pat: u64, i: u8) -> u64 {
    (pat >> (8 * i)) & 0xff
}

#[test]
fn hv_maps_only_through_pat_entries_with_their_power_up_types() {
    const POWER_UP: u64 = 0x0007_0406_0007_0406;
    for access in [Access::ReadExecute, Access::Read, Access::ReadWrite] {
        for (cache, memtype) in [(Cache::WriteBack, 6), (Cache::Uncacheable, 0)] {
            for global in [false, true] {
                let pat = attrs(access, cache, global).pat;
                assert!(pat == 0 || pat == 3);
                assert_eq!(pat_entry(PAT, pat), memtype);
                assert_eq!(pat_entry(PAT, pat), pat_entry(POWER_UP, pat));
            }
        }
    }
}
