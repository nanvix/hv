// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;
use std::collections::BTreeMap;
use std::vec::Vec;

const ADDR: u64 = 0x000f_ffff_ffff_f000;

/// A format for the tests: bit 0 is the present flag, bit 7 marks pages above level 1, bits 51:12
/// are the address, and bits 63:56 the attributes.
struct Toy;

impl Format for Toy {
    type Attrs = u8;

    fn decode(entry: u64, level: u64) -> Entry<u8> {
        if entry & 1 == 0 {
            Entry::Absent
        } else if level == 1 || entry & 0x80 != 0 {
            Entry::Page {
                addr: entry & ADDR,
                attrs: (entry >> 56) as u8,
            }
        } else {
            Entry::Table { addr: entry & ADDR }
        }
    }

    fn encode(e: Entry<u8>, level: u64) -> u64 {
        match e {
            Entry::Absent => 0,
            Entry::Table { addr } => addr | 1,
            Entry::Page { addr, attrs } => {
                addr | 1 | if level > 1 { 0x80 } else { 0 } | (u64::from(attrs) << 56)
            }
        }
    }
}

/// Table frames whose entries start out as garbage.
#[derive(Default)]
struct MapMem {
    frames: BTreeMap<u64, [u64; 512]>,
}

impl TableMem for MapMem {
    fn read(&self, frame: u64, index: u64) -> u64 {
        self.frames[&frame][index as usize]
    }

    fn write(&mut self, frame: u64, index: u64, entry: u64) {
        self.frames.get_mut(&frame).unwrap()[index as usize] = entry;
    }

    fn adopt(&mut self, frame: u64) {
        let fresh = self.frames.insert(frame, [0xdead_beef_dead_beef; 512]);
        assert!(fresh.is_none());
    }

    fn forget(&mut self, frame: u64) {
        assert!(self.frames.remove(&frame).is_some());
    }
}

/// Up to `left` frames from `next` up, after the released ones.
struct Frames {
    next: u64,
    left: usize,
    released: Vec<u64>,
}

impl Frames {
    fn new(base: u64, left: usize) -> Self {
        Frames {
            next: base,
            left,
            released: Vec::new(),
        }
    }
}

impl FrameAlloc for Frames {
    fn alloc(&mut self) -> Option<u64> {
        if let Some(frame) = self.released.pop() {
            return Some(frame);
        }
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        self.next += 0x1000;
        Some(self.next - 0x1000)
    }

    fn release(&mut self, frame: u64) {
        self.released.push(frame);
    }
}

const MAX_PHYS: u64 = 1 << 46;

fn table(frames: usize) -> (PageTable<Toy, MapMem>, Frames) {
    let mut alloc = Frames::new(0x10_0000, frames);
    let t = PageTable::new(MapMem::default(), &mut alloc, 4, 3, MAX_PHYS).unwrap();
    (t, alloc)
}

#[test]
fn a_new_table_maps_nothing() {
    let (t, _) = table(1);
    assert_eq!(t.root(), 0x10_0000);
    assert_eq!((t.max_leaf(), t.max_phys()), (3, MAX_PHYS));
    for va in [0, 0x1000, 0x7fff_ffff_f000, 0xffff_8000_0000_0000, u64::MAX] {
        assert_eq!(t.lookup(va), None);
    }
}

#[test]
fn a_table_needs_a_usable_frame() {
    let mut none = Frames::new(0x10_0000, 0);
    let t = PageTable::<Toy, _>::new(MapMem::default(), &mut none, 4, 3, MAX_PHYS);
    assert_eq!(t.err(), Some(Error::OutOfMemory));
    let mut high = Frames::new(MAX_PHYS, 1);
    let t = PageTable::<Toy, _>::new(MapMem::default(), &mut high, 4, 3, MAX_PHYS);
    assert_eq!(t.err(), Some(Error::OutOfMemory));
    assert_eq!(high.released, [MAX_PHYS]);
}

#[test]
fn lookup_follows_tables_to_pages() {
    let (mut t, mut alloc) = table(3);
    let (pdpt, pd) = (alloc.alloc().unwrap(), alloc.alloc().unwrap());
    for frame in [pdpt, pd] {
        t.mem.adopt(frame);
        for i in 0..512 {
            t.mem.write(frame, i, 0);
        }
    }
    let va = 0xffff_8000_4020_3000;
    t.mem.write(
        t.root,
        index(va, 4),
        Toy::encode(Entry::Table { addr: pdpt }, 4),
    );
    t.mem.write(
        pdpt,
        index(va, 3),
        Toy::encode(Entry::Table { addr: pd }, 3),
    );
    let page = Entry::Page {
        addr: 0x8000_0000,
        attrs: 7,
    };
    t.mem.write(pd, index(va, 2), Toy::encode(page, 2));
    let leaf = Some(Leaf {
        addr: 0x8000_0000,
        level: 2,
        attrs: 7,
    });
    assert_eq!(t.lookup(va), leaf);
    assert_eq!(t.lookup(va + 0x1f_c000), leaf);
    assert_eq!(t.lookup(va - 0x3000), leaf);
    assert_eq!(t.lookup(va + 0x20_0000), None);
    assert_eq!(t.lookup(va - 0x4000_0000), None);
    assert_eq!(t.lookup(va ^ (1 << 39)), None);
}

#[test]
fn index_selects_nine_bits_per_level() {
    let va = 0xffff_8123_4567_8000;
    let expected = [
        (va >> 12) & 0x1ff,
        (va >> 21) & 0x1ff,
        (va >> 30) & 0x1ff,
        (va >> 39) & 0x1ff,
    ];
    for (level, i) in (1..=4).zip(expected) {
        assert_eq!(index(va, level), i);
    }
}

fn leaf(addr: u64, level: u64, attrs: u8) -> Option<Leaf<u8>> {
    Some(Leaf { addr, level, attrs })
}

#[test]
fn map_adds_pages_of_every_size() {
    let (mut t, mut a) = table(5);
    t.map(&mut a, 0x7abc, 1, 0x3_4000, 1).unwrap();
    t.map(&mut a, 0x40_1234, 2, 0x20_0000, 2).unwrap();
    t.map(&mut a, 0xffff_8000_4000_0000, 3, 0x1_0000_0000, 3)
        .unwrap();
    assert_eq!(t.lookup(0x7000), leaf(0x3_4000, 1, 1));
    assert_eq!(t.lookup(0x7fff), leaf(0x3_4000, 1, 1));
    assert_eq!(t.lookup(0x6fff), None);
    assert_eq!(t.lookup(0x8000), None);
    assert_eq!(t.lookup(0x40_0000), leaf(0x20_0000, 2, 2));
    assert_eq!(t.lookup(0x5f_ffff), leaf(0x20_0000, 2, 2));
    assert_eq!(t.lookup(0x60_0000), None);
    assert_eq!(t.lookup(0xffff_8000_7fff_ffff), leaf(0x1_0000_0000, 3, 3));
    assert_eq!(t.lookup(0xffff_8000_8000_0000), None);
    assert_eq!(t.mem.frames.len(), 5);
}

#[test]
fn map_refuses_occupied_places() {
    let (mut t, mut a) = table(4);
    t.map(&mut a, 0x20_3000, 1, 0x5000, 0).unwrap();
    assert_eq!(t.map(&mut a, 0x20_3fff, 1, 0x6000, 0), Err(Error::Occupied));
    assert_eq!(
        t.map(&mut a, 0x20_0000, 2, 0x20_0000, 0),
        Err(Error::Occupied)
    );
    t.map(&mut a, 0x40_0000, 2, 0x40_0000, 0).unwrap();
    assert_eq!(t.map(&mut a, 0x41_0000, 1, 0x7000, 0), Err(Error::Occupied));
    assert_eq!(t.lookup(0x20_3000), leaf(0x5000, 1, 0));
    assert_eq!(t.lookup(0x20_4000), None);
    assert_eq!(t.lookup(0x41_0000), leaf(0x40_0000, 2, 0));
}

#[test]
fn map_fails_without_a_table_and_changes_nothing() {
    let (mut t, mut a) = table(3);
    assert_eq!(t.map(&mut a, 0x1000, 1, 0x1000, 0), Err(Error::OutOfMemory));
    assert_eq!(t.lookup(0x1000), None);
    t.map(&mut a, 0x4000_0000, 3, 0x4000_0000, 5).unwrap();
    assert_eq!(t.lookup(0x7fff_ffff), leaf(0x4000_0000, 3, 5));
}

#[test]
fn map_works_in_the_root() {
    let mut a = Frames::new(0x10_0000, 1);
    let mut t = PageTable::<Toy, _>::new(MapMem::default(), &mut a, 3, 3, MAX_PHYS).unwrap();
    t.map(&mut a, 0x4000_1000, 3, 0x8000_0000, 9).unwrap();
    assert_eq!(t.lookup(0x4000_0000), leaf(0x8000_0000, 3, 9));
    assert_eq!(t.lookup(0x8000_0000), None);
}

#[test]
fn unmap_removes_one_page() {
    let (mut t, mut a) = table(4);
    t.map(&mut a, 0x1000, 1, 0x5000, 0).unwrap();
    t.map(&mut a, 0x2000, 1, 0x6000, 0).unwrap();
    t.map(&mut a, 0x40_0000, 2, 0x20_0000, 0).unwrap();
    t.unmap(0x1fff, 1);
    t.unmap(0x5f_f000, 2);
    assert_eq!(t.lookup(0x1000), None);
    assert_eq!(t.lookup(0x2000), leaf(0x6000, 1, 0));
    assert_eq!(t.lookup(0x40_0000), None);
    t.map(&mut a, 0x1000, 1, 0x7000, 4).unwrap();
    assert_eq!(t.lookup(0x1000), leaf(0x7000, 1, 4));
}

#[test]
fn protect_changes_only_the_attributes() {
    let (mut t, mut a) = table(4);
    t.map(&mut a, 0x20_0000, 2, 0x60_0000, 1).unwrap();
    t.map(&mut a, 0x40_0000, 2, 0x80_0000, 1).unwrap();
    t.protect(0x2f_0000, 2, 6);
    assert_eq!(t.lookup(0x20_0000), leaf(0x60_0000, 2, 6));
    assert_eq!(t.lookup(0x40_0000), leaf(0x80_0000, 2, 1));
}

#[test]
fn split_keeps_every_translation() {
    let (mut t, mut a) = table(5);
    t.map(&mut a, 0x4000_0000, 3, 0xc000_0000, 3).unwrap();
    t.split(&mut a, 0x4123_4567, 3).unwrap();
    assert_eq!(t.lookup(0x4000_0000), leaf(0xc000_0000, 2, 3));
    assert_eq!(t.lookup(0x4123_4567), leaf(0xc120_0000, 2, 3));
    assert_eq!(t.lookup(0x7fff_ffff), leaf(0xffe0_0000, 2, 3));
    t.split(&mut a, 0x4123_4567, 2).unwrap();
    assert_eq!(t.lookup(0x4123_4567), leaf(0xc123_4000, 1, 3));
    assert_eq!(t.lookup(0x4120_0000), leaf(0xc120_0000, 1, 3));
    assert_eq!(t.lookup(0x413f_ffff), leaf(0xc13f_f000, 1, 3));
    t.unmap(0x4123_4000, 1);
    assert_eq!(t.lookup(0x4123_4000), None);
    assert_eq!(t.lookup(0x4123_5000), leaf(0xc123_5000, 1, 3));
    assert_eq!(t.lookup(0x4140_0000), leaf(0xc140_0000, 2, 3));
    assert_eq!(t.lookup(0x8000_0000), None);
}

#[test]
fn split_fails_without_a_table_and_changes_nothing() {
    let (mut t, mut a) = table(2);
    t.map(&mut a, 0x4000_0000, 3, 0xc000_0000, 3).unwrap();
    assert_eq!(t.split(&mut a, 0x4000_0000, 3), Err(Error::OutOfMemory));
    assert_eq!(t.lookup(0x7fff_ffff), leaf(0xc000_0000, 3, 3));
}

#[test]
fn map_table_maps_the_pages_one_level_down() {
    let (mut t, mut a) = table(5);
    t.map_table(&mut a, 0x40_1234, 2, 0x20_0000, 2).unwrap();
    assert_eq!(t.lookup(0x40_0000), leaf(0x20_0000, 1, 2));
    assert_eq!(t.lookup(0x40_1234), leaf(0x20_1000, 1, 2));
    assert_eq!(t.lookup(0x5f_ffff), leaf(0x3f_f000, 1, 2));
    assert_eq!(t.lookup(0x3f_ffff), None);
    assert_eq!(t.lookup(0x60_0000), None);
    t.map_table(&mut a, 0xbfff_ffff, 3, 0x4000_0000, 5).unwrap();
    assert_eq!(t.lookup(0x8000_0000), leaf(0x4000_0000, 2, 5));
    assert_eq!(t.lookup(0xbfff_ffff), leaf(0x7fe0_0000, 2, 5));
    assert_eq!(t.lookup(0x7fff_ffff), None);
    assert_eq!(t.mem.frames.len(), 5);
}

#[test]
fn map_table_refuses_occupied_places() {
    let (mut t, mut a) = table(6);
    t.map(&mut a, 0x20_3000, 1, 0x5000, 0).unwrap();
    t.map(&mut a, 0x4000_0000, 3, 0x4000_0000, 0).unwrap();
    let occupied = Err(Error::Occupied);
    assert_eq!(t.map_table(&mut a, 0x20_0000, 2, 0x40_0000, 0), occupied);
    assert_eq!(t.map_table(&mut a, 0x0, 3, 0x4000_0000, 0), occupied);
    assert_eq!(t.map_table(&mut a, 0x4020_0000, 2, 0x40_0000, 0), occupied);
    assert_eq!(t.lookup(0x20_0000), None);
    assert_eq!(t.lookup(0x20_3000), leaf(0x5000, 1, 0));
    assert_eq!(t.lookup(0x4020_0000), leaf(0x4000_0000, 3, 0));
    assert_eq!(t.mem.frames.len(), 4);
}

#[test]
fn map_table_fails_without_a_table_and_changes_nothing() {
    let (mut t, mut a) = table(3);
    let failed = Err(Error::OutOfMemory);
    assert_eq!(t.map_table(&mut a, 0x40_0000, 2, 0x40_0000, 0), failed);
    assert_eq!(t.lookup(0x40_0000), None);
    t.prune(&mut a, 0x40_0000);
    assert_eq!(t.mem.frames.len(), 1);
    assert_eq!(a.released.len(), 2);
}

#[test]
fn map_range_uses_the_largest_pages_that_fit() {
    let (mut t, mut a) = table(6);
    let (va, pa) = (0x3fdf_e000, 0x1_3fdf_e000);
    let pages = 2 + 0x200 + 0x4_0000 + 0x200 + 3;
    t.map_range(&mut a, va, pa, pages, 4).unwrap();
    assert_eq!(t.lookup(va - 0x1000), None);
    assert_eq!(t.lookup(va), leaf(pa, 1, 4));
    assert_eq!(t.lookup(0x3fdf_f000), leaf(0x1_3fdf_f000, 1, 4));
    assert_eq!(t.lookup(0x3fe0_0000), leaf(0x1_3fe0_0000, 2, 4));
    assert_eq!(t.lookup(0x4000_0000), leaf(0x1_4000_0000, 3, 4));
    assert_eq!(t.lookup(0x7fff_ffff), leaf(0x1_4000_0000, 3, 4));
    assert_eq!(t.lookup(0x8000_0000), leaf(0x1_8000_0000, 2, 4));
    assert_eq!(t.lookup(0x8020_2fff), leaf(0x1_8020_2000, 1, 4));
    assert_eq!(t.lookup(0x8020_3000), None);
    assert_eq!(t.mem.frames.len(), 6);
}

#[test]
fn map_range_follows_the_alignment_of_both_addresses() {
    let (mut t, mut a) = table(4);
    t.map_range(&mut a, 0x4000_0000, 0x20_1000, 0x200, 1)
        .unwrap();
    assert_eq!(t.lookup(0x4000_0000), leaf(0x20_1000, 1, 1));
    assert_eq!(t.lookup(0x401f_f000), leaf(0x40_0000, 1, 1));
    assert_eq!(t.lookup(0x4020_0000), None);
    let mut a = Frames::new(0x10_0000, 4);
    let mut t = PageTable::<Toy, _>::new(MapMem::default(), &mut a, 4, 2, MAX_PHYS).unwrap();
    t.map_range(&mut a, 0x4000_0000, 0x4000_0000, 0x4_0000, 2)
        .unwrap();
    assert_eq!(t.lookup(0x4000_0000), leaf(0x4000_0000, 2, 2));
    assert_eq!(t.lookup(0x7fff_ffff), leaf(0x7fe0_0000, 2, 2));
}

#[test]
fn map_range_uses_smaller_pages_beside_tables() {
    let (mut t, mut a) = table(5);
    t.map(&mut a, 0x4020_0000, 1, 0x1000, 0).unwrap();
    t.unmap(0x4020_0000, 1);
    t.map_range(&mut a, 0x4000_0000, 0x8000_0000, 0x4_0000, 3)
        .unwrap();
    assert_eq!(t.lookup(0x4000_0000), leaf(0x8000_0000, 2, 3));
    assert_eq!(t.lookup(0x4020_0000), leaf(0x8020_0000, 1, 3));
    assert_eq!(t.lookup(0x403f_f000), leaf(0x803f_f000, 1, 3));
    assert_eq!(t.lookup(0x4040_0000), leaf(0x8040_0000, 2, 3));
    assert_eq!(t.lookup(0x7fff_ffff), leaf(0xbfe0_0000, 2, 3));
    assert_eq!(t.mem.frames.len(), 4);
}

#[test]
fn map_range_fails_without_a_table() {
    let (mut t, mut a) = table(3);
    let r = t.map_range(&mut a, 0x3fe0_0000, 0x3fe0_0000, 0x201, 0);
    assert_eq!(r, Err(Error::OutOfMemory));
    assert_eq!(t.lookup(0x3fe0_0000), leaf(0x3fe0_0000, 2, 0));
    assert_eq!(t.lookup(0x4000_0000), None);
}

#[test]
fn remap_fills_the_slot_that_unmap_leaves() {
    let (mut t, mut a) = table(4);
    t.map(&mut a, 0x4000_0000, 2, 0xc000_0000, 3).unwrap();
    t.split(&mut a, 0x4000_0000, 2).unwrap();
    t.unmap(0x4012_3000, 1);
    assert_eq!(t.lookup(0x4012_3000), None);
    let frames = t.mem.frames.len();
    t.remap(0x4012_3fff, 1, 0x7000, 5);
    assert_eq!(t.lookup(0x4012_3000), leaf(0x7000, 1, 5));
    assert_eq!(t.lookup(0x4012_4000), leaf(0xc012_4000, 1, 3));
    assert_eq!(t.mem.frames.len(), frames);
    t.unmap(0x4000_0000, 1);
    t.remap(0x4000_0000, 1, 0xc000_0000, 3);
    assert_eq!(t.lookup(0x4000_0fff), leaf(0xc000_0000, 1, 3));
}

#[test]
fn remap_works_at_every_level_that_holds_pages() {
    let (mut t, mut a) = table(3);
    t.map(&mut a, 0x4000_0000, 3, 0x4000_0000, 1).unwrap();
    t.unmap(0x4000_0000, 3);
    t.remap(0x7fff_ffff, 3, 0x8000_0000, 2);
    assert_eq!(t.lookup(0x4000_0000), leaf(0x8000_0000, 3, 2));
    t.map(&mut a, 0x20_0000, 2, 0x20_0000, 1).unwrap();
    t.unmap(0x20_0000, 2);
    t.remap(0x20_0000, 2, 0x60_0000, 4);
    assert_eq!(t.lookup(0x3f_ffff), leaf(0x60_0000, 2, 4));
    assert_eq!(t.mem.frames.len(), 3);
}

#[test]
fn prune_gives_back_the_tables_that_map_nothing() {
    let (mut t, mut a) = table(4);
    t.prune(&mut a, 0x1000);
    assert_eq!((t.mem.frames.len(), a.released.len()), (1, 0));
    t.map(&mut a, 0x1000, 1, 0x5000, 0).unwrap();
    t.map(&mut a, 0x2000, 1, 0x6000, 0).unwrap();
    t.map(&mut a, 0x4000_0000, 3, 0x4000_0000, 1).unwrap();
    t.unmap(0x1000, 1);
    t.prune(&mut a, 0x1000);
    assert_eq!((t.mem.frames.len(), a.released.len()), (4, 0));
    assert_eq!(t.lookup(0x2000), leaf(0x6000, 1, 0));
    t.unmap(0x2000, 1);
    t.prune(&mut a, 0x2fff);
    assert_eq!((t.mem.frames.len(), a.released.len()), (2, 2));
    assert_eq!(t.lookup(0x4000_0000), leaf(0x4000_0000, 3, 1));
    t.unmap(0x4000_0000, 3);
    t.prune(&mut a, 0x4000_0000);
    assert_eq!((t.mem.frames.len(), a.released.len()), (1, 3));
    assert!(t.mem.frames.contains_key(&t.root()));
}

#[test]
fn prune_undoes_a_failed_map() {
    let (mut t, mut a) = table(3);
    assert_eq!(t.map(&mut a, 0x1000, 1, 0x1000, 0), Err(Error::OutOfMemory));
    assert_eq!(t.mem.frames.len(), 3);
    t.prune(&mut a, 0x1000);
    assert_eq!((t.mem.frames.len(), a.released.len()), (1, 2));
    t.map(&mut a, 0x20_0000, 2, 0x20_0000, 0).unwrap();
    assert_eq!(t.lookup(0x3f_ffff), leaf(0x20_0000, 2, 0));
}

#[test]
fn is_empty_reads_the_root() {
    let (mut t, mut a) = table(4);
    assert!(t.is_empty());
    t.map(&mut a, 0x7fff_ffff_f000, 1, 0x5000, 0).unwrap();
    assert!(!t.is_empty());
    t.unmap(0x7fff_ffff_f000, 1);
    t.prune(&mut a, 0x7fff_ffff_f000);
    assert!(t.is_empty());
    let mut a = Frames::new(0x10_0000, 1);
    let mut t = PageTable::<Toy, _>::new(MapMem::default(), &mut a, 3, 3, MAX_PHYS).unwrap();
    t.map(&mut a, 0x40_0000_0000, 3, 0x4000_0000, 0).unwrap();
    assert!(!t.is_empty());
    t.unmap(0x40_0000_0000, 3);
    assert!(t.is_empty());
}
