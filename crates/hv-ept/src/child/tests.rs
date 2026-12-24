// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;
use crate::tests::Observe;
use hv_paging::format::Format;
use hv_paging::mem::{DirectLoad, DirectMem};
use std::alloc::{self, Layout};
use std::boxed::Box;
use std::cell::{Cell, RefCell};
use std::vec::Vec;

const MAXPHYADDR: u64 = 39;

const R: Rights = Rights {
    read: true,
    write: false,
    execute: false,
};
const RW: Rights = Rights {
    read: true,
    write: true,
    execute: false,
};
const RWX: Rights = Rights {
    read: true,
    write: true,
    execute: true,
};

/// The guest frame whose walk leaves the root at its second entry.
const FAR: u64 = 1 << 27;

/// A pool of frames for tables, which hands them out and takes them back: a heap buffer that
/// stands for the physical frames from `BASE` on.
struct Pool {
    buffer: *mut u8,
    frames: u64,
    free: Vec<u64>,
}

const BASE: u64 = 0x10_0000_0000;

impl Pool {
    fn new(frames: u64) -> Pool {
        // SAFETY: the buffer has at least one frame.
        let buffer = unsafe { alloc::alloc_zeroed(Pool::layout(frames)) };
        assert!(!buffer.is_null());
        let free = (0..frames).rev().map(|k| BASE + k * 0x1000).collect();
        Pool {
            buffer,
            frames,
            free,
        }
    }

    fn layout(frames: u64) -> Layout {
        Layout::from_size_align((frames.max(1) * 0x1000) as usize, 0x1000).unwrap()
    }

    fn child<F: Nested>(&mut self, guest_pat: bool) -> Result<Child<F, DirectMem>, NoMemory> {
        self.child_with(guest_pat, true)
    }

    /// A child whose large pages are tables of 4 KiB leaves, as on processors without
    /// PSCHANGE_MC_NO.
    fn child_without_large_leaves<F: Nested>(&mut self) -> Result<Child<F, DirectMem>, NoMemory> {
        self.child_with(true, false)
    }

    fn child_with<F: Nested>(
        &mut self,
        guest_pat: bool,
        large_leaves: bool,
    ) -> Result<Child<F, DirectMem>, NoMemory> {
        // SAFETY: the pool hands out only the buffer's frames, which the tables alone use.
        let mem = unsafe { DirectMem::new((self.buffer as u64).wrapping_sub(BASE)) };
        Child::new(mem, self, MAXPHYADDR, guest_pat, large_leaves)
    }

    /// Loads through the mapping of the children's tables.
    fn loads(&self) -> DirectLoad {
        // SAFETY: the memory adopts no frame, and the tests walk only the tables of children whose
        // frames come from the buffer.
        unsafe { DirectMem::new((self.buffer as u64).wrapping_sub(BASE)).loads() }
    }

    /// Stores `entry` as entry `index` of the table at `frame`, one of the pool's frames: an entry
    /// that hv never writes, for a walk to find.
    fn store(&self, frame: u64, index: u64, entry: u64) {
        assert!(frame >= BASE && frame.is_multiple_of(0x1000) && index < 512);
        let offset = frame - BASE + index * 8;
        assert!(offset < self.frames * 0x1000);
        // SAFETY: the entry lies in the buffer, 8-byte aligned, since the buffer is page-aligned.
        unsafe { self.buffer.add(offset as usize).cast::<u64>().write(entry) };
    }

    /// The number of frames that tables hold.
    fn used(&self) -> usize {
        self.frames as usize - self.free.len()
    }
}

impl FrameAlloc for Pool {
    fn alloc(&mut self) -> Option<u64> {
        self.free.pop()
    }

    fn release(&mut self, frame: u64) {
        self.free.push(frame);
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        // SAFETY: `new` allocated the buffer with this layout.
        unsafe { alloc::dealloc(self.buffer, Pool::layout(self.frames)) };
    }
}

/// Defines the tests of this file on the nested format `$format`.
macro_rules! cases {
    ($format:ty) => {
        crate::tests::instances!(
            $format;
            a_new_address_space_maps_nothing,
            an_address_space_needs_a_root_table,
            map_translates_guest_frames_with_their_rights,
            the_childs_pat_applies_only_if_the_processor_self_snoops,
            unmap_gives_back_the_tables_that_empty,
            map_without_memory_changes_nothing,
            protect_changes_only_the_rights,
            a_large_page_maps_512_frames_with_one_leaf,
            without_large_leaves_a_large_page_is_a_table_of_4k_leaves,
            without_large_leaves_unmap_large_gives_back_the_table,
            without_large_leaves_protect_large_changes_every_leaf,
            without_large_leaves_map_large_needs_one_more_table,
            contiguous_4k_pages_are_not_a_large_page,
            unmap_large_removes_the_whole_page_and_its_tables,
            protect_large_changes_only_the_rights,
            map_large_without_memory_changes_nothing,
            maps_any_says_whether_a_large_pages_frames_are_mapped,
            fault_says_what_the_tables_make_of_an_access,
            fault_walks_both_forms_of_a_large_page,
            a_map_after_the_walks_last_load_leaves_the_page_unmapped,
            an_unmap_after_the_walks_last_load_leaves_the_access_allowed,
            an_unmap_that_prunes_the_walks_table_leaves_the_page_unmapped,
            lookup_finds_the_address_and_the_attributes,
            lookup_walks_both_forms_of_a_large_page,
        );
    };
}

/// The tests on EPT.
mod ept {
    cases!(hv_paging::ept::Ept);
}

/// The tests on NPT.
mod npt {
    cases!(hv_paging::npt::Npt);
}

fn a_new_address_space_maps_nothing<F: Observe>() {
    let mut pool = Pool::new(1);
    let ept = pool.child::<F>(true).unwrap();
    assert_eq!((ept.root(), pool.used()), (BASE, 1));
    assert!(ept.is_empty());
    for gfn in [0, 1, MAX_GFN - 1, MAX_GFN, u64::MAX] {
        assert_eq!(ept.lookup(gfn), None);
    }
    ept.destroy(&mut pool);
    assert_eq!(pool.used(), 0);
}

fn an_address_space_needs_a_root_table<F: Observe>() {
    let mut pool = Pool::new(0);
    assert_eq!(pool.child::<F>(true).err(), Some(NoMemory));
}

fn map_translates_guest_frames_with_their_rights<F: Observe>() {
    let mut pool = Pool::new(7);
    let mut ept = pool.child::<F>(true).unwrap();
    ept.map(&mut pool, 0, 0x1234, RW).unwrap();
    ept.map(&mut pool, 1, 0x5678, R).unwrap();
    ept.map(&mut pool, MAX_GFN - 1, 9, RWX).unwrap();
    assert_eq!(pool.used(), 7);
    assert_eq!(ept.lookup(0), Some((0x1234, RW)));
    assert_eq!(ept.lookup(1), Some((0x5678, R)));
    assert_eq!(ept.lookup(2), None);
    assert_eq!(ept.lookup(MAX_GFN - 1), Some((9, RWX)));
    assert!(!ept.is_empty());
}

fn the_childs_pat_applies_only_if_the_processor_self_snoops<F: Observe>() {
    // A format that can't override the child's PAT always applies it.
    let pats: &[bool] = if F::OVERRIDES_PAT {
        &[true, false]
    } else {
        &[true]
    };
    for &guest_pat in pats {
        let mut pool = Pool::new(4);
        let mut ept = pool.child::<F>(guest_pat).unwrap();
        ept.map(&mut pool, 3, 0x42, RW).unwrap();
        let leaf = ept.table.lookup(0x3fff).unwrap();
        assert_eq!((leaf.addr, leaf.level), (0x42_000, 1));
        assert_eq!(F::memtype(leaf.attrs), (6, guest_pat));
    }
}

fn unmap_gives_back_the_tables_that_empty<F: Observe>() {
    let mut pool = Pool::new(7);
    let mut ept = pool.child::<F>(true).unwrap();
    ept.map(&mut pool, 0, 0x1234, RW).unwrap();
    ept.map(&mut pool, 1, 0x5678, R).unwrap();
    ept.map(&mut pool, FAR, 9, RWX).unwrap();
    assert_eq!(ept.unmap(&mut pool, 0), Some(0x1234));
    assert_eq!((ept.lookup(0), pool.used()), (None, 7));
    assert_eq!(ept.unmap(&mut pool, 1), Some(0x5678));
    assert_eq!(pool.used(), 4);
    assert_eq!(ept.unmap(&mut pool, 1), None);
    assert_eq!(ept.unmap(&mut pool, MAX_GFN), None);
    assert_eq!(ept.lookup(FAR), Some((9, RWX)));
    assert_eq!(ept.unmap(&mut pool, FAR), Some(9));
    assert_eq!(pool.used(), 1);
    assert!(ept.is_empty());
    ept.destroy(&mut pool);
    assert_eq!(pool.used(), 0);
}

fn map_without_memory_changes_nothing<F: Observe>() {
    let mut pool = Pool::new(6);
    let mut ept = pool.child::<F>(true).unwrap();
    ept.map(&mut pool, 0, 0x1234, RW).unwrap();
    assert_eq!(ept.map(&mut pool, FAR, 9, RW), Err(NoMemory));
    assert_eq!((ept.lookup(FAR), pool.used()), (None, 4));
    assert_eq!(ept.lookup(0), Some((0x1234, RW)));
    let beyond = 1 << (MAXPHYADDR - 12);
    assert_eq!(ept.map(&mut pool, 1, beyond, RW), Err(NoMemory));
    assert_eq!((ept.lookup(1), pool.used()), (None, 4));
    ept.map(&mut pool, 1, beyond - 1, RW).unwrap();
    ept.unmap(&mut pool, 0).unwrap();
    ept.unmap(&mut pool, 1).unwrap();
    ept.map(&mut pool, FAR, 9, RW).unwrap();
    assert_eq!(ept.lookup(FAR), Some((9, RW)));
}

fn protect_changes_only_the_rights<F: Observe>() {
    let mut pool = Pool::new(4);
    // Where the format can, the child's PAT is left out, which protect must keep.
    let guest_pat = !F::OVERRIDES_PAT;
    let mut ept = pool.child::<F>(guest_pat).unwrap();
    ept.map(&mut pool, 5, 7, RWX).unwrap();
    ept.map(&mut pool, 6, 8, RWX).unwrap();
    ept.protect(5, R);
    assert_eq!(ept.lookup(5), Some((7, R)));
    assert_eq!(ept.lookup(6), Some((8, RWX)));
    let leaf = ept.table.lookup(0x5000).unwrap();
    assert_eq!(F::memtype(leaf.attrs), (6, guest_pat));
}

fn a_large_page_maps_512_frames_with_one_leaf<F: Observe>() {
    let mut pool = Pool::new(3);
    let mut ept = pool.child::<F>(true).unwrap();
    ept.map_large(&mut pool, 512, 0x400, RW).unwrap();
    assert_eq!(pool.used(), 3);
    assert_eq!(ept.lookup(512), Some((0x400, RW)));
    assert_eq!(ept.lookup(1023), Some((0x5ff, RW)));
    assert_eq!((ept.lookup(511), ept.lookup(1024)), (None, None));
    assert_eq!(ept.large_base(700), Some(512));
    assert_eq!(
        (ept.large_base(511), ept.large_base(u64::MAX)),
        (None, None)
    );
    let leaf = ept.table.lookup(0x23_4567).unwrap();
    assert_eq!((leaf.addr, leaf.level), (0x40_0000, 2));
    assert_eq!(F::memtype(leaf.attrs), (6, true));
    assert!(F::marked(leaf.attrs));
}

fn without_large_leaves_a_large_page_is_a_table_of_4k_leaves<F: Observe>() {
    let mut pool = Pool::new(4);
    let mut ept = pool.child_without_large_leaves::<F>().unwrap();
    ept.map_large(&mut pool, 512, 0x400, RW).unwrap();
    assert_eq!(pool.used(), 4);
    assert_eq!(ept.lookup(512), Some((0x400, RW)));
    assert_eq!(ept.lookup(1023), Some((0x5ff, RW)));
    assert_eq!((ept.lookup(511), ept.lookup(1024)), (None, None));
    assert_eq!(
        (ept.large_base(700), ept.large_base(511)),
        (Some(512), None)
    );
    assert!(ept.maps_any(512) && !ept.maps_any(1024));
    for gfn in [512, 700, 1023] {
        let leaf = ept.table.lookup(gfn * 0x1000).unwrap();
        assert_eq!((leaf.addr, leaf.level), ((0x400 + gfn - 512) * 0x1000, 1));
        assert!(F::marked(leaf.attrs) && !F::rights_of(leaf.attrs).execute);
    }
}

fn without_large_leaves_unmap_large_gives_back_the_table<F: Observe>() {
    let mut pool = Pool::new(5);
    let mut ept = pool.child_without_large_leaves::<F>().unwrap();
    ept.map(&mut pool, 0, 0x1234, RW).unwrap();
    ept.map_large(&mut pool, 512, 0x400, RWX).unwrap();
    assert_eq!(pool.used(), 5);
    assert_eq!(ept.unmap_large(&mut pool, 0), None);
    assert_eq!(ept.unmap_large(&mut pool, 513), None);
    assert_eq!(ept.unmap_large(&mut pool, 512), Some(0x400));
    assert_eq!(
        (ept.lookup(600), ept.large_base(600), pool.used()),
        (None, None, 4)
    );
    assert_eq!(ept.lookup(0), Some((0x1234, RW)));
    ept.unmap(&mut pool, 0).unwrap();
    assert!(ept.is_empty());
    ept.destroy(&mut pool);
    assert_eq!(pool.used(), 0);
}

fn without_large_leaves_protect_large_changes_every_leaf<F: Observe>() {
    let mut pool = Pool::new(4);
    let mut ept = pool.child_without_large_leaves::<F>().unwrap();
    ept.map_large(&mut pool, 0, 0x200, RWX).unwrap();
    ept.protect_large(0, R);
    for gfn in [0, 3, 511] {
        assert_eq!(ept.lookup(gfn), Some((0x200 + gfn, R)));
    }
    assert_eq!((ept.large_base(3), pool.used()), (Some(0), 4));
}

fn without_large_leaves_map_large_needs_one_more_table<F: Observe>() {
    let mut pool = Pool::new(3);
    let mut ept = pool.child_without_large_leaves::<F>().unwrap();
    assert_eq!(ept.map_large(&mut pool, 0, 0x200, RW), Err(NoMemory));
    assert_eq!(
        (ept.lookup(0), ept.large_base(0), pool.used()),
        (None, None, 1)
    );
}

fn contiguous_4k_pages_are_not_a_large_page<F: Observe>() {
    for large_leaves in [true, false] {
        let mut pool = Pool::new(4);
        let mut ept = pool.child_with::<F>(true, large_leaves).unwrap();
        for k in 0..512 {
            ept.map(&mut pool, 512 + k, 0x400 + k, RW).unwrap();
        }
        assert_eq!(ept.large_base(512), None);
        assert_eq!(ept.unmap_large(&mut pool, 512), None);
        assert_eq!(ept.lookup(1023), Some((0x5ff, RW)));
        assert!(!F::marked(ept.table.lookup(0x20_0000).unwrap().attrs));
    }
}

fn unmap_large_removes_the_whole_page_and_its_tables<F: Observe>() {
    let mut pool = Pool::new(4);
    let mut ept = pool.child::<F>(true).unwrap();
    ept.map(&mut pool, 0, 0x1234, RW).unwrap();
    ept.map_large(&mut pool, 512, 0x400, RWX).unwrap();
    assert_eq!(pool.used(), 4);
    assert_eq!(
        (ept.unmap_large(&mut pool, 0), ept.lookup(0)),
        (None, Some((0x1234, RW)))
    );
    assert_eq!(ept.unmap_large(&mut pool, 513), None);
    assert_eq!(ept.unmap_large(&mut pool, 512), Some(0x400));
    assert_eq!(
        (ept.lookup(600), ept.large_base(600), pool.used()),
        (None, None, 4)
    );
    assert_eq!(ept.unmap_large(&mut pool, 512), None);
    ept.unmap(&mut pool, 0).unwrap();
    assert_eq!(pool.used(), 1);
    ept.map_large(&mut pool, FAR, 0x800, R).unwrap();
    assert_eq!(ept.unmap_large(&mut pool, FAR), Some(0x800));
    assert!(ept.is_empty());
    ept.destroy(&mut pool);
    assert_eq!(pool.used(), 0);
}

fn protect_large_changes_only_the_rights<F: Observe>() {
    let mut pool = Pool::new(3);
    let mut ept = pool.child::<F>(true).unwrap();
    ept.map_large(&mut pool, 0, 0x200, RWX).unwrap();
    ept.protect_large(0, R);
    assert_eq!(ept.lookup(3), Some((0x203, R)));
    assert_eq!((ept.large_base(3), pool.used()), (Some(0), 3));
}

fn map_large_without_memory_changes_nothing<F: Observe>() {
    let mut pool = Pool::new(2);
    let mut ept = pool.child::<F>(true).unwrap();
    assert_eq!(ept.map_large(&mut pool, 0, 0x200, RW), Err(NoMemory));
    assert_eq!(
        (ept.lookup(0), ept.large_base(0), pool.used()),
        (None, None, 1)
    );
    let last = (1 << (MAXPHYADDR - 12)) - 512;
    let mut pool = Pool::new(3);
    let mut ept = pool.child::<F>(true).unwrap();
    assert_eq!(ept.map_large(&mut pool, 0, last + 512, RW), Err(NoMemory));
    assert_eq!(
        (ept.lookup(0), ept.large_base(0), pool.used()),
        (None, None, 1)
    );
    ept.map_large(&mut pool, 0, last, RW).unwrap();
    assert_eq!(ept.lookup(511), Some((last + 511, RW)));
}

fn maps_any_says_whether_a_large_pages_frames_are_mapped<F: Observe>() {
    let mut pool = Pool::new(4);
    let mut ept = pool.child::<F>(true).unwrap();
    assert!(!ept.maps_any(0));
    ept.map(&mut pool, 700, 0x1234, RW).unwrap();
    ept.map_large(&mut pool, 1024, 0x400, R).unwrap();
    assert!(ept.maps_any(512) && ept.maps_any(1024));
    assert!(!ept.maps_any(0) && !ept.maps_any(1536) && !ept.maps_any(MAX_GFN));
    ept.unmap(&mut pool, 700).unwrap();
    assert!(!ept.maps_any(512) && ept.maps_any(1024));
}

/// An instruction fetch: an access that needs only execute.
const FETCH: Rights = Rights {
    read: false,
    write: false,
    execute: true,
};

/// What [`fault_in`] says of an access.
fn fault<F: Nested, L: Load>(mem: &L, root: u64, gpa: u64, access: Rights) -> Fault {
    fault_in::<F, L>(mem, root, gpa, access).0
}

fn fault_says_what_the_tables_make_of_an_access<F: Observe>() {
    let fault = fault::<F, DirectLoad>;
    let mut pool = Pool::new(4);
    let mut ept = pool.child::<F>(true).unwrap();
    let (loads, root) = (pool.loads(), ept.root());
    assert_eq!(fault(&loads, root, 0x5000, R), Fault::Unmapped);
    ept.map(&mut pool, 5, 0x1234, RW).unwrap();
    assert_eq!(fault(&loads, root, 0x5abc, R), Fault::Allowed);
    assert_eq!(fault(&loads, root, 0x5000, RW), Fault::Allowed);
    assert_eq!(fault(&loads, root, 0x5000, FETCH), Fault::Denied);
    assert_eq!(fault(&loads, root, 0x6000, R), Fault::Unmapped);
    ept.protect(5, R);
    assert_eq!(fault(&loads, root, 0x5fff, R), Fault::Allowed);
    assert_eq!(fault(&loads, root, 0x5fff, RW), Fault::Denied);
    ept.unmap(&mut pool, 5).unwrap();
    assert_eq!(fault(&loads, root, 0x5000, R), Fault::Unmapped);
    assert_eq!(fault(&loads, root, 1 << 48, R), Fault::Unmapped);
}

fn fault_walks_both_forms_of_a_large_page<F: Observe>() {
    let fault = fault::<F, DirectLoad>;
    for large_leaves in [true, false] {
        let mut pool = Pool::new(4);
        let mut ept = pool.child_with::<F>(true, large_leaves).unwrap();
        let (loads, root) = (pool.loads(), ept.root());
        ept.map_large(&mut pool, 512, 0x400, RWX).unwrap();
        assert_eq!(fault(&loads, root, 0x2b_c123, FETCH), Fault::Allowed);
        assert_eq!(fault(&loads, root, 0x3f_ffff, RW), Fault::Allowed);
        assert_eq!(fault(&loads, root, 0x40_0000, R), Fault::Unmapped);
        ept.protect_large(512, R);
        assert_eq!(fault(&loads, root, 0x2b_c123, FETCH), Fault::Denied);
        assert_eq!(fault(&loads, root, 0x2b_c123, R), Fault::Allowed);
        ept.unmap_large(&mut pool, 512).unwrap();
        assert_eq!(fault(&loads, root, 0x2b_c123, R), Fault::Unmapped);
    }
}

/// Loads of the tables that make a change to them, such as another processor's map, right after
/// their `n`th load.
struct Racing<'a> {
    loads: DirectLoad,
    count: Cell<u64>,
    n: u64,
    change: RefCell<Option<Box<dyn FnOnce() + 'a>>>,
}

impl<'a> Racing<'a> {
    fn new(loads: DirectLoad, n: u64, change: impl FnOnce() + 'a) -> Racing<'a> {
        Racing {
            loads,
            count: Cell::new(0),
            n,
            change: RefCell::new(Some(Box::new(change))),
        }
    }
}

impl Load for Racing<'_> {
    fn load(&self, frame: u64, index: u64) -> u64 {
        let entry = self.loads.load(frame, index);
        self.count.set(self.count.get() + 1);
        if self.count.get() == self.n {
            let change = self.change.borrow_mut().take().unwrap();
            change();
        }
        entry
    }
}

/// A map that lands right after the last load of a walk that found no page leaves the answer at no
/// page: never a page that denies the access, which the tables never held.
fn a_map_after_the_walks_last_load_leaves_the_page_unmapped<F: Observe>() {
    let mut pool = Pool::new(4);
    let mut ept = pool.child::<F>(true).unwrap();
    // Page 6 keeps the tables of page 5's walk, whose 4th load finds page 5's entry absent.
    ept.map(&mut pool, 6, 0x1235, RW).unwrap();
    let (loads, root) = (pool.loads(), ept.root());
    let racing = Racing::new(loads, 4, || ept.map(&mut pool, 5, 0x1234, RW).unwrap());
    assert_eq!(fault::<F, _>(&racing, root, 0x5000, R), Fault::Unmapped);
    assert_eq!(racing.count.get(), 4);
    drop(racing);
    assert_eq!(ept.lookup(5), Some((0x1234, RW)));
}

/// An unmap that lands right after the last load of a walk that found a page that allows the
/// access leaves the answer at that page's: the access is allowed.
fn an_unmap_after_the_walks_last_load_leaves_the_access_allowed<F: Observe>() {
    let mut pool = Pool::new(4);
    let mut ept = pool.child::<F>(true).unwrap();
    ept.map(&mut pool, 5, 0x1234, RW).unwrap();
    ept.map(&mut pool, 6, 0x1235, RW).unwrap();
    let (loads, root) = (pool.loads(), ept.root());
    let racing = Racing::new(loads, 4, || {
        ept.unmap(&mut pool, 5).unwrap();
    });
    assert_eq!(fault::<F, _>(&racing, root, 0x5000, R), Fault::Allowed);
    assert_eq!(racing.count.get(), 4);
    drop(racing);
    assert_eq!(ept.lookup(5), None);
}

/// An unmap that empties and unlinks the table that holds page 5's entry right after the walk
/// loaded the link to it, at its 3rd load, leaves the answer at no page: the walk then reads the
/// unlinked table, empty, and the tables said no page right before the unlink.
fn an_unmap_that_prunes_the_walks_table_leaves_the_page_unmapped<F: Observe>() {
    let mut pool = Pool::new(4);
    let mut ept = pool.child::<F>(true).unwrap();
    ept.map(&mut pool, 5, 0x1234, RW).unwrap();
    let (loads, root) = (pool.loads(), ept.root());
    let racing = Racing::new(loads, 3, || {
        ept.unmap(&mut pool, 5).unwrap();
    });
    assert_eq!(fault::<F, _>(&racing, root, 0x5000, R), Fault::Unmapped);
    assert_eq!(racing.count.get(), 4);
    drop(racing);
    assert_eq!((ept.lookup(5), pool.used()), (None, 1));
}

/// An execute-only page, which EPT can express but hv never maps, denies reads: every right that
/// the access needs counts, read too. NPT has no such page, since a present page there is readable.
#[test]
fn an_execute_only_ept_page_denies_reads() {
    let fault = fault::<Ept, DirectLoad>;
    let mut pool = Pool::new(4);
    let mut ept = pool.child::<Ept>(true).unwrap();
    ept.map(&mut pool, 5, 0x1234, RWX).unwrap();
    let (loads, root) = (pool.loads(), ept.root());
    // The table that holds page 5's entry, where the links of its walk end.
    let mut table = root;
    for level in [4, 3, 2] {
        let Entry::Table { addr } = Ept::decode(loads.load(table, index(0x5000, level)), level)
        else {
            panic!("page 5's walk has no table at level {level}");
        };
        table = addr;
    }
    // Execute (bit 2) without read, write-back (6 in bits 5:3).
    pool.store(table, 5, 0x123_4000 | 0x30 | 0x4);
    assert_eq!(fault(&loads, root, 0x5000, R), Fault::Denied);
    assert_eq!(fault(&loads, root, 0x5000, FETCH), Fault::Allowed);
}

/// What [`lookup_in`] finds at an address.
fn lookup<F: Nested, L: Load>(mem: &L, root: u64, gpa: u64) -> Option<(u64, F::Attrs)> {
    lookup_in::<F, L>(mem, root, gpa).0
}

fn lookup_finds_the_address_and_the_attributes<F: Observe>() {
    let lookup = lookup::<F, DirectLoad>;
    let mut pool = Pool::new(4);
    let mut ept = pool.child::<F>(true).unwrap();
    let (loads, root) = (pool.loads(), ept.root());
    assert!(lookup(&loads, root, 0x5abc).is_none());
    ept.map(&mut pool, 5, 0x1234, RW).unwrap();
    let (pa, attrs) = lookup(&loads, root, 0x5abc).unwrap();
    assert_eq!((pa, F::rights_of(attrs)), (0x123_4abc, RW));
    assert!(lookup(&loads, root, 0x6000).is_none() && lookup(&loads, root, 1 << 48).is_none());
    ept.protect(5, R);
    assert_eq!(F::rights_of(lookup(&loads, root, 0x5000).unwrap().1), R);
    ept.unmap(&mut pool, 5).unwrap();
    assert!(lookup(&loads, root, 0x5abc).is_none());
}

fn lookup_walks_both_forms_of_a_large_page<F: Observe>() {
    let lookup = lookup::<F, DirectLoad>;
    for large_leaves in [true, false] {
        let mut pool = Pool::new(4);
        let mut ept = pool.child_with::<F>(true, large_leaves).unwrap();
        let (loads, root) = (pool.loads(), ept.root());
        ept.map_large(&mut pool, 512, 0x400, RWX).unwrap();
        let (pa, attrs) = lookup(&loads, root, 0x2b_c123).unwrap();
        assert_eq!((pa, F::rights_of(attrs)), (0x4b_c123, RWX));
        assert_eq!(lookup(&loads, root, 0x3f_ffff).unwrap().0, 0x5f_ffff);
        assert!(lookup(&loads, root, 0x40_0000).is_none());
        ept.unmap_large(&mut pool, 512).unwrap();
        assert!(lookup(&loads, root, 0x2b_c123).is_none());
    }
}
