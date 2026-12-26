// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::tests::Observe;

const WB: u8 = 6;
const UC: u8 = 0;

const CAPS: Caps = Caps {
    page_2m: true,
    page_1g: true,
    maxphyaddr: 39,
};

fn run(start: u64, end: u64, memtype: u8) -> Run {
    let pages = (end - start) / 0x1000;
    Run {
        start,
        pages,
        memtype,
    }
}

/// RAM around hv's memory, the local APIC's page, and RAM above 4 GiB.
fn root() -> [Run; 4] {
    [
        run(0, 0x20_0000, WB),
        run(0x40_0000, 0x8000_0000, WB),
        run(0xfee0_0000, 0xfee0_1000, UC),
        run(0x1_0000_0000, 0x2_0000_0000, WB),
    ]
}

#[test]
fn check_accepts_the_roots_runs() {
    assert!(check(&root(), CAPS));
    assert!(check(&[], CAPS));
    for memtype in [0, 1, 4, 5, 6] {
        assert!(check(&[run(0x1000, 0x2000, memtype)], CAPS));
    }
}

#[test]
fn check_wants_aligned_runs_with_frames_and_a_memory_type() {
    for bad in [
        Run {
            start: 0x800,
            ..run(0, 0x1000, WB)
        },
        run(0x1000, 0x1000, WB),
        run(0x1000, 0x2000, 2),
        run(0x1000, 0x2000, 7),
    ] {
        assert!(!check(&[bad], CAPS));
    }
}

#[test]
fn check_wants_sorted_disjoint_runs() {
    let [a, b, c, d] = root();
    assert!(!check(&[a, c, b, d], CAPS));
    assert!(!check(&[a, run(0x1f_f000, 0x30_0000, WB)], CAPS));
    assert!(check(&[a, run(0x20_0000, 0x30_0000, UC)], CAPS));
}

#[test]
fn check_wants_frames_below_maxphyaddr_and_256_tib() {
    let last = run((1 << 39) - 0x1000, 1 << 39, WB);
    assert!(check(&[last], CAPS));
    assert!(!check(&[run(1 << 39, (1 << 39) + 0x1000, WB)], CAPS));
    let wide = Caps {
        maxphyaddr: 52,
        ..CAPS
    };
    assert!(check(&[run(GPA_END - 0x1000, GPA_END, WB)], wide));
    assert!(!check(&[run(GPA_END, GPA_END + 0x1000, WB)], wide));
    for maxphyaddr in [12, 53] {
        assert!(!check(&[], Caps { maxphyaddr, ..CAPS }));
    }
}

#[test]
fn check_aliases_needs_pages_and_targets_outside_the_runs() {
    let alias = |page, target| Alias { page, target };
    let a = alias(0xe000_8000, 0x20_0000);
    assert!(check_aliases(&[a], &root(), CAPS));
    assert!(check_aliases(&[], &root(), CAPS));
    for bad in [
        alias(0x1000, 0x20_0000),
        alias(0xe000_8000, 0x4000_0000),
        alias(0xe000_8800, 0x20_0000),
        alias(0xe000_8000, 0x20_0800),
        alias(1 << 39, 0x20_0000),
        alias(0xe000_8000, 1 << 39),
    ] {
        assert!(!check_aliases(&[bad], &root(), CAPS), "{bad:?}");
    }
    // Aliases may share a target, but not a page.
    let b = alias(0xe010_0000, 0x20_0000);
    assert!(check_aliases(&[a, b], &root(), CAPS));
    assert!(!check_aliases(&[a, b, a], &root(), CAPS));
}

extern crate std;
use hv_paging::mem::{Bump, DirectLoad, DirectMem};
use std::alloc::{self, Layout};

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

    fn layout(frames: u64) -> Layout {
        Layout::from_size_align((frames.max(1) * 0x1000) as usize, 0x1000).unwrap()
    }

    fn build<F: Nested>(&self, runs: &[Run], caps: Caps) -> Result<PageTable<F, DirectMem>, Error> {
        build(runs, caps, self.mem(), &mut self.bump())
    }

    fn bump(&self) -> Bump {
        Bump::new(BASE, self.frames).unwrap()
    }

    fn mem(&self) -> DirectMem {
        // SAFETY: the bumps over the buffer hand out only its frames, which the tables alone use.
        unsafe { DirectMem::new((self.buffer as u64).wrapping_sub(BASE)) }
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        // SAFETY: `new` allocated the buffer with this layout.
        unsafe { alloc::dealloc(self.buffer, Arena::layout(self.frames)) };
    }
}

/// Where `table` translates `gpa` to, with what memory type, and the level of the page.
fn translate<F: Observe>(table: &PageTable<F, DirectMem>, gpa: u64) -> Option<(u64, u8, u64)> {
    let leaf = table.lookup(gpa)?;
    let (rights, (memtype, guest_pat)) = (F::rights_of(leaf.attrs), F::memtype(leaf.attrs));
    assert!(rights.read && rights.write && rights.execute && guest_pat && !F::marked(leaf.attrs));
    let size = 1 << (12 + 9 * (leaf.level - 1));
    Some((leaf.addr + gpa % size, memtype, leaf.level))
}

/// Defines the tests of this file that build tables on the nested format `$format`.
macro_rules! cases {
    ($format:ty) => {
        crate::tests::instances!(
            $format;
            build_maps_each_run_at_its_own_address,
            lookup_in_finds_what_the_roots_leaves_map,
            build_uses_the_pages_that_the_processor_has,
            build_checks_the_runs_and_needs_frames,
            new_maps_the_runs_with_nothing_hidden,
            hide_splits_the_page_around_the_frame_and_reveal_needs_no_memory,
            hide_without_memory_changes_nothing,
            retype_splits_only_the_pages_that_cross_the_runs_ends,
            split_at_keeps_the_types_and_retype_within_needs_no_memory,
            retype_of_whole_pages_needs_no_memory,
            retype_without_memory_changes_no_type,
            retype_without_memory_for_the_end_changes_no_type,
            retype_up_to_the_end_of_the_space_splits_nothing_at_zero,
            retype_passes_hidden_frames,
            new_maps_each_alias_readable_only,
            split_at_an_alias_crosses_nothing,
            new_runs_out_while_it_maps_the_aliases,
            lookup_finds_the_frames_and_the_aliases,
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

fn build_maps_each_run_at_its_own_address<F: Observe>() {
    let arena = Arena::new(16);
    let table = arena.build::<F>(&root(), CAPS).unwrap();
    assert_eq!(translate(&table, 0x1234), Some((0x1234, WB, 2)));
    for hole in [
        0x20_0000,
        0x3f_ffff,
        0x8000_0000,
        0xfee0_1000,
        0x2_0000_0000,
    ] {
        assert_eq!(translate(&table, hole), None);
    }
    assert_eq!(translate(&table, 0x40_0000), Some((0x40_0000, WB, 2)));
    assert_eq!(translate(&table, 0x4000_0000), Some((0x4000_0000, WB, 3)));
    assert_eq!(translate(&table, 0xfee0_0300), Some((0xfee0_0300, UC, 1)));
    assert_eq!(
        translate(&table, 0x1_8000_0000),
        Some((0x1_8000_0000, WB, 3))
    );
}

/// `child::lookup_in` walks the root's tables, whose leaves go up to 1 GiB, to the address that
/// `translate` finds and the same memory type: inside each size of leaf, at a 1 GiB leaf's last
/// byte, and nowhere in the holes between the runs, past them, or at `GPA_END`.
fn lookup_in_finds_what_the_roots_leaves_map<F: Observe>() {
    let arena = Arena::new(16);
    let table = arena.build::<F>(&root(), CAPS).unwrap();
    // SAFETY: the memory adopts no frame, and the test walks only the tables built in the arena.
    let loads = unsafe { arena.mem().loads() };
    let lookup = |gpa| crate::child::lookup_in::<F, DirectLoad>(&loads, table.root(), gpa).0;
    assert_eq!(translate(&table, 0x5abc_d123), Some((0x5abc_d123, WB, 3)));
    for gpa in [
        0x1234,
        0x40_0000,
        0x4000_0000,
        0x5abc_d123,
        0x7fff_ffff,
        0x8000_0000,
        0xfee0_0300,
        0x1_8000_0123,
        0x1_ffff_ffff,
        0x2_0000_0000,
    ] {
        let found = lookup(gpa).map(|(pa, attrs)| (pa, F::memtype(attrs).0));
        let expected = translate(&table, gpa).map(|(pa, memtype, _)| (pa, memtype));
        assert_eq!(found, expected, "gpa {gpa:#x}");
    }
    assert!(lookup(GPA_END).is_none());
}

fn build_uses_the_pages_that_the_processor_has<F: Observe>() {
    let arena = Arena::new(32);
    let caps = Caps {
        page_1g: false,
        ..CAPS
    };
    let table = arena.build::<F>(&root(), caps).unwrap();
    assert_eq!(translate(&table, 0x4000_0000), Some((0x4000_0000, WB, 2)));
    let arena = Arena::new(64);
    let caps = Caps {
        page_2m: false,
        ..CAPS
    };
    let table = arena.build::<F>(&[run(0, 0x40_0000, WB)], caps).unwrap();
    assert_eq!(translate(&table, 0x3f_f000), Some((0x3f_f000, WB, 1)));
}

fn build_checks_the_runs_and_needs_frames<F: Observe>() {
    let arena = Arena::new(16);
    let [a, b, ..] = root();
    assert_eq!(
        arena.build::<F>(&[b, a], CAPS).err(),
        Some(Error::InvalidRuns)
    );
    for frames in [0, 1, 2] {
        let arena = Arena::new(frames);
        assert_eq!(
            arena.build::<F>(&root(), CAPS).err(),
            Some(Error::OutOfMemory)
        );
    }
}

fn new_maps_the_runs_with_nothing_hidden<F: Observe>() {
    let arena = Arena::new(8);
    let mut bump = arena.bump();
    let ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    assert_eq!(ept.root(), BASE);
    assert_eq!(
        translate(&ept.table, 0x4012_3000),
        Some((0x4012_3000, WB, 3))
    );
    assert_eq!(
        translate(&ept.table, 0xfee0_0000),
        Some((0xfee0_0000, UC, 1))
    );
    assert_eq!(translate(&ept.table, 0x20_0000), None);
    let [a, b, ..] = root();
    let mut bump = arena.bump();
    let r = Root::<F, _>::new(&[b, a], &[], CAPS, arena.mem(), &mut bump);
    assert_eq!(r.err(), Some(Error::InvalidRuns));
}

fn hide_splits_the_page_around_the_frame_and_reveal_needs_no_memory<F: Observe>() {
    let arena = Arena::new(7);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    assert_eq!(ept.root(), BASE);
    let frame = 0x4012_3000;
    assert_eq!(translate(&ept.table, frame), Some((frame, WB, 3)));
    ept.hide(&mut bump, frame).unwrap();
    assert_eq!(bump.left(), 0);
    assert_eq!(translate(&ept.table, frame), None);
    assert_eq!(translate(&ept.table, frame + 0xfff), None);
    assert_eq!(
        translate(&ept.table, frame + 0x1000),
        Some((frame + 0x1000, WB, 1))
    );
    assert_eq!(
        translate(&ept.table, 0x4000_0000),
        Some((0x4000_0000, WB, 1))
    );
    assert_eq!(
        translate(&ept.table, 0x4020_0000),
        Some((0x4020_0000, WB, 2))
    );
    assert_eq!(
        translate(&ept.table, 0x7fff_ffff),
        Some((0x7fff_ffff, WB, 2))
    );
    ept.reveal(frame, UC);
    assert_eq!(
        translate(&ept.table, frame + 0x10),
        Some((frame + 0x10, UC, 1))
    );
    ept.hide(&mut bump, frame).unwrap();
    assert_eq!(translate(&ept.table, frame), None);
}

fn hide_without_memory_changes_nothing<F: Observe>() {
    let arena = Arena::new(6);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    let frame = 0x4012_3000;
    assert_eq!(ept.hide(&mut bump, frame), Err(Error::OutOfMemory));
    assert_eq!(translate(&ept.table, frame), Some((frame, WB, 2)));
    let apic = 0xfee0_0000;
    ept.hide(&mut bump, apic).unwrap();
    assert_eq!(translate(&ept.table, apic), None);
    ept.reveal(apic, UC);
    assert_eq!(translate(&ept.table, apic), Some((apic, UC, 1)));
}

const WC: u8 = 1;

/// The memory type and the level of the page that maps `gpa`.
fn typed<F: Observe>(ept: &Root<F, DirectMem>, gpa: u64) -> Option<(u8, u64)> {
    let (_, memtype, level) = translate(&ept.table, gpa)?;
    Some((memtype, level))
}

fn retype_splits_only_the_pages_that_cross_the_runs_ends<F: Observe>() {
    let arena = Arena::new(8);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    ept.retype(&mut bump, run(0x4010_0000, 0x4050_1000, WC))
        .unwrap();
    assert_eq!(bump.left(), 0);
    for (gpa, t) in [
        (0x400f_f000, Some((WB, 1))),
        (0x4010_0000, Some((WC, 1))),
        (0x4020_0000, Some((WC, 2))),
        (0x403f_ffff, Some((WC, 2))),
        (0x4050_0fff, Some((WC, 1))),
        (0x4050_1000, Some((WB, 1))),
        (0x4060_0000, Some((WB, 2))),
        (0x8000_0000, None),
    ] {
        assert_eq!(typed(&ept, gpa), t, "{gpa:#x}");
    }
}

fn split_at_keeps_the_types_and_retype_within_needs_no_memory<F: Observe>() {
    let arena = Arena::new(8);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    assert_eq!(ept.split_at(&mut bump, 0x4010_0000), Ok(true));
    assert_eq!(ept.split_at(&mut bump, 0x4050_1000), Ok(true));
    assert_eq!(ept.split_at(&mut bump, 0x4050_1000), Ok(false));
    assert_eq!(bump.left(), 0);
    assert_eq!(typed(&ept, 0x4010_0000), Some((WB, 1)));
    assert_eq!(typed(&ept, 0x4020_0000), Some((WB, 2)));
    ept.retype_within(run(0x4010_0000, 0x4050_1000, WC));
    for (gpa, t) in [
        (0x400f_f000, Some((WB, 1))),
        (0x4010_0000, Some((WC, 1))),
        (0x4020_0000, Some((WC, 2))),
        (0x4050_0fff, Some((WC, 1))),
        (0x4050_1000, Some((WB, 1))),
        (0x4060_0000, Some((WB, 2))),
    ] {
        assert_eq!(typed(&ept, gpa), t, "{gpa:#x}");
    }
}

fn retype_of_whole_pages_needs_no_memory<F: Observe>() {
    let arena = Arena::new(5);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    ept.retype(&mut bump, run(0x1_0000_0000, 0x1_8000_0000, WC))
        .unwrap();
    ept.retype(&mut bump, run(0xfee0_0000, 0xfee0_1000, WB))
        .unwrap();
    assert_eq!(typed(&ept, 0x1_0000_0000), Some((WC, 3)));
    assert_eq!(typed(&ept, 0x1_7fff_ffff), Some((WC, 3)));
    assert_eq!(typed(&ept, 0x1_8000_0000), Some((WB, 3)));
    assert_eq!(typed(&ept, 0xfee0_0000), Some((WB, 1)));
}

fn retype_without_memory_changes_no_type<F: Observe>() {
    let arena = Arena::new(6);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    let r = ept.retype(&mut bump, run(0x4010_0000, 0x4050_1000, WC));
    assert_eq!(r, Err(Error::OutOfMemory));
    assert_eq!(typed(&ept, 0x4010_0000), Some((WB, 2)));
    assert_eq!(typed(&ept, 0x4030_0000), Some((WB, 2)));
}

fn retype_without_memory_for_the_end_changes_no_type<F: Observe>() {
    let arena = Arena::new(7);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    let r = ept.retype(&mut bump, run(0x4010_0000, 0x4050_1000, WC));
    assert_eq!(r, Err(Error::OutOfMemory));
    assert_eq!(typed(&ept, 0x4010_0000), Some((WB, 1)));
    assert_eq!(typed(&ept, 0x4030_0000), Some((WB, 2)));
    assert_eq!(typed(&ept, 0x4050_0000), Some((WB, 2)));
}

fn retype_up_to_the_end_of_the_space_splits_nothing_at_zero<F: Observe>() {
    let caps = Caps {
        maxphyaddr: 52,
        ..CAPS
    };
    let top = GPA_END - 0x20_0000;
    let runs = [run(0, 0x20_0000, WB), run(top, GPA_END, WB)];
    let arena = Arena::new(5);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&runs, &[], caps, arena.mem(), &mut bump).unwrap();
    assert_eq!(bump.left(), 0);
    ept.retype(&mut bump, run(top, GPA_END, WC)).unwrap();
    assert_eq!(typed(&ept, top), Some((WC, 2)));
    assert_eq!(typed(&ept, GPA_END - 0x1000), Some((WC, 2)));
    assert_eq!(typed(&ept, 0), Some((WB, 2)));
}

fn new_maps_each_alias_readable_only<F: Observe>() {
    let arena = Arena::new(16);
    let mut bump = arena.bump();
    let aliases = [
        Alias {
            page: 0xe000_8000,
            target: 0x20_0000,
        },
        Alias {
            page: 0xe010_0000,
            target: 0x20_0000,
        },
    ];
    let mut ept = Root::<F, _>::new(&root(), &aliases, CAPS, arena.mem(), &mut bump).unwrap();
    for a in aliases {
        let leaf = ept.table.lookup(a.page + 0x123).unwrap();
        let rights = F::rights_of(leaf.attrs);
        assert_eq!((leaf.addr, leaf.level), (a.target, 1));
        assert!(rights.read && !rights.write && !rights.execute && !F::marked(leaf.attrs));
        assert_eq!(F::memtype(leaf.attrs), (UC, true));
    }
    assert_eq!(translate(&ept.table, 0xe000_7000), None);
    assert_eq!(translate(&ept.table, 0xe000_9000), None);
    // The runs keep their pages, and hiding and revealing one of their frames leaves the aliases.
    let frame = 0x4012_3000;
    assert_eq!(translate(&ept.table, frame), Some((frame, WB, 3)));
    ept.hide(&mut bump, frame).unwrap();
    ept.reveal(frame, WB);
    assert_eq!(
        ept.table.lookup(0xe000_8000).map(|l| (l.addr, l.level)),
        Some((0x20_0000, 1))
    );
    let mut bump = arena.bump();
    let bad = [Alias {
        page: 0x1000,
        target: 0x20_0000,
    }];
    let r = Root::<F, _>::new(&root(), &bad, CAPS, arena.mem(), &mut bump);
    assert_eq!(r.err(), Some(Error::InvalidAliases));
}

/// Good runs and aliases, each alias in a 2 MiB region that needs a table of its own: with the
/// identity's tables and none or one more frame, `new` runs out at the first alias or after the
/// first succeeded, and refuses with `OutOfMemory`; with two more, both fit.
fn new_runs_out_while_it_maps_the_aliases<F: Observe>() {
    let arena = Arena::new(16);
    let mut bump = arena.bump();
    Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    let identity = 16 - bump.left();
    let aliases = [
        Alias {
            page: 0xe000_8000,
            target: 0x20_0000,
        },
        Alias {
            page: 0xe020_8000,
            target: 0x20_0000,
        },
    ];
    for mapped in 0..2 {
        let arena = Arena::new(identity + mapped);
        let r = Root::<F, _>::new(&root(), &aliases, CAPS, arena.mem(), &mut arena.bump());
        assert_eq!(r.err(), Some(Error::OutOfMemory), "after {mapped} aliases");
    }
    let arena = Arena::new(identity + 2);
    let r = Root::<F, _>::new(&root(), &aliases, CAPS, arena.mem(), &mut arena.bump());
    assert!(r.is_ok());
}

/// `lookup` finds each frame that the root reaches onto itself, with every right, whatever the size
/// of its page, and an alias's page onto its target, readable only; nothing elsewhere, at a hidden
/// frame, or past the guest frames that the tables translate.
fn lookup_finds_the_frames_and_the_aliases<F: Observe>() {
    let arena = Arena::new(16);
    let mut bump = arena.bump();
    let aliases = [Alias {
        page: 0xe000_8000,
        target: 0x20_0000,
    }];
    let mut ept = Root::<F, _>::new(&root(), &aliases, CAPS, arena.mem(), &mut bump).unwrap();
    let all = Rights {
        read: true,
        write: true,
        execute: true,
    };
    for gfn in [0x10, 0x4_0123, 0xf_ee00, 0x12_3456] {
        assert_eq!(ept.lookup(gfn), Some((gfn, all)));
    }
    let read = Rights {
        read: true,
        write: false,
        execute: false,
    };
    assert_eq!(ept.lookup(0xe_0008), Some((0x200, read)));
    assert_eq!(ept.lookup(0xe_0007), None);
    assert_eq!(ept.lookup(0x300), None);
    assert_eq!(ept.lookup(MAX_GFN), None);
    ept.hide(&mut bump, 0x4012_3000).unwrap();
    assert_eq!(ept.lookup(0x4_0123), None);
    assert_eq!(ept.lookup(0x4_0124), Some((0x4_0124, all)));
}

/// An alias's leaf holds its target's address, but it's a 4 KiB page at `b`, which crosses nothing.
fn split_at_an_alias_crosses_nothing<F: Observe>() {
    let arena = Arena::new(16);
    let mut bump = arena.bump();
    let page = 0xe000_8000;
    let aliases = [Alias {
        page,
        target: 0x20_0000,
    }];
    let mut ept = Root::<F, _>::new(&root(), &aliases, CAPS, arena.mem(), &mut bump).unwrap();
    let left = bump.left();
    assert_eq!(ept.split_at(&mut bump, page), Ok(false));
    assert_eq!(bump.left(), left);
    assert_eq!(
        ept.table.lookup(page).map(|l| (l.addr, l.level)),
        Some((0x20_0000, 1))
    );
}

fn retype_passes_hidden_frames<F: Observe>() {
    let arena = Arena::new(8);
    let mut bump = arena.bump();
    let mut ept = Root::<F, _>::new(&root(), &[], CAPS, arena.mem(), &mut bump).unwrap();
    let frame = 0x4012_3000;
    ept.hide(&mut bump, frame).unwrap();
    ept.retype(&mut bump, run(0x4000_0000, 0x4020_0000, WC))
        .unwrap();
    assert_eq!(bump.left(), 1);
    assert_eq!(typed(&ept, 0x4000_0000), Some((WC, 1)));
    assert_eq!(typed(&ept, frame), None);
    assert_eq!(typed(&ept, 0x4020_0000), Some((WB, 2)));
    ept.reveal(frame, WC);
    assert_eq!(typed(&ept, frame), Some((WC, 1)));
}
