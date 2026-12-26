// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::vec::Vec;
use hv_abi_verus::register::register_name as name;
use hv_abi_verus::tlfs;
use hv_hypercall::page::Page;
use hv_mm::table::Owner;

use super::*;
use crate::doubles::vps::{INVALID, RFLAGS, Record, STATE_SIZE, reset_state};
use crate::partition::tests::{Table, create_b, stage_b, table};
use crate::ports::Rights;

/// The CPU that the tests' calls come from. The VPs that the tests run, run on CPU 3.
const ME: u32 = 0;

fn create_vp(t: &mut Table, p: u64, index: u32, run_page: [u64; 2]) -> Result<(), Error> {
    t.create_vp(p, index, run_page, Ghost::assume_new()).0
}

/// A table with child 1 in setup, whose pool has `pool` frames left.
fn child(pool: u64) -> Table {
    let mut t = table(4, pool + 1);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    t
}

/// `child`'s table, on a platform that runs stage B partitions, where child 1 is a stage B one.
fn child_b(pool: u64) -> Table {
    let mut t = stage_b(4, pool + 1);
    assert_eq!(create_b(&mut t), Ok(1));
    t
}

#[test]
fn a_vp_starts_with_its_run_page_its_childs_nested_root_and_three_pool_frames() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(t.vps.run_pages[&(1, 0)], [0x30, 0x31]);
    let Record {
        frames,
        nested_root,
    } = t.vps.records[&(1, 0)].clone();
    assert_eq!(nested_root, t.ept(1).unwrap());
    assert_eq!(frames.len(), 3);
    for frame in frames {
        assert_eq!(t.frames.table().owner(frame), Owner::Pool { user: Some(1) });
    }
    for frame in [0x30, 0x31] {
        assert_eq!(t.frames.table().owner(frame), Owner::Root);
    }
}

#[test]
fn a_vp_that_finds_no_pool_frames_changes_nothing() {
    let mut t = child(2);
    let root = t.child_at(1).space.root;
    assert_eq!(
        create_vp(&mut t, 1, 0, [0x30, 0x31]),
        Err(Error::InsufficientMemory)
    );
    assert!(!t.vps.exists(1, 0));
    assert!(t.vps.records.is_empty());
    for frame in [0x80, 0x81, 0x82] {
        let owner = if frame == root {
            Owner::Pool { user: Some(1) }
        } else {
            Owner::Pool { user: None }
        };
        assert_eq!(t.frames.table().owner(frame), owner);
    }
}

#[test]
fn creation_refuses_missing_or_finalized_children_and_indices_out_of_range() {
    let mut t = child(6);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(2));
    assert_eq!(t.finalize_partition(2, Ghost::assume_new()).0, Ok(()));
    for p in [0, 3, u64::MAX] {
        assert_eq!(
            create_vp(&mut t, p, 0, [0x30, 0x31]),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    assert_eq!(
        create_vp(&mut t, 2, 0, [0x30, 0x31]),
        Err(Error::Invalid(Reason::State))
    );
    for index in [MAX_VPS, u32::MAX] {
        assert_eq!(
            create_vp(&mut t, 1, index, [0x30, 0x31]),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
    assert_eq!(create_vp(&mut t, 1, MAX_VPS - 1, [0x30, 0x31]), Ok(()));
}

#[test]
fn creation_refuses_an_existing_vp_and_run_pages_in_use_or_outside_the_roots_ram() {
    let mut t = child(4);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(
        create_vp(&mut t, 1, 0, [0x40, 0x41]),
        Err(Error::Invalid(Reason::InUse))
    );
    // Frame 0x20 is shared with the child once a guest page maps it.
    let rights = Rights {
        read: true,
        write: true,
        execute: false,
    };
    assert_eq!(
        t.map_gpa(1, 0, 0x20, rights, false, Ghost::assume_new()).0,
        Ok(())
    );
    assert_eq!(t.end_reps(), Ok(()));
    for run_page in [[0x20, 0x41], [0x40, 0x31], [0x30, 0x41]] {
        assert_eq!(
            create_vp(&mut t, 1, 1, run_page),
            Err(Error::Invalid(Reason::InUse))
        );
    }
    // Pool frames, hv's memory, and frames past the table aren't the root's RAM.
    for run_page in [
        [0x81, 0x41],
        [0x40, 0x100],
        [0x40, 1 << 24],
        [u64::MAX, 0x41],
    ] {
        assert_eq!(
            create_vp(&mut t, 1, 1, run_page),
            Err(Error::Invalid(Reason::Access))
        );
    }
    assert!(!t.vps.exists(1, 1));
}

#[test]
fn delete_partition_refuses_a_child_with_a_vp() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(
        t.delete_partition(1, Ghost::assume_new()).0,
        Err(Error::Invalid(Reason::InUse))
    );
}

fn delete_vp(t: &mut Table, p: u64, index: u32) -> Result<(), Error> {
    t.delete_vp(p, index.into(), ME, Ghost::assume_new()).0
}

#[test]
fn deleting_a_vp_returns_its_records_and_frees_its_run_page() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    let records = t.vps.records[&(1, 0)].frames.clone();
    t.vps.halted.insert((1, 0));
    assert_eq!(delete_vp(&mut t, 1, 0), Ok(()));
    assert!(!t.vps.exists(1, 0));
    for frame in records {
        assert_eq!(t.frames.table().owner(frame), Owner::Pool { user: None });
    }
    // The run page and the pool frames can serve a new VP, which starts active, and the child can
    // go.
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert!(!t.vps.halted.contains(&(1, 0)));
    assert_eq!(delete_vp(&mut t, 1, 0), Ok(()));
    assert_eq!(t.delete_partition(1, Ghost::assume_new()).0, Ok(()));
}

#[test]
fn deletion_refuses_missing_children_and_vps_and_a_vp_that_runs() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            delete_vp(&mut t, p, 0),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    for index in [1, MAX_VPS, u32::MAX] {
        assert_eq!(
            delete_vp(&mut t, 1, index),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // A dispatch runs the VP on CPU 3.
    t.vps.running.insert((1, 0), 3);
    assert_eq!(
        delete_vp(&mut t, 1, 0),
        Err(Error::Invalid(Reason::VpState))
    );
    assert!(t.vps.exists(1, 0));
    t.vps.running.clear();
    assert_eq!(delete_vp(&mut t, 1, 0), Ok(()));
}

const RAX: u32 = 0x0002_0000;
const RCX: u32 = 0x0002_0001;
const RBX: u32 = 0x0002_0003;

const XMM0: u32 = 0x0003_0000;
const ES: u32 = 0x0006_0000;

/// A register page whose dirty fields are `dirty`, a later one for a field replacing an earlier
/// one: each field's group is dirty, and the group's other fields are zero.
fn page_of(dirty: &[(u32, u128)]) -> Page {
    let mut page = [0; 4096];
    let mut bits = 0u32;
    for &(name, value) in dirty {
        let (bit, off, width) = match name {
            RAX..=0x0002_000f => (1, 8 + 8 * (name - RAX) as usize, 8),
            RIP => (2, 136, 8),
            RFLAGS => (0x10, 144, 8),
            XMM0..=0x0003_0005 => (4, 160 + 16 * (name - XMM0) as usize, 16),
            0x0006_0000..=0x0006_0005 => (8, 256 + 16 * (name - 0x0006_0000) as usize, 16),
            _ => panic!("register {name:#x} isn't on the register page"),
        };
        bits |= bit;
        page[off..off + width].copy_from_slice(&value.to_le_bytes()[..width]);
    }
    page[4..8].copy_from_slice(&bits.to_le_bytes());
    page
}

/// Puts `dirty`'s page in place as VP `index` of child `p`'s register page.
fn dirty_page(t: &mut Table, p: u64, index: u32, dirty: &[(u32, u128)]) {
    t.vps
        .register_pages
        .get_mut()
        .insert((p as u16, index), page_of(dirty));
}

/// The values of registers `names` of VP `index` of child `p`, with the register page's dirty
/// fields `dirty`; the call holds no VP once it returns.
fn get_vp_registers(
    t: &mut Table,
    p: u64,
    index: u32,
    names: &[u32],
    dirty: &[(u32, u128)],
) -> Result<Vec<u128>, Error> {
    dirty_page(t, p, index, dirty);
    let mut values = Vec::new();
    values.resize(names.len() + 1, u128::MAX);
    let mut page = [0xa5; 4096];
    let pre = Ghost::assume_new();
    let r = t.get_vp_registers(p, index, names, &mut page, &mut values, ME, pre);
    assert!(t.vps.held.is_none());
    assert_eq!(values[names.len()], u128::MAX);
    r.0.map(|()| values[..names.len()].to_vec())
}

#[test]
fn registers_read_as_the_register_page_shows_them() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    t.vps.regs.insert((1, 0), [(RAX, 1), (RBX, 2)].into());
    // The dirty fields replace the VP's own, a dirty group's other fields among them, and the
    // registers that the VP's state doesn't hold read as their reset values.
    let dirty = [(RAX, 3), (RIP, 4), (RAX, 5)];
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RAX, RBX, RIP, RFLAGS, RAX], &dirty),
        Ok([5, 0, 4, 2, 5].to_vec())
    );
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RAX, RIP], &[]),
        Ok([1, 0xfff0].to_vec())
    );
    assert_eq!(get_vp_registers(&mut t, 1, 0, &[], &dirty), Ok(Vec::new()));
}

#[test]
fn the_tsc_reads_as_the_hosts_plus_the_childs_offset() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    t.vps.tsc = 1000;
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[TSC], &[]),
        Ok([1000].to_vec())
    );
    let set = t.set_property(1, TSC_OFFSET, u64::MAX, Ghost::assume_new());
    assert_eq!(set.0, Ok(()));
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[TSC, RIP], &[]),
        Ok([999, 0xfff0].to_vec())
    );
}

#[test]
fn the_hypercall_pages_registers_read_as_the_childs_page_through_any_of_its_vps() {
    let mut t = child(6);
    for index in [0, 1] {
        let run_page = [0x30 + 2 * u64::from(index), 0x31 + 2 * u64::from(index)];
        assert_eq!(create_vp(&mut t, 1, index, run_page), Ok(()));
    }
    t.vps
        .msr_policies
        .insert(1, [(0x4000_0000, 0x4000_0001)].into());
    t.vps.page_msrs.insert(1, (0x8100_0000_0000_0000, 0x1001));
    for index in [0, 1] {
        assert_eq!(
            get_vp_registers(&mut t, 1, index, &[HYPERCALL, RIP, GUEST_OS_ID], &[]),
            Ok([0x1001, 0xfff0, 0x8100_0000_0000_0000].to_vec())
        );
    }
}

#[test]
fn reads_hold_a_finalized_childs_vp_and_refuse_one_that_runs() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // The double's reads require the hold.
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RIP], &[]),
        Ok([0xfff0].to_vec())
    );
    t.vps.running.insert((1, 0), 3);
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RIP], &[]),
        Err(Error::Invalid(Reason::VpState))
    );
}

#[test]
fn reads_refuse_missing_children_and_vps() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            get_vp_registers(&mut t, p, 0, &[RIP], &[]),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    for index in [1, MAX_VPS, u32::MAX] {
        assert_eq!(
            get_vp_registers(&mut t, 1, index, &[RIP], &[]),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
}

/// Sets registers `pairs` of VP `index` of child `p`, over the register page's dirty fields
/// `dirty`; the call holds no VP once it returns.
fn set_vp_registers(
    t: &mut Table,
    p: u64,
    index: u32,
    pairs: &[(u32, u128)],
    dirty: &[(u32, u128)],
) -> Result<(), Error> {
    dirty_page(t, p, index, dirty);
    let mut page = [0xa5; 4096];
    let r = t.set_vp_registers(p, index, pairs, &mut page, ME, Ghost::assume_new());
    assert!(t.vps.held.is_none());
    r.0
}

/// A table with child 1 in setup and its VP 0.
fn vp() -> Table {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    t
}

#[test]
fn writes_are_all_or_none() {
    let mut t = vp();
    let invalid = Err(Error::Invalid(Reason::RegisterValue));
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(RAX, 1), (RBX, INVALID)], &[]),
        invalid
    );
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(RAX, 1)], &[(XMM0, INVALID)]),
        invalid
    );
    assert!(!t.vps.regs.contains_key(&(1, 0)));
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(RAX, 1), (RBX, 2)], &[(RCX, 3)]),
        Ok(())
    );
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RAX, RBX, RCX], &[]),
        Ok([1, 2, 3].to_vec())
    );
}

#[test]
fn the_input_replaces_the_register_page_and_later_pairs_earlier_ones() {
    let mut t = vp();
    // Every pair must be valid, and so must every register page field that the call takes, even
    // one that a pair sets.
    let pairs = [(RAX, 7), (RAX, 1), (XMM0, 4)];
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &pairs, &[(XMM0, 9), (RCX, 3)]),
        Ok(())
    );
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RAX, RCX, XMM0], &[]),
        Ok([1, 3, 4].to_vec())
    );
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(RAX, INVALID), (RAX, 2)], &[]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(XMM0, 5)], &[(XMM0, INVALID)]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RAX, XMM0], &[]),
        Ok([1, 4].to_vec())
    );
}

#[test]
fn a_stage_a_vps_pending_events_read_and_write_as_two_registers() {
    let mut t = vp();
    let held = |t: &mut Table| get_vp_registers(t, 1, 0, &[HELD_EVENTS1, HELD_EVENTS0], &[]);
    assert_eq!(held(&mut t), Ok([0, 0].to_vec()));
    for vector in [2, 0x41, 0x42, 0x90] {
        assert_eq!(assert_interrupt(&mut t, 1, 0, vector), Ok(()));
    }
    let high = 1 << (0x90 - 128);
    let low = 1 << 2 | 1 << 0x41 | 1 << 0x42;
    assert_eq!(held(&mut t), Ok([high, low].to_vec()));
    // A write replaces the events of the register that it names, as its last pair has them.
    let pairs = [(HELD_EVENTS0, low), (HELD_EVENTS0, 1 << 0x30)];
    assert_eq!(set_vp_registers(&mut t, 1, 0, &pairs, &[]), Ok(()));
    assert_eq!(held(&mut t), Ok([high, 1 << 0x30].to_vec()));
    // A reserved bit fails the whole call, even in a pair that a later one replaces.
    let reserved = [(RAX, 7), (HELD_EVENTS0, 1), (HELD_EVENTS0, 0)];
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &reserved, &[]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    assert_eq!(held(&mut t), Ok([high, 1 << 0x30].to_vec()));
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RAX], &[]),
        Ok([0].to_vec())
    );
    // The other registers go to the VP's record, with the events beside them.
    let both = [(HELD_EVENTS1, 0), (RAX, 5)];
    assert_eq!(set_vp_registers(&mut t, 1, 0, &both, &[]), Ok(()));
    assert_eq!(held(&mut t), Ok([0, 1 << 0x30].to_vec()));
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RAX], &[]),
        Ok([5].to_vec())
    );
}

/// The hypercall MSR's value that enables the page at guest frame `gfn`.
const fn enabled(gfn: u128) -> u128 {
    (gfn << 12) | 1
}

/// A table with child 1 in setup, in stage B if `stage_b`, and its VPs 0 and 1, where the child
/// maps guest frame 0x10 to root frame 0x20 with write access, and 0x11 to 0x21 without.
fn mapped_vps(stage_b: bool) -> Table {
    let mut t = if stage_b { child_b(12) } else { child(12) };
    for index in [0, 1] {
        let run_page = [0x30 + 2 * u64::from(index), 0x31 + 2 * u64::from(index)];
        assert_eq!(create_vp(&mut t, 1, index, run_page), Ok(()));
    }
    for (gfn, frame, write) in [(0x10, 0x20, true), (0x11, 0x21, false)] {
        let rights = Rights {
            read: true,
            write,
            execute: true,
        };
        let mapped = t
            .map_gpa(1, gfn, frame, rights, false, Ghost::assume_new())
            .0;
        assert_eq!(mapped, Ok(()));
    }
    t
}

#[test]
fn the_hypercall_pages_registers_set_the_childs_page_through_any_of_its_vps() {
    let mut t = mapped_vps(false);
    let writes = t.vps.word_writes.len();
    let pairs = [
        (RAX, 5),
        (GUEST_OS_ID, 0x8100_0000_0000_0000),
        (HYPERCALL, enabled(0x10)),
    ];
    assert_eq!(set_vp_registers(&mut t, 1, 0, &pairs, &[]), Ok(()));
    assert_eq!(
        get_vp_registers(&mut t, 1, 1, &[HYPERCALL, GUEST_OS_ID], &[]),
        Ok([enabled(0x10), 0x8100_0000_0000_0000].to_vec())
    );
    // hv wrote the page into the frame that the child maps there, before the VP directory's words
    // took the MSRs, and the VP keeps only its own registers.
    let code = tlfs::hypercall_code(tlfs::VMCALL);
    assert_eq!(t.vps.root.borrow()[&0x20][..code.len()], code);
    assert_eq!(t.vps.hypercall_pages.borrow()[..], [(0x20, writes)]);
    assert_eq!(t.vps.word_writes.len(), writes + 1);
    let regs = &t.vps.regs[&(1, 0)];
    assert_eq!(regs.get(&RAX), Some(&5));
    assert!(!regs.contains_key(&HYPERCALL) && !regs.contains_key(&GUEST_OS_ID));
    // The guest OS ID alone keeps the hypercall MSR, and the page where it is.
    t.vps.root.borrow_mut().clear();
    assert_eq!(
        set_vp_registers(&mut t, 1, 1, &[(GUEST_OS_ID, 0)], &[]),
        Ok(())
    );
    assert_eq!(t.vps.page_msrs[&1], (0, 0x10001));
    assert!(t.vps.root.borrow().is_empty());
}

#[test]
fn a_hypercall_msr_that_the_child_cant_take_fails_the_write_whole() {
    let mut t = mapped_vps(false);
    let invalid = Err(Error::Invalid(Reason::RegisterValue));
    // A reserved bit, a value past 64 bits, and a page that the child maps read-only or not at
    // all.
    for msr in [enabled(0x10) | 4, 1 << 64, enabled(0x11), enabled(0x12)] {
        let pairs = [(RAX, 1), (HYPERCALL, msr)];
        assert_eq!(set_vp_registers(&mut t, 1, 0, &pairs, &[]), invalid);
    }
    let pairs = [(GUEST_OS_ID, 1 << 64)];
    assert_eq!(set_vp_registers(&mut t, 1, 0, &pairs, &[]), invalid);
    assert!(!t.vps.regs.contains_key(&(1, 0)));
    assert_eq!(t.vps.page_msrs[&1], (0, 0));
    assert!(t.vps.root.borrow().is_empty());
    // A disabled page may name any guest frame, and the lock bit may be set.
    let pairs = [(HYPERCALL, (0x12 << 12) | 2)];
    assert_eq!(set_vp_registers(&mut t, 1, 0, &pairs, &[]), Ok(()));
    assert_eq!(t.vps.page_msrs[&1], (0, 0x12002));
    assert!(t.vps.root.borrow().is_empty());
}

#[test]
fn the_reference_tsc_msr_sets_the_childs_page_through_any_of_its_vps_in_either_stage() {
    let invalid = Err(Error::Invalid(Reason::RegisterValue));
    for stage_b in [false, true] {
        let mut t = mapped_vps(stage_b);
        t.vps
            .msr_policies
            .insert(1, [(0x4000_0020, 0x4000_0021)].into());
        let set = |t: &mut Table, pairs: &[(u32, u128)]| {
            if stage_b {
                set_apic_registers(t, 1, 0, pairs, &[])
            } else {
                set_vp_registers(t, 1, 0, pairs, &[])
            }
        };
        let read = |t: &mut Table, index| get_vp_registers(t, 1, index, &[RAX, REFERENCE_TSC], &[]);
        // A reserved bit, a value past 64 bits, and a page that the child maps read-only or not at
        // all.
        for msr in [enabled(0x10) | 2, 1 << 64, enabled(0x11), enabled(0x12)] {
            assert_eq!(set(&mut t, &[(RAX, 1), (REFERENCE_TSC, msr)]), invalid);
        }
        assert_eq!(read(&mut t, 0), Ok([0, 0].to_vec()));
        // A disabled page may name any guest frame.
        assert_eq!(set(&mut t, &[(REFERENCE_TSC, 0x12 << 12)]), Ok(()));
        assert!(t.vps.root.borrow().is_empty());
        // hv writes an enabled page into the frame that the child maps there, and the MSR is the
        // child's, not the VP's.
        let pairs = [(RAX, 5), (REFERENCE_TSC, enabled(0x10))];
        assert_eq!(set(&mut t, &pairs), Ok(()));
        assert_eq!(t.vps.root.borrow()[&0x20][0], 1);
        assert_eq!(read(&mut t, 1), Ok([0, enabled(0x10)].to_vec()));
        assert!(!t.vps.regs[&(1, 0)].contains_key(&REFERENCE_TSC));
    }
}

#[test]
fn a_dirty_rip_drops_the_interrupt_shadow_unless_the_input_sets_the_state() {
    let mut t = vp();
    let state = |t: &mut Table| get_vp_registers(t, 1, 0, &[INTERRUPT_STATE], &[]);
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(INTERRUPT_STATE, 3)], &[(RAX, 1)]),
        Ok(())
    );
    assert_eq!(state(&mut t), Ok([3].to_vec()));
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[], &[(RIP, 0x1000)]),
        Ok(())
    );
    assert_eq!(state(&mut t), Ok([2].to_vec()));
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(INTERRUPT_STATE, 1)], &[(RIP, 0x2000)]),
        Ok(())
    );
    assert_eq!(state(&mut t), Ok([1].to_vec()));
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RIP, RAX], &[]),
        Ok([0x2000, 1].to_vec())
    );
}

#[test]
fn writing_a_tsc_sets_the_offset_that_the_childs_vps_share() {
    let mut t = child(6);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(create_vp(&mut t, 1, 1, [0x32, 0x33]), Ok(()));
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    t.vps.tsc = 1000;
    assert_eq!(set_vp_registers(&mut t, 1, 0, &[(TSC, 1500)], &[]), Ok(()));
    assert_eq!(t.get_property(1, TSC_OFFSET), Ok(500));
    assert_eq!(t.vps.tsc_offsets[&1], 500);
    assert_eq!(
        get_vp_registers(&mut t, 1, 1, &[TSC], &[]),
        Ok([1500].to_vec())
    );
    assert!(!t.vps.regs.contains_key(&(1, 0)));
    // The offset wraps.
    assert_eq!(set_vp_registers(&mut t, 1, 1, &[(TSC, 999)], &[]), Ok(()));
    assert_eq!(t.get_property(1, TSC_OFFSET), Ok(u64::MAX));
    assert_eq!(t.vps.tsc_offsets[&1], u64::MAX);
}

#[test]
fn writing_the_internal_activity_state_makes_the_vp_active() {
    let mut t = vp();
    t.vps.halted.insert((1, 0));
    assert_eq!(set_vp_registers(&mut t, 1, 0, &[(RAX, 1)], &[]), Ok(()));
    assert!(t.vps.halted.contains(&(1, 0)));
    let pairs = [(INTERNAL_ACTIVITY_STATE, 0)];
    assert_eq!(set_vp_registers(&mut t, 1, 0, &pairs, &[]), Ok(()));
    assert!(!t.vps.halted.contains(&(1, 0)));
}

#[test]
fn writes_hold_a_finalized_childs_vp_and_refuse_one_that_runs() {
    let mut t = vp();
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // The double's writes require the hold.
    assert_eq!(set_vp_registers(&mut t, 1, 0, &[(RAX, 1)], &[]), Ok(()));
    t.vps.running.insert((1, 0), 3);
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(RAX, 2)], &[]),
        Err(Error::Invalid(Reason::VpState))
    );
    t.vps.running.clear();
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RAX], &[]),
        Ok([1].to_vec())
    );
}

#[test]
fn writes_refuse_missing_children_and_vps() {
    let mut t = vp();
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            set_vp_registers(&mut t, p, 0, &[(RAX, 1)], &[]),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    for index in [1, MAX_VPS, u32::MAX] {
        assert_eq!(
            set_vp_registers(&mut t, 1, index, &[(RAX, 1)], &[]),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
}

#[test]
fn a_register_page_with_a_reserved_dirty_bit_fails_the_calls() {
    let mut t = vp();
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    let mut reserved = page_of(&[(RAX, 1)]);
    reserved[4] |= 1 << 5;
    let parameter = Err(Error::Invalid(Reason::Parameter));
    t.vps.register_pages.get_mut().insert((1, 0), reserved);
    let mut values = [0; 1];
    let (mut page, pre) = ([0; 4096], Ghost::assume_new());
    let r = t.get_vp_registers(1, 0, &[RAX], &mut page, &mut values, ME, pre);
    assert_eq!((r.0, page), (parameter, reserved));
    let r = t.set_vp_registers(1, 0, &[(RBX, 2)], &mut page, ME, Ghost::assume_new());
    assert_eq!((r.0, page), (parameter, reserved));
    let r = t.translate_gva(1, 0, 0x10, 0b1011, &mut page, ME, Ghost::assume_new());
    assert_eq!(
        (r.0, page),
        (Err(Error::Invalid(Reason::Parameter)), reserved)
    );
    assert!(t.vps.held.is_none() && !t.vps.regs.contains_key(&(1, 0)));
}

const CS: u32 = ES + 1;
const DS: u32 = ES + 3;

/// A segment register's value: its base, limit, selector, and attributes.
fn segment(base: u128, limit: u128, selector: u128, attributes: u128) -> u128 {
    base | limit << 64 | selector << 96 | attributes << 112
}

/// VP `index` of child `p`'s register page, as hv or the VMM last wrote it.
fn register_page(t: &Table, p: u16, index: u32) -> Page {
    t.vps.register_pages.borrow()[&(p, index)]
}

/// The little-endian `u64` at byte `off` of register page `page`.
fn word_at(page: &Page, off: usize) -> u64 {
    u64::from_le_bytes(page[off..off + 8].try_into().unwrap())
}

/// The little-endian `u128` at byte `off` of register page `page`.
fn field_at(page: &Page, off: usize) -> u128 {
    u128::from_le_bytes(page[off..off + 16].try_into().unwrap())
}

#[test]
fn a_new_vps_register_page_shows_its_reset_state() {
    let t = vp();
    let page = register_page(&t, 1, 0);
    // Version 1, valid, VTL 0, and no field dirty.
    assert_eq!(page[..8], [1, 0, 1, 0, 0, 0, 0, 0]);
    assert_eq!((word_at(&page, 136), word_at(&page, 144)), (0xfff0, 2));
    let cs = segment(0xffff_0000, 0xffff, 0xf000, 0x9b);
    assert_eq!(field_at(&page, 272), cs);
    assert_eq!(word_at(&page, 352), 0x6000_0010);
}

#[test]
fn a_write_rewrites_the_register_page_so_that_a_dirty_group_keeps_what_the_write_set() {
    // A VMM starts an AP: INIT's state through SetVpRegisters, then the SIPI's CS and RIP through
    // the register page.
    let mut t = vp();
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    let ds = segment(0, 0xffff, 0, 0x93);
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(DS, ds), (RAX, 5)], &[(RCX, 3)]),
        Ok(())
    );
    let mut page = register_page(&t, 1, 0);
    assert_eq!(page[..8], [1, 0, 1, 0, 0, 0, 0, 0]);
    assert_eq!((word_at(&page, 8), word_at(&page, 16)), (5, 3));
    assert_eq!(field_at(&page, 304), ds);
    let cs = segment(0x9_8000, 0xffff, 0x9800, 0x9b);
    page[272..288].copy_from_slice(&cs.to_le_bytes());
    page[136..144].copy_from_slice(&0u64.to_le_bytes());
    // The segments and RIP.
    page[4] = 0b1010;
    t.vps.register_pages.get_mut().insert((1, 0), page);
    // A read sees the dirty fields and leaves them dirty.
    let mut values = [0; 3];
    let mut copy = [0; 4096];
    let r = t.get_vp_registers(
        1,
        0,
        &[DS, CS, RIP],
        &mut copy,
        &mut values,
        ME,
        Ghost::assume_new(),
    );
    assert_eq!((r.0, values), (Ok(()), [ds, cs, 0]));
    assert_eq!(register_page(&t, 1, 0), page);
    // A write takes them, and the page then shows the VP's state, with no field dirty.
    let r = t.set_vp_registers(1, 0, &[], &mut copy, ME, Ghost::assume_new());
    assert_eq!(r.0, Ok(()));
    let after = register_page(&t, 1, 0);
    assert_eq!(after[..8], [1, 0, 1, 0, 0, 0, 0, 0]);
    assert_eq!((field_at(&after, 272), field_at(&after, 304)), (cs, ds));
    assert_eq!((word_at(&after, 8), word_at(&after, 136)), (5, 0));
}

#[test]
fn a_failed_write_leaves_the_register_page_as_the_vmm_wrote_it() {
    let mut t = vp();
    assert_eq!(
        set_vp_registers(&mut t, 1, 0, &[(RAX, INVALID)], &[(RCX, 3)]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    assert_eq!(register_page(&t, 1, 0), page_of(&[(RCX, 3)]));
}

fn assert_interrupt(t: &mut Table, p: u64, index: u32, vector: u32) -> Result<(), Error> {
    t.assert_interrupt(p, index, vector, ME, Ghost::assume_new())
        .0
}

#[test]
fn interrupts_and_nmis_become_pending_whatever_the_vp_does() {
    let mut t = vp();
    assert_eq!(assert_interrupt(&mut t, 1, 0, 0x20), Ok(()));
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // No hold: a VP that a dispatch runs takes the event at its next entry.
    t.vps.running.insert((1, 0), 3);
    assert_eq!(assert_interrupt(&mut t, 1, 0, 2), Ok(()));
    assert_eq!(assert_interrupt(&mut t, 1, 0, 255), Ok(()));
    assert!(t.vps.held.is_none());
    let pending: Vec<u32> = t.vps.events[&(1, 0)].iter().copied().collect();
    assert_eq!(pending, [2, 0x20, 255]);
}

#[test]
fn setup_fixed_assertions_follow_the_addressed_apics_enablement() {
    let mut t = child_b(6);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(create_vp(&mut t, 1, 1, [0x32, 0x33]), Ok(()));
    // Only VP 1 has its SVR enabled; its TMR still marks vector 41h as level-triggered.
    let mut enabled = t.vps.get_apic_state(1, 1);
    enabled[4] |= 1 << 8;
    enabled[15] = 2;
    t.vps.apic_states.insert((1, 1), enabled);

    for i in [0, 1, 1] {
        assert_eq!(assert_interrupt(&mut t, 1, i, 0x41), Ok(()));
    }
    assert_eq!(t.vps.get_apic_state(1, 0)[23], 0);
    let accepted = t.vps.get_apic_state(1, 1);
    assert_eq!((accepted[15], accepted[23]), (0, 2));
    assert!(t.vps.set_apic(1, 1, &[(name::APIC_BASE.0, 0xfee0_0000)]).0);
    let off = t.vps.get_apic_state(1, 1);
    assert_eq!(assert_interrupt(&mut t, 1, 1, 0x42), Ok(()));
    assert_eq!(t.vps.get_apic_state(1, 1), off);
    assert_eq!(assert_interrupt(&mut t, 1, 1, 2), Ok(()));
    assert_eq!(t.vps.get_apic_state(1, 1)[21] & 4, 4);
    assert!(t.vps.held.is_none());
}

#[test]
fn interrupts_refuse_missing_children_and_vps() {
    let mut t = vp();
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            assert_interrupt(&mut t, p, 0, 0x20),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    for index in [1, MAX_VPS, u32::MAX] {
        assert_eq!(
            assert_interrupt(&mut t, 1, index, 0x20),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
    assert!(!t.vps.events.contains_key(&(1, 0)));
}

fn translate_gva(t: &mut Table, p: u64, index: u32, gva_page: u64) -> Result<(u32, u64), Error> {
    let mut page = [0; 4096];
    let r = t.translate_gva(
        p,
        index,
        gva_page,
        0b1011,
        &mut page,
        ME,
        Ghost::assume_new(),
    );
    assert!(t.vps.held.is_none());
    r.0
}

#[test]
fn a_walk_that_fails_is_a_successful_call() {
    let mut t = vp();
    assert_eq!(translate_gva(&mut t, 1, 0, 0x10), Ok((0, 0x110)));
    // TLFS's HV_TRANSLATE_GVA_PAGE_NOT_PRESENT.
    assert_eq!(translate_gva(&mut t, 1, 0, 0x1000), Ok((1, 0)));
}

#[test]
fn walks_hold_a_finalized_childs_vp_and_refuse_one_that_runs() {
    let mut t = vp();
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // The double's walks require the hold.
    assert_eq!(translate_gva(&mut t, 1, 0, 0x10), Ok((0, 0x110)));
    t.vps.running.insert((1, 0), 3);
    assert_eq!(
        translate_gva(&mut t, 1, 0, 0x10),
        Err(Error::Invalid(Reason::VpState))
    );
}

#[test]
fn walks_refuse_missing_children_and_vps() {
    let mut t = vp();
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            translate_gva(&mut t, p, 0, 0x10),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    for index in [1, MAX_VPS, u32::MAX] {
        assert_eq!(
            translate_gva(&mut t, 1, index, 0x10),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
}

/// GetVpState of VP `index` of child `p` into `count` root pages from root page 0x40, with the
/// register page's dirty fields `dirty`: its result, the size that it reports, and the first page
/// as the root then finds it. The call holds no VP once it returns.
fn get_vp_state(
    t: &mut Table,
    p: u64,
    index: u32,
    count: u32,
    dirty: &[(u32, u128)],
) -> (Result<(), Error>, u64, Page) {
    dirty_page(t, p, index, dirty);
    let mut page = [0xa5; 4096];
    let r = t.get_vp_state(p, index, count, 0x40, &mut page, ME, Ghost::assume_new());
    assert!(t.vps.held.is_none());
    let first = t.vps.root.borrow().get(&0x40).copied().unwrap_or([0; 4096]);
    (r.0, r.1, first)
}

#[test]
fn state_reads_report_the_size_and_need_pages_that_hold_the_state() {
    let mut t = vp();
    let size = STATE_SIZE as u64;
    // A VMM asks for the size with no pages.
    let (r, n, first) = get_vp_state(&mut t, 1, 0, 0, &[]);
    assert_eq!((r, n), (Err(Error::Invalid(Reason::Buffer)), size));
    assert_eq!(first, [0; 4096]);
    // The XMM registers that the register page marks dirty, XMM0 to XMM5, replace the VP's own.
    t.vps
        .regs
        .insert((1, 0), [(XMM0 + 1, 7), (XMM0 + 6, 8)].into());
    // The bytes of the first page past the state stay as the root left them.
    t.vps.root.borrow_mut().insert(0x40, [0x5a; 4096]);
    let (r, n, first) = get_vp_state(&mut t, 1, 0, 1, &[(XMM0, 9), (RAX, 1)]);
    assert_eq!((r, n), (Ok(()), size));
    let mut state = reset_state();
    state[160..176].copy_from_slice(&9u128.to_le_bytes());
    state[256..272].copy_from_slice(&8u128.to_le_bytes());
    assert_eq!(first[..STATE_SIZE], state[..]);
    assert_eq!(first[STATE_SIZE..], [0x5a; 4096 - STATE_SIZE]);
}

/// SetVpState of VP `index` of child `p` from `count` root pages, the first of which, root page
/// 0x40, holds `state`, with the register page's dirty fields `dirty`; the call holds no VP once it
/// returns.
fn set_vp_state(
    t: &mut Table,
    p: u64,
    index: u32,
    count: u32,
    state: &[u8],
    dirty: &[(u32, u128)],
) -> Result<(), Error> {
    dirty_page(t, p, index, dirty);
    let mut first = [0; 4096];
    first[..state.len()].copy_from_slice(state);
    t.vps.root.borrow_mut().insert(0x40, first);
    let (mut page, mut copy) = ([0xa5; 4096], [0xa5; 4096]);
    let r = t.set_vp_state(
        p,
        index,
        count,
        0x40,
        &mut page,
        &mut copy,
        ME,
        Ghost::assume_new(),
    );
    assert!(t.vps.held.is_none());
    r.0
}

#[test]
fn state_writes_take_only_areas_that_the_vp_can_take_with_valid_values() {
    let mut t = vp();
    let mut state = reset_state();
    state[160..176].copy_from_slice(&4u128.to_le_bytes());
    state[192..208].copy_from_slice(&5u128.to_le_bytes());
    assert_eq!(
        set_vp_state(&mut t, 1, 0, 0, &state, &[]),
        Err(Error::Invalid(Reason::Buffer))
    );
    let mut format = state.clone();
    format[520] = 3;
    assert_eq!(
        set_vp_state(&mut t, 1, 0, 1, &format, &[]),
        Err(Error::Invalid(Reason::Parameter))
    );
    // XRSTORS doesn't take an area with a reserved MXCSR bit, a component that the VP can't enable,
    // or a reserved header byte set, whatever the values.
    for (at, byte) in [(27, 1), (512, 0x0a), (528, 1)] {
        let mut format = state.clone();
        format[at] = byte;
        assert_eq!(
            set_vp_state(&mut t, 1, 0, 1, &format, &[]),
            Err(Error::Invalid(Reason::Parameter))
        );
    }
    let mut xmm = state.clone();
    xmm[176..192].copy_from_slice(&INVALID.to_le_bytes());
    assert_eq!(
        set_vp_state(&mut t, 1, 0, 1, &xmm, &[]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    // The register page's fields that the call takes must be valid, even those that the state
    // replaces.
    assert_eq!(
        set_vp_state(&mut t, 1, 0, 1, &state, &[(ES, INVALID)]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    assert_eq!(
        set_vp_state(&mut t, 1, 0, 1, &state, &[(XMM0, INVALID)]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    assert!(!t.vps.regs.contains_key(&(1, 0)) && !t.vps.states.contains_key(&(1, 0)));
    // The state's XMM registers replace the register page's, whose other fields the call takes.
    let dirty = [(XMM0, 9), (XMM0 + 1, 6), (RAX, 1)];
    assert_eq!(set_vp_state(&mut t, 1, 0, 1, &state, &dirty), Ok(()));
    let regs = &t.vps.regs[&(1, 0)];
    assert_eq!(
        (regs[&XMM0], regs[&(XMM0 + 1)], regs[&(XMM0 + 2)]),
        (4, 0, 5)
    );
    assert_eq!(regs[&RAX], 1);
    assert_eq!(t.vps.states[&(1, 0)], state);
    // The page then shows the VP's state, with no field dirty.
    let page = register_page(&t, 1, 0);
    assert_eq!(page[4..8], [0; 4]);
    assert_eq!(word_at(&page, 8), 1);
    assert_eq!((field_at(&page, 160), field_at(&page, 176)), (4, 0));
    // An area without SSE's state gives zero XMM registers and MXCSR's initial value, whatever its
    // bytes for them hold, so GetVpState then reads the reset area.
    let mut absent = state.clone();
    absent[512] = 0;
    absent[24..28].copy_from_slice(&0u32.to_le_bytes());
    assert_eq!(set_vp_state(&mut t, 1, 0, 1, &absent, &[]), Ok(()));
    let (r, _, first) = get_vp_state(&mut t, 1, 0, 1, &[]);
    assert_eq!(r, Ok(()));
    assert_eq!(first[..STATE_SIZE], reset_state()[..]);
}

#[test]
fn state_calls_hold_a_finalized_childs_vp_and_refuse_one_that_runs() {
    let mut t = vp();
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    let state = reset_state();
    assert_eq!(set_vp_state(&mut t, 1, 0, 1, &state, &[]), Ok(()));
    assert_eq!(get_vp_state(&mut t, 1, 0, 1, &[]).0, Ok(()));
    // A VP that runs fails as the call's validity says, whatever the pages.
    t.vps.running.insert((1, 0), 3);
    let state_error = Err(Error::Invalid(Reason::VpState));
    assert_eq!(get_vp_state(&mut t, 1, 0, 0, &[]).0, state_error);
    assert_eq!(set_vp_state(&mut t, 1, 0, 0, &state, &[]), state_error);
    for (p, index, error) in [(2, 0, Reason::Partition), (1, 1, Reason::VpIndex)] {
        assert_eq!(
            get_vp_state(&mut t, p, index, 0, &[]).0,
            Err(Error::Invalid(error))
        );
        let r = set_vp_state(&mut t, p, index, 0, &state, &[]);
        assert_eq!(r, Err(Error::Invalid(error)));
    }
}

#[test]
fn a_shut_vp_that_the_glue_parks_no_longer_runs() {
    let mut t = vp();
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // A dispatch on CPU 3 ran VP 0 until a triple fault shut it down, and kept it, inactive, with
    // its RIP and a pending interrupt. The double has no Shutdown activity of its own: `halted`
    // marks any inactive VP.
    t.vps.regs.insert((1, 0), [(RIP, 0x1234)].into());
    t.vps.halted.insert((1, 0));
    t.vps.events.insert((1, 0), [0x30].into());
    t.vps.running.insert((1, 0), 3);
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[RIP], &[]),
        Err(Error::Invalid(Reason::VpState))
    );
    // Parked, the VP no longer runs, and it stays inactive and keeps its registers and pending
    // events.
    t.park_shut(1, 0, (), Ghost::assume_new());
    let rip: Vec<u128> = [0x1234].into();
    assert_eq!(get_vp_registers(&mut t, 1, 0, &[RIP], &[]), Ok(rip));
    assert!(t.vps.halted.contains(&(1, 0)));
    let pending: Vec<u32> = t.vps.events[&(1, 0)].iter().copied().collect();
    assert_eq!(pending, [0x30]);
}

#[test]
fn the_vp_double_reads_a_halted_stage_b_vps_activity_state_as_2_and_a_shut_ones_as_0() {
    use hv_abi_verus::register::register_name::{APIC_BASE, INITIAL_APIC_ID};
    let mut t = vp();
    // VP 0 is a stage B one in the double once its registers hold IA32_APIC_BASE and
    // `InitialApicId`.
    t.vps.regs.insert(
        (1, 0),
        [(APIC_BASE.0, 0xfee0_0900), (INITIAL_APIC_ID.0, 0)].into(),
    );
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // A run halts the VP: its internal activity state reads 2.
    t.vps.halted.insert((1, 0));
    assert_eq!(t.vps.hold(1, 0, 0), Ok(()));
    assert_eq!(t.vps.get_apic(1, 0).activity, 2);
    t.vps.release();
    // A later run ends in a triple fault, and the glue parks the VP shut: hv-spec derives its
    // internal activity state as 0 from its shutdown.
    t.vps.running.insert((1, 0), 3);
    t.park_shut(1, 0, (), Ghost::assume_new());
    assert_eq!(t.vps.hold(1, 0, 0), Ok(()));
    assert_eq!(t.vps.get_apic(1, 0).activity, 0);
    t.vps.release();
}

#[test]
fn the_vp_double_reads_a_stage_b_vps_cr8_as_its_tprs_class_not_the_records() {
    use hv_abi_verus::register::register_name::{APIC_BASE, CR8, INITIAL_APIC_ID};
    let mut t = vp();
    // VP 0 is a stage B one in the double once its registers hold IA32_APIC_BASE and
    // `InitialApicId`.
    t.vps.regs.insert(
        (1, 0),
        [(APIC_BASE.0, 0xfee0_0900), (INITIAL_APIC_ID.0, 0)].into(),
    );
    // In setup, `set` writes the record's CR8, which doesn't reach the APIC side's TPR.
    t.vps.set(1, 0, CR8.0, 3);
    assert_eq!(t.vps.get_apic(1, 0).cr8, 0);
    // A TPR at class 5, as the side's write of CR8 leaves it, reads 5.
    t.vps.tpr.insert((1, 0), 0x50);
    assert_eq!(t.vps.get_apic(1, 0).cr8, 5);
}

#[test]
fn the_vp_double_writes_a_stage_b_vps_apic_registers_all_or_none() {
    use hv_abi_verus::register::register_name::{
        APIC_BASE, CR8, INITIAL_APIC_ID, INTERNAL_ACTIVITY_STATE as ACTIVITY, TSC_DEADLINE,
    };
    let mut t = vp();
    // VP 0 is a stage B one in the double once its registers hold IA32_APIC_BASE and
    // `InitialApicId`.
    t.vps.regs.insert(
        (1, 0),
        [(APIC_BASE.0, 0xfee0_0900), (INITIAL_APIC_ID.0, 0)].into(),
    );
    // A CR8 above 15, or an IA32_TSC_DEADLINE or IA32_APIC_BASE wider than 64 bits, refuses every
    // entry.
    let before = t.vps.get_apic(1, 0);
    for refused in [
        (CR8.0, 0x10),
        (TSC_DEADLINE.0, 1 << 64),
        (APIC_BASE.0, 1 << 64),
    ] {
        assert!(!t.vps.set_apic(1, 0, &[(ACTIVITY.0, 1), refused]).0);
    }
    assert_eq!(t.vps.get_apic(1, 0), before);
    assert_eq!(before.activity, 0);
    // Each internal activity state reads back as written, and CR8 as the TPR's class.
    let entries = [(ACTIVITY.0, 1), (CR8.0, 5), (INITIAL_APIC_ID.0, 7)];
    assert!(t.vps.set_apic(1, 0, &entries).0);
    let regs = t.vps.get_apic(1, 0);
    assert_eq!((regs.activity, regs.cr8, regs.initial_apic_id), (1, 5, 7));
    for activity in [2, 0] {
        assert!(t.vps.set_apic(1, 0, &[(ACTIVITY.0, activity)]).0);
        assert_eq!(t.vps.get_apic(1, 0).activity, activity as u64);
    }
}

#[test]
fn the_vp_double_reads_and_writes_a_held_stage_b_vps_apic_state() {
    use hv_abi_verus::register::register_name::{APIC_BASE, INITIAL_APIC_ID, TSC_DEADLINE};
    let mut t = vp();
    // VP 0 is a stage B one in the double once its registers hold IA32_APIC_BASE and
    // `InitialApicId`.
    t.vps.regs.insert(
        (1, 0),
        [(APIC_BASE.0, 0xfee0_0900), (INITIAL_APIC_ID.0, 3)].into(),
    );
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // The VMM asserted an NMI and vector 30h.
    t.vps.events.insert((1, 0), [2, 0x30].into());
    assert_eq!(t.vps.hold(1, 0, 0), Ok(()));
    let mut s = t.vps.get_apic_state(1, 0);
    assert_eq!(
        (s[0], s[1], s[21], s[22]),
        (3 << 24, 0x0005_0014, 4, 1 << 16)
    );
    // A state with another ID is refused; one with the VP's is taken, and its IRR, vector 40h,
    // replaces the VP's events.
    s[0] = 4 << 24;
    assert!(!t.vps.set_apic_state(1, 0, &s, true).0);
    (s[0], s[21], s[22], s[23]) = (3 << 24, 0, 0, 1);
    assert!(t.vps.set_apic_state(1, 0, &s, true).0);
    let pending: Vec<u32> = t.vps.events[&(1, 0)].iter().copied().collect();
    assert_eq!(pending, [0x40]);
    assert_eq!(t.vps.get_apic_state(1, 0), s);
    // A state in TSC-deadline mode, then a deadline, then a state in one-shot mode: the change of
    // the timer's mode disarms the timer, and IA32_TSC_DEADLINE reads 0.
    s[32] = 0x4_0040;
    assert!(t.vps.set_apic_state(1, 0, &s, true).0);
    assert!(t.vps.set_apic(1, 0, &[(TSC_DEADLINE.0, 1000)]).0);
    assert_eq!(t.vps.get_apic(1, 0).tsc_deadline, 1000);
    s[32] = 0x40;
    assert!(t.vps.set_apic_state(1, 0, &s, true).0);
    assert_eq!(t.vps.get_apic(1, 0).tsc_deadline, 0);
    assert_eq!(t.vps.get(1, 0, TSC_DEADLINE.0), 0);
    t.vps.release();
}

#[test]
fn the_vp_double_reads_and_restores_a_stage_b_vps_apic_state_in_its_mode() {
    use hv_abi_verus::register::register_name::{APIC_BASE, INITIAL_APIC_ID};
    let mut t = vp();
    // VP 0 is a stage B one in the double once its registers hold IA32_APIC_BASE and
    // `InitialApicId`.
    t.vps.regs.insert(
        (1, 0),
        [(APIC_BASE.0, 0xfee0_0900), (INITIAL_APIC_ID.0, 0x13)].into(),
    );
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    assert_eq!(t.vps.hold(1, 0, 0), Ok(()));
    // In xAPIC mode, the ID is in bits 31:24, and the DFR reads its bits 27:0 set.
    let s = t.vps.get_apic_state(1, 0);
    assert_eq!((s[0], s[2], s[3]), (0x13 << 24, 0, 0xffff_ffff));
    // In x2APIC mode, the ID reads whole, the LDR as the ID derives it (cluster 1, bit 3), and the
    // DFR as 0; a restore of that state is taken.
    assert!(t.vps.set_apic(1, 0, &[(APIC_BASE.0, 0xfee0_0d00)]).0);
    let s = t.vps.get_apic_state(1, 0);
    assert_eq!((s[0], s[2], s[3]), (0x13, (1 << 16) | (1 << 3), 0));
    assert!(t.vps.set_apic_state(1, 0, &s, true).0);
    assert_eq!(t.vps.get_apic_state(1, 0), s);
    t.vps.release();
}

#[test]
fn finalize_refuses_a_stage_b_child_whose_vps_share_an_apic_id() {
    use hv_abi_verus::register::register_name::INITIAL_APIC_ID;
    let mut t = child_b(6);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(create_vp(&mut t, 1, 1, [0x32, 0x33]), Ok(()));
    // CreateVp gave the VPs their indices as their IDs; VP 1 then takes VP 0's.
    assert!(t.vps.set_apic(1, 1, &[(INITIAL_APIC_ID.0, 0)]).0);
    assert_eq!(
        t.finalize_partition(1, Ghost::assume_new()).0,
        Err(Error::Invalid(Reason::Parameter))
    );
    assert_eq!(t.vps.phases[&1], Phase::Setup);
    // Another ID makes them distinct.
    assert!(t.vps.set_apic(1, 1, &[(INITIAL_APIC_ID.0, 7)]).0);
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
}

#[test]
fn a_stage_b_vp_reads_its_apic_registers_from_its_apic_side() {
    use hv_abi_verus::register::register_name::{
        APIC_BASE, CR8, INITIAL_APIC_ID, INTERNAL_ACTIVITY_STATE as ACTIVITY, TSC_DEADLINE,
    };
    let mut t = child_b(6);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(create_vp(&mut t, 1, 1, [0x32, 0x33]), Ok(()));
    // CreateVp gave VP 1 its base without the BSP flag, and its index as its ID. The register
    // page's dirty fields still give the record's registers.
    let names = [APIC_BASE.0, INITIAL_APIC_ID.0, CR8.0, ACTIVITY.0, RAX];
    assert_eq!(
        get_vp_registers(&mut t, 1, 1, &names, &[(RAX, 9)]),
        Ok([0xfee0_0800, 1, 0, 0, 9].to_vec())
    );
    // The record's CR8 doesn't reach the side, whose TPR's class CR8 reads; the side's writes do.
    // The VP's timer is in one-shot mode, as at power-up, so IA32_TSC_DEADLINE reads 0, and a
    // deadline doesn't arm it.
    t.vps.set(1, 1, CR8.0, 3);
    let entries = [(CR8.0, 5), (ACTIVITY.0, 2), (TSC_DEADLINE.0, 1000)];
    assert!(t.vps.set_apic(1, 1, &entries).0);
    assert_eq!(
        get_vp_registers(&mut t, 1, 1, &[CR8.0, ACTIVITY.0, TSC_DEADLINE.0], &[]),
        Ok([5, 2, 0].to_vec())
    );
    // Finalized, the call holds the VP while it reads the side.
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &[APIC_BASE.0, INITIAL_APIC_ID.0], &[]),
        Ok([0xfee0_0900, 0].to_vec())
    );
}

/// Sets registers `pairs` of stage B VP `index` of child `p`, over the register page's dirty
/// fields `dirty`; the call holds no VP once it returns.
fn set_apic_registers(
    t: &mut Table,
    p: u64,
    index: u32,
    pairs: &[(u32, u128)],
    dirty: &[(u32, u128)],
) -> Result<(), Error> {
    dirty_page(t, p, index, dirty);
    let mut page = [0xa5; 4096];
    let r = t.set_apic_registers(p, index, pairs, &mut page, ME, Ghost::assume_new());
    assert!(t.vps.held.is_none());
    r.0
}

#[test]
fn a_stage_b_vp_writes_its_apic_registers_to_its_apic_side_all_or_none() {
    use hv_abi_verus::register::register_name::{CR8, INTERNAL_ACTIVITY_STATE as ACTIVITY};
    let mut t = child_b(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    // The side takes CR8 and the activity, in their order, and the record RAX, over the register
    // page's RCX.
    let pairs = [(CR8.0, 3), (RAX, 1), (CR8.0, 5), (ACTIVITY.0, 1)];
    assert_eq!(
        set_apic_registers(&mut t, 1, 0, &pairs, &[(RCX, 2)]),
        Ok(())
    );
    // The call rewrites the register page, which shows CR8 as the read does: the TPR's class.
    assert_eq!(word_at(&register_page(&t, 1, 0), 376), 5);
    let names = [CR8.0, ACTIVITY.0, RAX, RCX, RBX];
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &names, &[]),
        Ok([5, 1, 1, 2, 0].to_vec())
    );
    // A value that the side refuses, or one that the record can't hold, fails the write whole.
    let invalid = Err(Error::Invalid(Reason::RegisterValue));
    for pairs in [[(RAX, 7), (CR8.0, 0x10)], [(CR8.0, 9), (RBX, INVALID)]] {
        assert_eq!(set_apic_registers(&mut t, 1, 0, &pairs, &[]), invalid);
    }
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &names, &[]),
        Ok([5, 1, 1, 2, 0].to_vec())
    );
    // Only the side's write of the activity changes it: the call doesn't make the VP active.
    assert_eq!(set_apic_registers(&mut t, 1, 0, &[(RBX, 4)], &[]), Ok(()));
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &names, &[]),
        Ok([5, 1, 1, 2, 4].to_vec())
    );
}

#[test]
fn a_stage_b_vp_takes_an_initial_apic_id_only_in_setup() {
    use hv_abi_verus::register::register_name::{APIC_BASE, INITIAL_APIC_ID};
    let mut t = child_b(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(
        set_apic_registers(&mut t, 1, 0, &[(INITIAL_APIC_ID.0, 4)], &[]),
        Ok(())
    );
    let names = [INITIAL_APIC_ID.0, RAX, APIC_BASE.0];
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &names, &[]),
        Ok([4, 0, 0xfee0_0900].to_vec())
    );
    // Once the child is finalized, the call holds the VP, and it refuses the ID with every other
    // pair.
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    assert_eq!(
        set_apic_registers(&mut t, 1, 0, &[(RAX, 8), (INITIAL_APIC_ID.0, 6)], &[]),
        Err(Error::Invalid(Reason::State))
    );
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &names, &[]),
        Ok([4, 0, 0xfee0_0900].to_vec())
    );
    assert_eq!(set_apic_registers(&mut t, 1, 0, &[(RAX, 8)], &[]), Ok(()));
    t.vps.running.insert((1, 0), 3);
    assert_eq!(
        set_apic_registers(&mut t, 1, 0, &[(RAX, 9)], &[]),
        Err(Error::Invalid(Reason::VpState))
    );
    t.vps.running.remove(&(1, 0));
    assert_eq!(
        get_vp_registers(&mut t, 1, 0, &names, &[]),
        Ok([4, 8, 0xfee0_0900].to_vec())
    );
}

#[test]
fn a_stage_b_vps_pic_origin_takes_a_pic_delivery_that_the_earlier_pairs_left() {
    use hv_abi_verus::register::register_name::{
        PENDING_INTERRUPTION as PENDING, PENDING_INTERRUPTION_ORIGIN as ORIGIN,
    };
    let mut t = child_b(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    let read = |t: &Table| [PENDING.0, ORIGIN.0, RAX].map(|n| t.vps.get(1, 0, n));
    let (pic, nmi) = (0x30_0001, 0x2_0005);
    let invalid = Err(Error::Invalid(Reason::RegisterValue));
    // A new VP owes no delivery, so the origin before the pending interruption fails the call.
    assert_eq!(read(&t), [0, 0, 0]);
    let restore = [(ORIGIN.0, 1), (PENDING.0, pic)];
    assert_eq!(set_apic_registers(&mut t, 1, 0, &restore, &[]), invalid);
    // The pending interruption first, then the origin, restores what a save read.
    let restore = [(PENDING.0, pic), (ORIGIN.0, 1)];
    assert_eq!(set_apic_registers(&mut t, 1, 0, &restore, &[]), Ok(()));
    assert_eq!(read(&t), [pic, 1, 0]);
    // Each pair sees what the earlier ones left: the origin alone marks the VP's delivery, which
    // another register's pair keeps, and a later 0 or pending interruption unmarks it.
    for (pairs, origin) in [
        (&[(ORIGIN.0, 1), (RAX, 5)][..], 1),
        (&[(ORIGIN.0, 1), (ORIGIN.0, 0)][..], 0),
        (&[(ORIGIN.0, 1)][..], 1),
        (&[(ORIGIN.0, 1), (PENDING.0, pic)][..], 0),
    ] {
        assert_eq!(set_apic_registers(&mut t, 1, 0, pairs, &[]), Ok(()));
        assert_eq!(read(&t), [pic, origin, 5]);
    }
    // Over a delivery that isn't an external interrupt, or with another value than 0 and 1, the
    // origin fails the call whole.
    for pairs in [[(PENDING.0, nmi), (ORIGIN.0, 1)], [(RAX, 7), (ORIGIN.0, 2)]] {
        assert_eq!(set_apic_registers(&mut t, 1, 0, &pairs, &[]), invalid);
    }
    assert_eq!(read(&t), [pic, 0, 5]);
}

/// GetVpState of the `APIC` state of stage B VP `index` of child `p` into `count` root pages from
/// root page 0x40, with the register page's dirty fields `dirty`: its result, the size that it
/// reports, and the first page as the root then finds it. The call holds no VP once it returns.
fn get_vp_apic_state(
    t: &mut Table,
    p: u64,
    index: u32,
    count: u32,
    dirty: &[(u32, u128)],
) -> (Result<(), Error>, u64, Page) {
    dirty_page(t, p, index, dirty);
    let mut page = [0xa5; 4096];
    let r = t.get_vp_apic_state(p, index, count, 0x40, &mut page, ME, Ghost::assume_new());
    assert!(t.vps.held.is_none());
    let first = t.vps.root.borrow().get(&0x40).copied().unwrap_or([0; 4096]);
    (r.0, r.1, first)
}

/// SetVpState of `APIC` state `s` of stage B VP `index` of child `p` from `count` root pages, the
/// first of which, root page 0x40, holds the state, with the register page's dirty fields `dirty`;
/// the call holds no VP once it returns.
fn set_vp_apic_state(
    t: &mut Table,
    p: u64,
    index: u32,
    count: u32,
    s: &[u32; 44],
    dirty: &[(u32, u128)],
) -> Result<(), Error> {
    dirty_page(t, p, index, dirty);
    let mut first = [0; 4096];
    for (k, word) in s.iter().enumerate() {
        first[4 * k..4 * k + 4].copy_from_slice(&word.to_le_bytes());
    }
    t.vps.root.borrow_mut().insert(0x40, first);
    let (mut page, mut copy) = ([0xa5; 4096], [0xa5; 4096]);
    let pre = Ghost::assume_new();
    let r = t.set_vp_apic_state(p, index, count, 0x40, &mut page, &mut copy, ME, pre);
    assert!(t.vps.held.is_none());
    r.0
}

/// The `APIC` state's dwords at the start of page `first`.
fn apic_state(first: &Page) -> [u32; 44] {
    core::array::from_fn(|k| u32::from_le_bytes(first[4 * k..4 * k + 4].try_into().unwrap()))
}

#[test]
fn a_stage_b_vps_apic_state_reads_from_its_apic_side_into_the_first_page() {
    let mut t = child_b(3);
    assert_eq!(create_vp(&mut t, 1, 2, [0x30, 0x31]), Ok(()));
    // A VMM can size and read the state before finalization, including an asserted NMI.
    let (r, n, first) = get_vp_apic_state(&mut t, 1, 2, 0, &[]);
    assert_eq!((r, n), (Err(Error::Invalid(Reason::Buffer)), 176));
    assert_eq!(first, [0; 4096]);
    t.vps.assert(1, 2, 2, ME);
    let (r, n, first) = get_vp_apic_state(&mut t, 1, 2, 1, &[]);
    let s = apic_state(&first);
    assert_eq!((r, n, s[0], s[21]), (Ok(()), 176, 2 << 24, 4));
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // The NMI and vector 30h pend. The state's dwords start the first page, in xAPIC mode with the
    // VP's index as its ID, and the page's other bytes stay as the root left them.
    t.vps.events.insert((1, 2), [2, 0x30].into());
    t.vps.root.borrow_mut().insert(0x40, [0x5a; 4096]);
    let (r, n, first) = get_vp_apic_state(&mut t, 1, 2, 1, &[(RAX, 1)]);
    assert_eq!((r, n), (Ok(()), 176));
    let s = apic_state(&first);
    assert_eq!(
        (s[0], s[1], s[21], s[22]),
        (2 << 24, 0x0005_0014, 4, 1 << 16)
    );
    assert_eq!(first[176..], [0x5a; 4096 - 176]);
    // A register page with a reserved dirty bit fails the call, which writes no page.
    let mut reserved = page_of(&[]);
    reserved[4] |= 1 << 5;
    t.vps.register_pages.get_mut().insert((1, 2), reserved);
    let mut page = [0; 4096];
    let r = t.get_vp_apic_state(1, 2, 1, 0x50, &mut page, ME, Ghost::assume_new());
    assert_eq!((r.0, r.1), (Err(Error::Invalid(Reason::Parameter)), 176));
    assert!(!t.vps.root.borrow().contains_key(&0x50));
    // A VP that runs fails as the call's validity says.
    t.vps.running.insert((1, 2), 3);
    assert_eq!(
        get_vp_apic_state(&mut t, 1, 2, 1, &[]).0,
        Err(Error::Invalid(Reason::VpState))
    );
}

#[test]
fn a_stage_b_vps_apic_state_restores_through_its_apic_side_over_the_register_page() {
    let mut t = child_b(3);
    assert_eq!(create_vp(&mut t, 1, 2, [0x30, 0x31]), Ok(()));
    let mut setup = t.vps.get_apic_state(1, 2);
    setup[21] = 4;
    assert_eq!(
        set_vp_apic_state(&mut t, 1, 2, 0, &setup, &[]),
        Err(Error::Invalid(Reason::Buffer))
    );
    assert_eq!(
        set_vp_apic_state(&mut t, 1, 2, 1, &[0; 44], &[(ES, INVALID)]),
        Err(Error::Invalid(Reason::Parameter))
    );
    assert_eq!(
        set_vp_apic_state(&mut t, 1, 2, 1, &setup, &[(ES, INVALID)]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    assert!(register_page(&t, 1, 2) == page_of(&[(ES, INVALID)]));
    assert_eq!(t.vps.get_apic_state(1, 2)[21], 0);
    assert_eq!(
        set_vp_apic_state(&mut t, 1, 2, 1, &setup, &[(RAX, 8)]),
        Ok(())
    );
    assert_eq!(t.vps.get_apic_state(1, 2), setup);
    assert_eq!(word_at(&register_page(&t, 1, 2), 8), 8);
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    t.vps.events.insert((1, 2), [0x30].into());
    let (r, _, first) = get_vp_apic_state(&mut t, 1, 2, 1, &[]);
    assert_eq!(r, Ok(()));
    // The state that the VMM restores has vector 40h pending in place of 30h.
    let mut s = apic_state(&first);
    (s[22], s[23]) = (0, 1);
    assert_eq!(
        set_vp_apic_state(&mut t, 1, 2, 0, &s, &[]),
        Err(Error::Invalid(Reason::Buffer))
    );
    // A state that the VP's APIC can't hold, another ID's, fails before the register page's
    // fields; a state that it can hold, with a field that the VP can't, fails whole.
    let mut other = s;
    other[0] = 3 << 24;
    assert_eq!(
        set_vp_apic_state(&mut t, 1, 2, 1, &other, &[(ES, INVALID)]),
        Err(Error::Invalid(Reason::Parameter))
    );
    assert_eq!(
        set_vp_apic_state(&mut t, 1, 2, 1, &s, &[(ES, INVALID)]),
        Err(Error::Invalid(Reason::RegisterValue))
    );
    let pending: Vec<u32> = t.vps.events[&(1, 2)].iter().copied().collect();
    assert_eq!(pending, [0x30]);
    // The state's IRR replaces the VP's pending vectors, and the VP takes the page's fields. The
    // page then shows the VP's state, with no field dirty, and the call reads the state back.
    assert_eq!(set_vp_apic_state(&mut t, 1, 2, 1, &s, &[(RAX, 1)]), Ok(()));
    let pending: Vec<u32> = t.vps.events[&(1, 2)].iter().copied().collect();
    assert_eq!(pending, [0x40]);
    let page = register_page(&t, 1, 2);
    assert_eq!(page[4..8], [0; 4]);
    assert_eq!(word_at(&page, 8), 1);
    let (r, _, first) = get_vp_apic_state(&mut t, 1, 2, 1, &[]);
    assert_eq!((r, apic_state(&first)), (Ok(()), s));
}
