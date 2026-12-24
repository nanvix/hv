// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use core::sync::atomic::AtomicBool;
use hv_hwspec::svm::exit::VMEXIT_HLT;
use hv_virt::flush::Flush;
use vstd::prelude::{Ghost, Tracked};

use super::Runner;
use crate::asid::{Pool, Tag};
use crate::block::{Block, GuestBits};
use crate::caps::discover;
use crate::cpu::{Cpu, Mitigations};
use crate::filter::{Filter, Maps};
use crate::fixtures::{KEPT, NPT};
use crate::vmcb::Vmcb;

/// The nested roots and the VP tag of the blocks that the tests run.
const ROOT: u64 = 0x1000;
const OTHER: u64 = 0x2000;
const VP: u64 = 1;

/// Processor 3, as `cpu::enable` leaves it, with no mitigations.
fn cpu() -> Cpu {
    static NONE: AtomicBool = AtomicBool::new(false);
    let caps = discover(&NPT).unwrap();
    let asids = Pool::new(3, caps.svm().nasid - 1);
    let mitigations = Mitigations {
        spec_ctrl: None,
        clear_divider: false,
        verw: false,
        fill_rsb: false,
        ibpb: false,
        verw_selector: 0,
    };
    Cpu {
        caps,
        hsave: 0x1000,
        mitigations,
        times_set: Ghost::assume_new(),
        asids,
        flush_request: &NONE,
        r_init: true,
    }
}

/// A runner of processor `cpu`, which runs no guest in the tests.
fn runner(cpu: Cpu) -> Runner<()> {
    // SAFETY: no test runs a guest.
    unsafe { Runner::new(cpu, (), 0x3000, None, None) }
}

/// A block over a VMCB that the test leaks.
fn block() -> Block {
    // SAFETY: a VMCB is integers, for which zero is a value.
    let page = Box::into_raw(Box::new(unsafe { core::mem::zeroed::<Vmcb>() }));
    // SAFETY: the maps are integers too.
    let maps: &'static Maps = Box::leak(Box::new(unsafe { core::mem::zeroed::<Maps>() }));
    // SAFETY: no processor reads the maps.
    let filter = unsafe { Filter::new(maps, 0x10_0000, KEPT) };
    let bits = GuestBits {
        spec_ctrl: 7,
        efer: 0xd01,
    };
    Block::new(
        page as u64,
        page,
        Tracked::assume_new(),
        &filter,
        false,
        false,
        bits,
    )
}

/// Runs a block that last held `tag`, with nested root `root`, on `r`'s processor, as the entry
/// path does, and returns the VMRUN's ASID and TLB_CONTROL.
fn run(r: &mut Runner<()>, tag: &mut Tag, root: u64) -> (u32, u8) {
    let a = r.cpu.assign(tag, root, VP, Tracked::assume_new());
    r.cpu.exited(a, VMEXIT_HLT, Tracked::assume_new());
    (a.asid, a.tlb_control)
}

#[test]
fn clearing_a_block_that_isnt_current_leaves_the_current_one() {
    let mut r = runner(cpu());
    let (mut a, mut b) = (block(), block());
    r.place(&mut a);
    assert_eq!(r.current, Some(a.pa()));
    r.place(&mut b);
    assert_eq!(r.current, Some(b.pa()));
    r.release(&mut a);
    assert_eq!(r.current, Some(b.pa()));
    r.release(&mut b);
    assert_eq!(r.current, None);
}

#[test]
fn the_first_vmrun_after_a_new_runner_flushes_every_asid() {
    let mut cpu = cpu();
    let mut tag = Tag::stale();
    // The processor has run a guest already, whose VMRUN took the flush that `enable` left owed.
    let a = cpu.assign(&mut tag, ROOT, VP, Tracked::assume_new());
    cpu.exited(a, VMEXIT_HLT, Tracked::assume_new());
    let mut r = runner(cpu);
    assert_eq!(run(&mut r, &mut tag, ROOT), (1, 1));
    assert_eq!(run(&mut r, &mut tag, ROOT), (1, 0));
}

#[test]
fn a_flush_retires_only_the_asids_that_it_names() {
    let mut r = runner(cpu());
    let (mut mine, mut other) = (Tag::stale(), Tag::stale());
    assert_eq!(run(&mut r, &mut mine, ROOT), (1, 1));
    assert_eq!(run(&mut r, &mut other, OTHER), (2, 0));
    // The partition's block takes a fresh ASID at once, the other keeps its own, and nothing
    // needs a flush of every ASID.
    r.retire(Flush::Partition(ROOT));
    assert_eq!(run(&mut r, &mut mine, ROOT), (3, 0));
    assert_eq!(run(&mut r, &mut other, OTHER), (2, 0));
    // A flush of everything starts a new generation, whose first VMRUN flushes every ASID.
    r.retire(Flush::All);
    assert_eq!(run(&mut r, &mut other, OTHER), (1, 1));
}

#[test]
fn a_processor_given_back_keeps_its_state_and_its_next_runner_flushes_every_asid() {
    let mut r = runner(cpu());
    let m = Mitigations {
        spec_ctrl: None,
        clear_divider: true,
        verw: true,
        fill_rsb: true,
        ibpb: true,
        verw_selector: 0x10,
    };
    // SAFETY: the mitigations hold no IA32_SPEC_CTRL value, so nothing writes the MSR.
    unsafe { r.set_mitigations(m) };
    let mut tag = Tag::stale();
    assert_eq!(run(&mut r, &mut tag, ROOT), (1, 1));
    assert_eq!(run(&mut r, &mut tag, ROOT), (1, 0));
    let cpu = r.into_cpu();
    assert_eq!(
        (cpu.index(), cpu.hsave(), cpu.mitigations()),
        (3, 0x1000, m)
    );
    // The block's ASID is the old runner's: the next runner's first VMRUN flushes every ASID.
    let mut r = runner(cpu);
    assert_eq!(run(&mut r, &mut tag, ROOT), (1, 1));
}
