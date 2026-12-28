// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's register mapping over virt-arch-abstraction's mock block: each register that
//! v0 knows reads back from a record as it was written, or as the reset state has it.

#[path = "../../hv-virt/tests/mock/mod.rs"]
#[allow(dead_code)]
mod mock;

use std::mem::MaybeUninit;

use hv_abi_verus::register::register_name as name;
use hv_hypercall::page::Page;
use hv_partition::ports::{HostRam, Stores};
use hv_spec::prim::{Gfn, Mapping};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::guest::{CHILD_CR0, CHILD_CR4, Owned, Reg, Segment};
use hv_vp::directory::Records;
use hv_vp::record::{CpuidTable, Record};
use hv_vp::signal::child;
use hv_vp::switch::ChildFilter;
use hv_vp::tags::own_vp_tag;
use hv_vp::vps::blocks::Blocks;
use hv_vp::vps::regs::{build, read, write};
use vstd::prelude::{Ghost, Map, Tracked};
use vstd::raw_ptr::PointsTo;

use mock::Block;

/// Test records: their areas at their addresses on the heap. A stop panics.
struct Heap;

impl Records<Record<Block>> for Heap {
    fn exec_page<T>(frame: u64) -> *mut T {
        frame as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

/// Host RAM, which the register mapping never reads.
struct NoRam;

impl HostRam for NoRam {
    fn load_ram(&self, _: u64, _: Ghost<Map<Gfn, Mapping>>, _: Ghost<u64>) -> u64 {
        unreachable!()
    }
}

/// Test CPUs, which force no exit on, and whose fresh blocks hold leftovers in registers that the
/// reset state sets.
impl Blocks<Block> for Heap {
    fn child_filter() -> ChildFilter {
        ChildFilter { spec_ctrl: true }
    }

    unsafe fn fresh(region: u64) -> Block {
        let mut b = Block::for_child(region, Self::forced());
        b.set_filter(&mock::Filter::build(&Self::child_filter()));
        for r in [
            Reg::Rip,
            Reg::Gpr(2),
            Reg::Dr6,
            Reg::Selector(Segment::Cs),
            Reg::Base(Segment::Tr),
            Reg::GdtrLimit,
        ] {
            b.set_reg(r, 0x1234);
        }
        b.set_blocking(true, true);
        b
    }

    fn retire(_: Block) {}

    fn forced() -> Intercepts {
        Intercepts {
            external_interrupt: false,
            nmi: false,
            hlt: false,
            mwait: false,
            monitor: false,
            pause: false,
            wbinvd: false,
            rdpmc: false,
            cr8: false,
            exceptions: 0,
        }
    }

    fn read_root(_: u64, _: &mut Page) {
        unreachable!()
    }

    unsafe fn write_root(_: u64, _: &[u8]) {
        unreachable!()
    }

    unsafe fn write_root_word(_: &mut Stores, _: usize, _: u64) {
        unreachable!()
    }

    fn hypercall_instruction() -> [u8; 3] {
        unreachable!()
    }

    fn cpuid(_: u32, _: u32) -> [u32; 4] {
        [0; 4]
    }

    fn tsc() -> u64 {
        0
    }

    fn kick_runner(_: usize) {
        unreachable!()
    }

    fn defer_tsc_rearms(words: &[u64], _: hv_vp::directory::rearm::RearmCpus) {
        assert!(words.iter().all(|&word| word == 0));
    }

    type Ram = NoRam;

    fn ram() -> NoRam {
        NoRam
    }

    fn stop() {
        panic!("hv stops");
    }
}

/// A new child VP's record, whose XSAVE area's XSTATE_BV is `bv`, and whose XMM registers hold
/// their number in each byte.
fn record(bv: u8) -> Record<Block> {
    let intercepts = Intercepts {
        external_interrupt: true,
        nmi: true,
        hlt: true,
        mwait: true,
        monitor: true,
        pause: false,
        wbinvd: false,
        rdpmc: true,
        cr8: true,
        exceptions: 0,
    };
    let mut block = Block::for_child(0x1000, intercepts);
    let owned = |mask| Owned { mask, shadow: 0 };
    block.set_cr_ownership(owned(CHILD_CR0), owned(CHILD_CR4));
    let area: &'static mut [u8; 4096] = Box::leak(Box::new([0; 4096]));
    for (k, byte) in area[160..416].iter_mut().enumerate() {
        *byte = (k / 16) as u8;
    }
    area[512] = bv;
    let xsave = area.as_mut_ptr() as u64;
    Record::new(
        block,
        Tracked::assume_new(),
        [0; 2],
        xsave,
        Tracked::assume_new(),
        0,
        Tracked::assume_new(),
        false,
    )
}

fn set(rec: &mut Record<Block>, n: u32, value: u128) -> u128 {
    write::<Block, Heap>(rec, n, value);
    read::<Block, Heap>(rec, n)
}

#[test]
fn registers_read_back_as_written() {
    let mut rec = record(2);
    let cases: [(u32, u128); 12] = [
        (name::RAX.0, 0x1234_5678_9abc_def0),
        (name::RFLAGS.0, 0x202),
        (name::CR3.0, 0x10_0000),
        (name::DR7.0, 0x400),
        (name::EFER.0, 0xd01),
        (name::LSTAR.0, 0xffff_8000_0000_1000),
        (name::MTRR_FIX64K_00000.0, 0x0606_0606_0606_0606),
        (name::CR8.0, 0xf),
        (name::XFEM.0, 0x7),
        (name::INTERRUPT_STATE.0, 3),
        (name::CS.0, 0xa09b_0008_ffff_ffff_0000_0000_0000_0000),
        (name::GDTR.0, 0xffff_8000_0000_1000_007f_0000_0000_0000),
    ];
    for (n, value) in cases {
        assert_eq!(set(&mut rec, n, value), value, "register {n:#x}");
    }
}

#[test]
fn hv_keeps_the_control_bits_that_it_owns() {
    let mut rec = record(2);
    assert_eq!(set(&mut rec, name::CR0.0, 0x8000_0031), 0x8000_0031);
    let actual = rec.block.reg(Reg::Cr0);
    assert_eq!(
        actual & 0x6000_0000,
        0,
        "the child runs with CD and NW clear"
    );
    assert_eq!(actual & 0x20, 0x20, "and with NE set");
    assert_eq!(set(&mut rec, name::CR0.0, 0x6000_0010), 0x6000_0010);
    assert_eq!(rec.block.reg(Reg::Cr0) & 0x6000_0000, 0);
    assert_eq!(set(&mut rec, name::CR4.0, 0x6a0), 0x6a0);
    assert_eq!(
        rec.block.reg(Reg::Cr4) & 0x2000,
        0x2000,
        "the child runs with VMXE"
    );
}

#[test]
fn an_xmm_write_brings_sse_into_its_initial_state() {
    let mut rec = record(2);
    assert_eq!(set(&mut rec, name::XMM0.0 + 3, 0xabcd), 0xabcd);
    assert_eq!(
        read::<Block, Heap>(&rec, name::XMM0.0 + 4),
        0x0404_0404_0404_0404_0404_0404_0404_0404
    );
    let mut rec = record(0);
    assert_eq!(read::<Block, Heap>(&rec, name::XMM0.0 + 4), 0);
    assert_eq!(set(&mut rec, name::XMM0.0 + 3, 0xabcd), 0xabcd);
    assert_eq!(
        read::<Block, Heap>(&rec, name::XMM0.0 + 4),
        0,
        "the other XMMs are zeros"
    );
}

#[test]
fn pending_events_read_back_as_written() {
    let mut rec = record(2);
    let int3 = 0x3_002d;
    assert_eq!(set(&mut rec, name::PENDING_INTERRUPTION.0, int3), int3);
    assert_eq!(
        rec.redo,
        Some(Injection::Software {
            vector: 3,
            insn_len: 1,
            exception: true
        })
    );
    let fault = 0x2_000e_0017;
    assert_eq!(set(&mut rec, name::PENDING_INTERRUPTION.0, fault), fault);
    assert_eq!(set(&mut rec, name::PENDING_INTERRUPTION.0, 0), 0);
    assert_eq!(rec.redo, None);
    let page_fault = 0xdead_b000_0000_0002_000e_0101;
    assert_eq!(
        set(&mut rec, name::PENDING_EVENT0.0, page_fault),
        page_fault
    );
    assert_eq!(rec.event0, page_fault);
}

#[test]
fn registers_that_v0_holds_at_zero_read_as_zero() {
    let mut rec = record(2);
    assert_eq!(set(&mut rec, name::TSC_DEADLINE.0, 0), 0);
    assert_eq!(read::<Block, Heap>(&rec, 0x9999), 0);
}

/// A segment register's value in hv-abi's `SegmentRegister` format.
fn segment(base: u64, limit: u32, selector: u16, attributes: u16) -> u128 {
    base as u128 | (limit as u128) << 64 | (selector as u128) << 96 | (attributes as u128) << 112
}

#[test]
fn a_new_vp_reads_its_reset_state() {
    let xsave = Box::leak(Box::new([0xff_u8; 4096])).as_mut_ptr() as u64;
    let cpuid = Box::leak(Box::new(MaybeUninit::<CpuidTable>::uninit())).as_mut_ptr() as u64;
    // SAFETY: the test owns the block's frame.
    let rec = unsafe {
        build::<Block, Heap>(
            0x2000,
            (0x3000, Tracked::assume_new()),
            true,
            1,
            5,
            [7, 8],
            xsave,
            Tracked::assume_new(),
            cpuid,
            Tracked::assume_new(),
            None,
        )
    };
    let cases: [(u32, u128); 20] = [
        (name::RIP.0, 0xfff0),
        (name::RFLAGS.0, 2),
        (name::RDX.0, 0),
        (name::R15.0, 0),
        (name::CR0.0, 0x6000_0010),
        (name::CR4.0, 0),
        (name::DR6.0, 0xffff_0ff0),
        (name::DR7.0, 0x400),
        (name::EFER.0, 0),
        (name::PAT.0, 0x0007_0406_0007_0406),
        (name::CS.0, segment(0xffff_0000, 0xffff, 0xf000, 0x9b)),
        (name::SS.0, segment(0, 0xffff, 0, 0x93)),
        (name::LDTR.0, segment(0, 0xffff, 0, 0x82)),
        (name::TR.0, segment(0, 0xffff, 0, 0x8b)),
        (name::GDTR.0, 0xffff << 48),
        (name::INTERRUPT_STATE.0, 0),
        (name::XFEM.0, 1),
        (name::XMM0.0, 0),
        (name::XMM0.0 + 15, 0),
        (name::PENDING_EVENT0.0, 0),
    ];
    for (n, value) in cases {
        assert_eq!(read::<Block, Heap>(&rec, n), value, "register {n:#x}");
    }
    assert_eq!(rec.run_page, [7, 8]);
    assert_eq!(rec.redo, None);
    assert_eq!(rec.block.vp_tag(), own_vp_tag(1, 5));
    assert_eq!(
        rec.last_cpu, None,
        "no CPU's translations under the tag are current for a new VP"
    );
}

/// What a record reads, by name, for each register that INIT writes, and for two that it keeps.
fn reads(rec: &Record<Block>) -> Vec<(u32, u128)> {
    let names = (name::RAX.0..=name::RFLAGS.0)
        .chain(name::ES.0..=name::TR.0)
        .chain(name::CR0.0..=name::CR8.0)
        .chain(name::DR0.0..=name::DR7.0)
        .chain([name::IDTR.0, name::GDTR.0, name::EFER.0])
        .chain(name::PENDING_INTERRUPTION.0..=name::PENDING_EVENT0.0)
        .chain([
            name::PENDING_DEBUG_EXCEPTION.0,
            name::LSTAR.0,
            name::XMM0.0 + 3,
        ]);
    names.map(|n| (n, read::<Block, Heap>(rec, n))).collect()
}

#[test]
fn a_childs_init_and_sipi_write_their_states_and_restore_takes_them_back() {
    let mut rec = record(2);
    let cases: [(u32, u128); 9] = [
        (name::RAX.0, 0x1234),
        (name::CR0.0, 0xe000_0031),
        (name::CR3.0, 0x10_0000),
        (name::CR4.0, 0x6a0),
        (name::EFER.0, 0xd01),
        (name::LSTAR.0, 0xffff_8000_0000_1000),
        (name::CS.0, segment(0, 0xffff_ffff, 8, 0xa09b)),
        (name::INTERRUPT_STATE.0, 3),
        (name::PENDING_INTERRUPTION.0, 0x30_0001),
    ];
    for (n, value) in cases {
        write::<Block, Heap>(&mut rec, n, value);
    }
    rec.redo_pic = true;
    let (before, cr0, cr4) = (
        reads(&rec),
        rec.block.reg(Reg::Cr0),
        rec.block.reg(Reg::Cr4),
    );
    let saved = child::save::<Block, Heap>(&rec);
    child::init::<Block, Heap>(&mut rec, 0x806c1);
    let after: [(u32, u128); 14] = [
        (name::RAX.0, 0),
        (name::RDX.0, 0x806c1),
        (name::RIP.0, 0xfff0),
        (name::RFLAGS.0, 2),
        (name::CR0.0, 0x6000_0010),
        (name::CR3.0, 0),
        (name::CR4.0, 0),
        (name::EFER.0, 0),
        (name::CS.0, segment(0xffff_0000, 0xffff, 0xf000, 0x9b)),
        (name::TR.0, segment(0, 0xffff, 0, 0x8b)),
        (name::INTERRUPT_STATE.0, 0),
        (name::PENDING_INTERRUPTION.0, 0),
        (name::LSTAR.0, 0xffff_8000_0000_1000),
        (name::XMM0.0 + 3, 0x0303_0303_0303_0303_0303_0303_0303_0303),
    ];
    for (n, value) in after {
        assert_eq!(read::<Block, Heap>(&rec, n), value, "register {n:#x}");
    }
    assert_eq!((rec.redo, rec.redo_pic), (None, false));
    assert_eq!(
        rec.block.reg(Reg::Cr0) & 0x6000_0000,
        0,
        "the child runs with CD and NW clear"
    );
    child::start::<Block, Heap>(&mut rec, 0x9a);
    assert_eq!(
        read::<Block, Heap>(&rec, name::CS.0),
        segment(0x9_a000, 0xffff, 0x9a00, 0x9b)
    );
    assert_eq!(read::<Block, Heap>(&rec, name::RIP.0), 0);
    assert_eq!(read::<Block, Heap>(&rec, name::RDX.0), 0x806c1);
    child::restore::<Block, Heap>(&mut rec, &saved, Ghost::assume_new());
    assert_eq!(reads(&rec), before);
    assert_eq!(
        (rec.block.reg(Reg::Cr0), rec.block.reg(Reg::Cr4)),
        (cr0, cr4)
    );
    let redo = Some(Injection::Interrupt { vector: 0x30 });
    assert_eq!((rec.redo, rec.redo_pic), (redo, true));
}
