// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use core::sync::atomic::AtomicBool;
use hv_hwspec::svm::exit::VMEXIT_HLT;
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Owned, Reg, Segment as Name};
use vstd::prelude::{Ghost, Tracked};

use crate::asid::{Assigned, Pool};
use crate::block::{Block, GuestBits};
use crate::caps::discover;
use crate::cpu::{Cpu, Mitigations};
use crate::filter::{Filter, Maps};
use crate::fixtures::{KEPT, NPT};
use crate::vmcb::{Segment, Vmcb};

/// A block in 64-bit mode at RIP 0x1000, over a VMCB that the test leaks, and the VMCB.
fn block() -> (Block, *mut Vmcb) {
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
    let mut b = Block::new(
        page as u64,
        page,
        Tracked::assume_new(),
        &filter,
        false,
        false,
        bits,
    );
    for (r, v) in [
        (Reg::Efer, 0x500),
        (Reg::Cr0, 0x8000_0011),
        (Reg::Cr4, 0x20),
        (Reg::Attributes(Name::Cs), 0x209b),
        (Reg::Rip, 0x1000),
        (Reg::Gpr(3), 7),
    ] {
        b.set_reg(r, v);
    }
    (b, page)
}

#[test]
fn a_block_put_back_reads_as_it_did_at_its_snapshot() {
    let (mut b, page) = block();
    let s = b.snapshot();
    // What an entry and a run change: the entry's record, RIP, a general register that the
    // trampoline brings back, and what #VMEXIT writes in the VMCB.
    b.note_entry(true);
    b.set_reg(Reg::Rip, 0x2000);
    b.set_reg(Reg::Gpr(3), 9);
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe {
        (*page).control.exit_code = 0x7b;
        (*page).control.exit_info2 = 0x1002;
        (*page).save.rax = 5;
        (*page).save.cr2 = 0xdead_0000;
    }
    b.put_back(&s, Ghost::assume_new());
    assert_eq!((b.reg(Reg::Rip), b.reg(Reg::Gpr(3))), (0x1000, 7));
    assert_eq!((b.reg(Reg::Gpr(0)), b.reg(Reg::Cr2)), (0, 0));
    assert!(!b.kicked());
    // SAFETY: as above.
    let c = unsafe { (*page).control };
    assert_eq!((c.exit_code, c.exit_info2), (0, 0));
}

#[test]
fn settle_gives_what_a_run_left_the_forms_that_hv_keeps_it_in() {
    let (mut b, page) = block();
    let s = b.snapshot();
    // What a run may leave in the bits that the processor doesn't hold, and in the bytes that
    // the APM names without saying what writes them.
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe {
        let v = &mut *page;
        v.save.es = Segment {
            selector: 0x10,
            attributes: 0xf093,
            limit: 0xffff_ffff,
            base: 0xdead_0000_0000_1000,
        };
        v.save.fs.base = 0xffff_8000_0000_0000;
        v.save.ss.attributes = 0x0093;
        v.save.cpl = 0x80;
        v.save.gdtr = Segment {
            selector: 7,
            attributes: 0x93,
            limit: 0x1_ffff,
            base: 0x5000,
        };
        v.save.sysenter_cs = 0xffff_0010;
        v.save.sysenter_esp = 0x1234_5678_9abc_def0;
        v.save.efer = 0x500;
        v.save.rflags = 0x8000_0000_0002_8228;
        v.control.reserved_0e0[0x90] = 1;
        v.control.reserved_0e0[0x9f] = 2;
    }
    assert!(b.settle(&s, Ghost::assume_new()));
    // SAFETY: as above.
    let v = unsafe { &*page };
    // ES keeps the bits that the processor holds, and takes S, A, and G in the others; its base
    // keeps bits 31:0. FS's base, which the processor holds in full, stays.
    assert_eq!((v.save.es.attributes, v.save.es.base), (0x893, 0x1000));
    assert_eq!(v.save.fs.base, 0xffff_8000_0000_0000);
    // The CPL field's two bits are the CPL, and SS's DPL gives it back.
    assert_eq!((v.save.cpl, (v.save.ss.attributes >> 5) & 3), (0, 0));
    assert_eq!(
        (
            v.save.gdtr.selector,
            v.save.gdtr.attributes,
            v.save.gdtr.limit
        ),
        (0, 0, 0xffff)
    );
    assert_eq!(
        (v.save.sysenter_cs, v.save.sysenter_esp),
        (0x10, 0x9abc_def0)
    );
    assert_eq!(v.save.efer, 0x1500);
    // RFLAGS keeps IF, its fixed bits take the values that they read as (bit 1 set, and bits 3, 5,
    // 15, and 63 clear), and VM goes, which long mode ignores, so the entry checks accept it again.
    assert_eq!(v.save.rflags, 0x202);
    assert!(v.control.reserved_0e0.iter().all(|&x| x == 0));
    // The view reads what it read of what the processor holds.
    assert_eq!((b.reg(Reg::Cr0), b.reg(Reg::Efer)), (0x8000_0011, 0x500));
}

#[test]
fn settle_keeps_vm_in_virtual_8086_mode() {
    let (mut b, page) = block();
    let s = b.snapshot();
    // A run that left the guest in virtual-8086 mode: protected mode outside long mode, with VM.
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe {
        let v = &mut *page;
        v.save.cr0 = 0x11;
        v.save.efer = 0x1000;
        v.save.rflags = 0x2_0202;
    }
    let _ = b.settle(&s, Ghost::assume_new());
    // SAFETY: as above.
    assert_eq!(unsafe { (*page).save.rflags }, 0x2_0202);
}

#[test]
fn settle_tells_whether_a_run_kept_the_bits_of_cr0_that_hv_owns() {
    let (mut b, page) = block();
    let owned = Owned {
        mask: 0x2000_0000,
        shadow: 0,
    };
    b.set_cr_ownership(owned, Owned { mask: 0, shadow: 0 });
    let s = b.snapshot();
    // A run that changes a bit that hv doesn't own is one to keep.
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe { (*page).save.cr0 = 0x8000_0013 };
    assert!(b.settle(&s, Ghost::assume_new()));
    // One that changes CR0.NW, which hv owns, isn't.
    // SAFETY: as above.
    unsafe { (*page).save.cr0 = 0xa000_0011 };
    assert!(!b.settle(&s, Ghost::assume_new()));
}

/// Processor 0, as `cpu::enable` leaves it, with no mitigations.
fn cpu() -> Cpu {
    static NONE: AtomicBool = AtomicBool::new(false);
    let caps = discover(&NPT).unwrap();
    let asids = Pool::new(0, caps.svm().nasid - 1);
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

/// What `cpu` gives block `b`'s next VMRUN.
fn assign(b: &mut Block, cpu: &mut Cpu) -> Assigned {
    b.assign_asid(cpu, Tracked::assume_new())
}

#[test]
fn a_block_that_asked_for_a_fresh_asid_takes_one_once() {
    let (mut b, _) = block();
    let mut cpu = cpu();
    let first = assign(&mut b, &mut cpu);
    cpu.exited(first, VMEXIT_HLT, Tracked::assume_new());
    assert_eq!(assign(&mut b, &mut cpu).asid, first.asid);
    // An instruction that hv completed would have flushed the guest's TLB.
    b.flush_asid_on_entry();
    let fresh = assign(&mut b, &mut cpu);
    assert_ne!(fresh.asid, first.asid);
    assert!(!b.asid_flush());
    assert_eq!(assign(&mut b, &mut cpu).asid, fresh.asid);
}

#[test]
fn a_block_that_gave_up_its_asid_takes_a_fresh_one() {
    let (mut b, _) = block();
    let mut cpu = cpu();
    let first = assign(&mut b, &mut cpu);
    cpu.exited(first, VMEXIT_HLT, Tracked::assume_new());
    // A run that the run path put back may have cached translations of the discarded state.
    b.give_up_asid();
    let fresh = assign(&mut b, &mut cpu);
    assert_ne!(fresh.asid, first.asid);
    assert_eq!(assign(&mut b, &mut cpu).asid, fresh.asid);
}
