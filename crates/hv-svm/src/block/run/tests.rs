// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_hwspec::svm::exit::VMEXIT_HLT;
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Owned, Reg, Segment as Name};
use vstd::prelude::{Ghost, Tracked};

use crate::asid::Assigned;
use crate::block::{Block, GuestBits};
use crate::cpu::Cpu;
use crate::filter::{Filter, Maps};
use crate::fixtures::{KEPT, handle};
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
        handle(),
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

/// What `cpu` gives block `b`'s next VMRUN.
fn assign(b: &mut Block, cpu: &mut Cpu) -> Assigned {
    b.assign_asid(cpu, Tracked::assume_new())
}

/// Whether block `b`, which runs once on a processor, gets a fresh ASID there once `change` has
/// changed it, and then keeps that one.
fn takes_a_fresh_asid(b: &mut Block, change: impl FnOnce(&mut Block)) -> bool {
    let mut cpu = Cpu::enabled(0);
    let first = assign(b, &mut cpu);
    cpu.exited(first, VMEXIT_HLT, Tracked::assume_new());
    assert_eq!(assign(b, &mut cpu).asid, first.asid);
    change(b);
    let next = assign(b, &mut cpu);
    assert_eq!(assign(b, &mut cpu).asid, next.asid);
    next.asid != first.asid
}

#[test]
fn a_change_of_the_guests_paging_takes_a_fresh_asid_where_hv_must_flush() {
    // PG, WP, NE, MP, and PE; PCIDE, PGE, and PAE; and NXE, LMA, LME, and SCE.
    let (cr0, cr3, cr4, efer) = (0x8001_0033, 0x1000, 0x2_00a0, 0xd01);
    // PG, CD, NW, and WP; CR3; PGE, PAE, and PSE, PKE set, and PCIDE cleared; NXE, LMA, and LME.
    let flushes = [
        (Reg::Cr0, cr0 ^ 1 << 31),
        (Reg::Cr0, cr0 ^ 1 << 30),
        (Reg::Cr0, cr0 ^ 1 << 29),
        (Reg::Cr0, cr0 ^ 1 << 16),
        (Reg::Cr3, 0x2000),
        (Reg::Cr4, cr4 ^ 0x80),
        (Reg::Cr4, cr4 ^ 0x20),
        (Reg::Cr4, cr4 ^ 0x10),
        (Reg::Cr4, cr4 | 1 << 22),
        (Reg::Cr4, cr4 & !(1 << 17)),
        (Reg::Efer, efer ^ 0x800),
        (Reg::Efer, efer ^ 0x400),
        (Reg::Efer, efer ^ 0x100),
    ];
    // The same values; TS, NE, and AM; OSXSAVE; SCE; and registers that translate nothing.
    let keeps = [
        (Reg::Cr0, cr0),
        (Reg::Cr3, cr3),
        (Reg::Cr4, cr4),
        (Reg::Efer, efer),
        (Reg::Cr0, cr0 ^ (1 << 3 | 1 << 5 | 1 << 18)),
        (Reg::Cr4, cr4 ^ 1 << 18),
        (Reg::Efer, efer ^ 1),
        (Reg::Cr2, 0x5000),
        (Reg::Rflags, 0x202),
    ];
    let cases = flushes.map(|c| (c, true)).into_iter();
    for ((r, v), fresh) in cases.chain(keeps.map(|c| (c, false))) {
        let (mut b, _) = block();
        for (r, v) in [
            (Reg::Cr0, cr0),
            (Reg::Cr3, cr3),
            (Reg::Cr4, cr4),
            (Reg::Efer, efer),
        ] {
            b.set_reg(r, v);
        }
        let took = takes_a_fresh_asid(&mut b, |b| b.set_reg(r, v));
        assert_eq!(took, fresh, "{r:?} = {v:#x}");
    }
    // PKE cleared and PCIDE set need no flush.
    let (mut b, _) = block();
    b.set_reg(Reg::Cr4, 0x40_0020);
    assert!(!takes_a_fresh_asid(&mut b, |b| b.set_reg(Reg::Cr4, 0x2_0020)));
}

#[test]
fn a_mov_to_cr0_that_sets_ne_and_wp_takes_a_fresh_asid_though_hv_vp_asks_for_no_flush() {
    let (mut b, _) = block();
    let took = takes_a_fresh_asid(&mut b, |b| {
        // As hv-vp completes the MOV for a child, whose CD, NW, NE, and PG hv owns
        // (`hv_vp::child`). It asks for a flush only where PG changes.
        let cr0 = Owned {
            mask: 0xe000_0020,
            shadow: 0x8000_0020,
        };
        b.set_cr_ownership(cr0, Owned { mask: 0, shadow: 0 });
        b.set_reg(Reg::Cr0, 0x8001_0031);
        b.set_reg(Reg::Efer, b.reg(Reg::Efer));
    });
    assert!(took);
}

#[test]
fn a_put_back_that_changes_the_guests_paging_takes_a_fresh_asid() {
    let (mut b, page) = block();
    let s = b.snapshot();
    assert!(!takes_a_fresh_asid(&mut b, |b| b.put_back(&s, Ghost::assume_new())));
    let took = takes_a_fresh_asid(&mut b, |b| {
        // A run that loads CR3.
        // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
        unsafe { (*page).save.cr3 = 0x2000 };
        b.put_back(&s, Ghost::assume_new());
    });
    assert!(took);
}

#[test]
fn a_block_that_gave_up_its_asid_takes_a_fresh_one() {
    let (mut b, _) = block();
    let mut cpu = Cpu::enabled(0);
    let first = assign(&mut b, &mut cpu);
    cpu.exited(first, VMEXIT_HLT, Tracked::assume_new());
    // A run that the run path put back may have cached translations of the discarded state.
    b.give_up_asid();
    let fresh = assign(&mut b, &mut cpu);
    assert_ne!(fresh.asid, first.asid);
    assert_eq!(assign(&mut b, &mut cpu).asid, fresh.asid);
}
