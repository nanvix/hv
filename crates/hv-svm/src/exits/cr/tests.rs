// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_hwspec::insn::{Insn, Mode};
use hv_hwspec::svm::caps::SvmCaps;
use hv_virt::block::ControlBlock;
use hv_virt::exit::{CrOp, Exit};
use hv_virt::guest::{CHILD_CR0, CHILD_CR4, CHILD_MCE, Owned, Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::{Access, Regs, access, complete};
use crate::block::{Block, GuestBits};
use crate::exits::Handled;
use crate::filter::{Filter, Maps};
use crate::fixtures::KEPT;
use crate::vmcb::Vmcb;

/// A processor with CR4's bits 11:0, 18:16, and 23:20, without KL (19) and LA57 (12).
fn caps() -> SvmCaps {
    SvmCaps {
        revision: 1,
        nasid: 16,
        features: 0,
        long_mode: true,
        phys_width: 48,
        linear_width: 48,
        guest_phys_width: 48,
        cr4_supported: 0xf7_0fff,
        efer_supported: 0xd01,
    }
}

/// A 64-bit guest: PG, WP, NE, ET, MP, and PE; PAE, PGE, OSFXSR, and OSXMMEXCPT; and LMA.
fn long() -> Regs {
    Regs {
        cr0: 0x8001_0033,
        cr3: 0x1000,
        cr4: 0x6a0,
        efer: 0xd01,
        cs_l: true,
        tr_16bit: false,
    }
}

fn owned(mask: u64, shadow: u64) -> Owned {
    Owned { mask, shadow }
}

/// A child's ownership: CD and NW of CR0, and CHILD_CR4's bits and MCE, all read clear.
fn child() -> (Owned, Owned) {
    (owned(CHILD_CR0, 0), owned(CHILD_CR4 | CHILD_MCE, 0))
}

fn read(gpr: u8, value: u64) -> Access {
    Access::Read { gpr, value }
}

fn write(cr0: u64, cr4: u64, efer: u64, flush: bool) -> Access {
    Access::Write {
        cr0,
        cr4,
        efer,
        flush,
    }
}

fn exit(cr: u8, op: CrOp) -> Access {
    Access::Exit(Exit::CrAccess { cr, op })
}

fn run(r: &Regs, owned: (Owned, Owned), mode: Mode, insn: Insn, gpr: u64, size: u8) -> Access {
    access(&caps(), r, owned, mode, insn, gpr, size)
}

#[test]
fn reads_see_the_shadow_where_hv_owns_bits() {
    let r = long();
    // The guest reads CD set, which hv keeps clear in the register.
    let cd = (owned(CHILD_CR0, 0x4000_0000), child().1);
    let mov = Insn::MovFromCr { cr: 0, gpr: 1 };
    assert_eq!(
        run(&r, cd, Mode::Long, mov, 0, 64),
        read(1, r.cr0 | 0x4000_0000)
    );
    // Outside 64-bit mode, the upper half of the destination is 0.
    let high = (cd.0, owned(1 << 32, 1 << 32));
    let mov = Insn::MovFromCr { cr: 4, gpr: 2 };
    let legacy = Mode::Legacy { d: true };
    assert_eq!(run(&r, high, legacy, mov, 0, 32), read(2, r.cr4));
    // A child reads its own MCE, which is clear, where hv keeps the register's set.
    let kept = Regs {
        cr4: r.cr4 | CHILD_MCE,
        ..r
    };
    let mov = Insn::MovFromCr { cr: 4, gpr: 1 };
    assert_eq!(run(&kept, child(), Mode::Long, mov, 0, 64), read(1, r.cr4));
}

#[test]
fn smsw_takes_its_operand_size() {
    let r = long();
    let old = u64::MAX;
    let smsw = |size| run(&r, child(), Mode::Long, Insn::Smsw { gpr: 3 }, old, size);
    assert_eq!(smsw(16), read(3, (old & !0xffff) | (r.cr0 & 0xffff)));
    assert_eq!(smsw(32), read(3, r.cr0 & 0xffff_ffff));
    assert_eq!(smsw(64), read(3, r.cr0));
}

#[test]
fn a_write_that_keeps_the_owned_bits_completes_and_one_that_changes_them_exits() {
    let r = long();
    // Setting TS changes no bit that hv owns, and needs no flush.
    let ts = r.cr0 | 0x8;
    let mov = Insn::MovToCr { cr: 0, gpr: 1 };
    assert_eq!(
        run(&r, child(), Mode::Long, mov, ts, 64),
        write(ts, r.cr4, r.efer, false)
    );
    // Setting CD differs from what the guest reads in a bit that hv owns.
    let mov = Insn::MovToCr { cr: 0, gpr: 1 };
    let cd = r.cr0 | 0x4000_0000;
    let to_hv = exit(0, CrOp::Write { gpr: 1 });
    assert_eq!(run(&r, child(), Mode::Long, mov, cd, 64), to_hv);
}

#[test]
fn a_completed_write_keeps_hvs_bits_and_takes_et() {
    // hv keeps CD and NW set in the register while the guest reads them clear.
    let r = Regs {
        cr0: 0x8001_0023 | 0x6000_0000,
        ..long()
    };
    let mov = Insn::MovToCr { cr: 0, gpr: 1 };
    let value = 0x8001_0023;
    let done = write(value | 0x10 | 0x6000_0000, r.cr4, r.efer, false);
    assert_eq!(run(&r, child(), Mode::Long, mov, value, 64), done);
    // It keeps MCE set, too, where a child sets OSXSAVE and leaves its own MCE clear.
    let value = long().cr4 | 0x4_0000;
    let r = Regs {
        cr4: long().cr4 | CHILD_MCE,
        ..long()
    };
    let mov = Insn::MovToCr { cr: 4, gpr: 1 };
    let done = write(r.cr0, value | CHILD_MCE, r.efer, false);
    assert_eq!(run(&r, child(), Mode::Long, mov, value, 64), done);
}

#[test]
fn writes_that_flush_natively_or_by_the_vmm_rule_need_a_fresh_asid() {
    let r = long();
    // Clearing WP: §15.16's rule.
    let wp = r.cr0 & !0x1_0000;
    let mov = Insn::MovToCr { cr: 0, gpr: 1 };
    assert_eq!(
        run(&r, child(), Mode::Long, mov, wp, 64),
        write(wp, r.cr4, r.efer, true)
    );
    // Clearing PGE flushes natively.
    let pge = r.cr4 & !0x80;
    let mov = Insn::MovToCr { cr: 4, gpr: 1 };
    assert_eq!(
        run(&r, child(), Mode::Long, mov, pge, 64),
        write(r.cr0, pge, r.efer, true)
    );
}

#[test]
fn activating_long_mode_sets_lma() {
    // Protected mode with PAE and LME, about to set PG.
    let r = Regs {
        cr0: 0x11,
        cr3: 0x1000,
        cr4: 0x20,
        efer: 0x100,
        cs_l: false,
        tr_16bit: false,
    };
    let mov = Insn::MovToCr { cr: 0, gpr: 0 };
    let legacy = Mode::Legacy { d: true };
    let done = write(0x8000_0011, 0x20, 0x500, true);
    assert_eq!(run(&r, child(), legacy, mov, 0x8000_0011, 32), done);
}

#[test]
fn open_and_faulting_writes_are_refused() {
    let r = long();
    // CR0's bit 20 is reserved, "do not change": the APM leaves the write open.
    let mov = Insn::MovToCr { cr: 0, gpr: 1 };
    assert_eq!(
        run(&r, child(), Mode::Long, mov, r.cr0 | 1 << 20, 64),
        Access::Refused
    );
    // Clearing PG in 64-bit mode: open as well.
    let mov = Insn::MovToCr { cr: 0, gpr: 1 };
    assert_eq!(
        run(&r, child(), Mode::Long, mov, r.cr0 & !(1 << 31), 64),
        Access::Refused
    );
    // LA57, which this processor lacks: the processor should have faulted.
    let mov = Insn::MovToCr { cr: 4, gpr: 1 };
    assert_eq!(
        run(&r, child(), Mode::Long, mov, r.cr4 | 0x1000, 64),
        Access::Refused
    );
}

#[test]
fn clts_and_lmsw_complete_unless_they_change_an_owned_bit() {
    let r = Regs {
        cr0: 0x8001_003b,
        ..long()
    };
    let done = write(0x8001_0033, r.cr4, r.efer, false);
    assert_eq!(run(&r, child(), Mode::Long, Insn::Clts, 0, 64), done);
    // hv owns TS and the guest reads it set: CLTS would clear it.
    let ts = (owned(0x8, 0x8), child().1);
    assert_eq!(
        run(&r, ts, Mode::Long, Insn::Clts, 0, 64),
        exit(0, CrOp::Clts)
    );
    // LMSW takes bits 3:0 of the source's low 16 bits, and never clears PE.
    let lmsw = Insn::Lmsw { gpr: 2 };
    let done = write(0x8001_0035, r.cr4, r.efer, false);
    assert_eq!(run(&r, child(), Mode::Long, lmsw, 0xffff_0004, 64), done);
    // hv owns PE, which the guest reads clear, and LMSW sets it.
    let pe = (owned(0x1, 0), child().1);
    let lmsw = Insn::Lmsw { gpr: 2 };
    let to_hv = exit(0, CrOp::Lmsw { source: 1 });
    assert_eq!(run(&r, pe, Mode::Long, lmsw, 1, 64), to_hv);
}

#[test]
fn other_control_registers_exit_and_other_instructions_are_refused() {
    let r = long();
    let mov = Insn::MovToCr { cr: 8, gpr: 1 };
    assert_eq!(
        run(&r, child(), Mode::Long, mov, 0, 64),
        exit(8, CrOp::Write { gpr: 1 })
    );
    let mov = Insn::MovFromCr { cr: 8, gpr: 1 };
    assert_eq!(
        run(&r, child(), Mode::Long, mov, 0, 64),
        exit(8, CrOp::Read { gpr: 1 })
    );
    let cpuid = Insn::Cpuid;
    assert_eq!(run(&r, child(), Mode::Long, cpuid, 0, 64), Access::Refused);
}

/// A block over a VMCB and maps that the test leaks, whose guest is `long`'s, in 64-bit code at
/// RIP 0x1000, with a child's ownership.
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
    let mut b = Block::new(
        page as u64,
        page,
        Tracked::assume_new(),
        &filter,
        false,
        false,
        bits,
    );
    let r = long();
    // A 64-bit code segment and a busy 64-bit TSS.
    for (reg, v) in [
        (Reg::Cr0, r.cr0),
        (Reg::Cr3, r.cr3),
        (Reg::Cr4, r.cr4),
        (Reg::Efer, r.efer),
        (Reg::Attributes(Name::Cs), 0x209b),
        (Reg::Attributes(Name::Tr), 0x8b),
        (Reg::Rip, 0x1000),
    ] {
        b.set_reg(reg, v);
    }
    let (cr0, cr4) = child();
    b.set_cr_ownership(cr0, cr4);
    b
}

#[test]
fn the_hook_completes_a_read_and_retires_the_instruction() {
    let mut b = block();
    let mov = Insn::MovFromCr { cr: 0, gpr: 3 };
    assert_eq!(complete(&mut b, &caps(), mov, 3, 64), Handled::Completed);
    assert_eq!(b.reg(Reg::Gpr(3)), long().cr0);
    assert_eq!(b.reg(Reg::Rip), 0x1003);
}

#[test]
fn the_hook_completes_a_write_and_asks_for_the_fresh_asid_it_needs() {
    let mut b = block();
    // Clearing WP: §15.16's rule.
    let wp = long().cr0 & !0x1_0000;
    b.set_reg(Reg::Gpr(1), wp);
    let mov = Insn::MovToCr { cr: 0, gpr: 1 };
    assert_eq!(complete(&mut b, &caps(), mov, 3, 64), Handled::Completed);
    assert_eq!(b.reg(Reg::Cr0), wp);
    assert!(b.asid_flush());
    assert_eq!(b.reg(Reg::Rip), 0x1003);
}

#[test]
fn the_hook_reports_a_write_that_changes_an_owned_bit_and_leaves_the_guest() {
    let mut b = block();
    b.set_reg(Reg::Gpr(1), long().cr0 | 0x4000_0000);
    let mov = Insn::MovToCr { cr: 0, gpr: 1 };
    let to_hv = Exit::CrAccess {
        cr: 0,
        op: CrOp::Write { gpr: 1 },
    };
    assert_eq!(complete(&mut b, &caps(), mov, 3, 64), Handled::Exit(to_hv));
    assert_eq!(b.reg(Reg::Cr0), long().cr0);
    assert_eq!(b.reg(Reg::Rip), 0x1000);
    assert!(!b.asid_flush());
}

#[test]
fn the_hook_retires_a_write_that_leaves_protected_mode_in_the_mode_that_it_ran_in() {
    let mut b = block();
    // 32-bit protected-mode code above IP's 16 bits, clearing PE.
    for (reg, v) in [
        (Reg::Cr0, 0x11),
        (Reg::Cr4, 0),
        (Reg::Efer, 0),
        (Reg::Attributes(Name::Cs), 0x409b),
        (Reg::Rip, 0x1_0000),
        (Reg::Gpr(0), 0x10),
    ] {
        b.set_reg(reg, v);
    }
    let mov = Insn::MovToCr { cr: 0, gpr: 0 };
    assert_eq!(complete(&mut b, &caps(), mov, 3, 32), Handled::Completed);
    assert_eq!(b.reg(Reg::Cr0), 0x10);
    assert_eq!(b.reg(Reg::Rip), 0x1_0003);
}

#[test]
fn the_hook_refuses_an_access_to_cr0_that_exits_outside_cpl_0() {
    let to_hv = Exit::CrAccess {
        cr: 0,
        op: CrOp::Write { gpr: 1 },
    };
    let mov = || Insn::MovToCr { cr: 0, gpr: 1 };
    for (reg, v) in [(Reg::Attributes(Name::Ss), 0x60), (Reg::Rflags, 0x2_0002)] {
        let mut b = block();
        b.set_reg(Reg::Gpr(1), long().cr0 | 0x4000_0000);
        b.set_reg(reg, v);
        assert_eq!(
            complete(&mut b, &caps(), mov(), 3, 64),
            Handled::Unsupported
        );
        assert_eq!(b.reg(Reg::Cr0), long().cr0);
        assert_eq!(b.reg(Reg::Rip), 0x1000);
    }
    let mut b = block();
    b.set_reg(Reg::Gpr(1), long().cr0 | 0x4000_0000);
    assert_eq!(
        complete(&mut b, &caps(), mov(), 3, 64),
        Handled::Exit(to_hv)
    );
}
