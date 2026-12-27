// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;
use std::vec::Vec;

use hv_hwspec::insn::Insn;
use hv_virt::block::ControlBlock;
use hv_virt::event::{Injection, Plan};
use hv_virt::exit::Exit;
use hv_virt::guest::{Activity, Owned, Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::events::{insn_matches, interrupted, window_exit};
use super::{Block, GuestBits, NP_ENABLE, SVME};
use crate::decode::Decoded;
use crate::filter::{Filter, Maps};
use crate::fixtures::{KEPT, handle};
use crate::intercepts::IRET;
use crate::vmcb::{Segment, Vmcb};

/// The bits that the tests' guests may set: IA32_SPEC_CTRL's 2:0, and IA32_EFER's SCE, LME, LMA,
/// and NXE.
const BITS: GuestBits = GuestBits {
    spec_ctrl: 7,
    efer: 0xd01,
};

/// A filter over maps that the test leaks, which it names at physical address `pa`.
fn filter(pa: u64) -> Filter {
    // SAFETY: the maps are integers, for which zero is a value.
    let maps: &'static Maps = Box::leak(Box::new(unsafe { core::mem::zeroed::<Maps>() }));
    // SAFETY: no processor reads the maps.
    unsafe { Filter::new(maps, pa, KEPT) }
}

/// A block over a VMCB, which the test leaks, and the VMCB, on a processor that virtualizes
/// IA32_SPEC_CTRL if `spec_ctrl_virtualized`, and whose guest may set `BITS`. The VMCB is zero but
/// for a stale SPEC_CTRL field, as a frame that held another VP's block may be.
fn block_on(spec_ctrl_virtualized: bool) -> (Block, *mut Vmcb) {
    // SAFETY: a VMCB is integers, for which zero is a value.
    let mut vmcb = Box::new(unsafe { core::mem::zeroed::<Vmcb>() });
    vmcb.save.spec_ctrl = 7;
    let page = Box::into_raw(vmcb);
    let (pa, f) = (page as u64, filter(0x10_0000));
    let perm = Tracked::assume_new();
    let b = Block::new(
        pa,
        page,
        perm,
        handle(),
        &f,
        false,
        spec_ctrl_virtualized,
        BITS,
    );
    (b, page)
}

/// A block over a zeroed VMCB, which the test leaks, and the VMCB.
fn block() -> (Block, *mut Vmcb) {
    block_on(false)
}

/// Every register, each with a distinct value that fills its width: the segments' attributes with
/// DPL 3 and bits 11:8 set.
fn registers() -> Vec<(Reg, u64)> {
    let mut regs = Vec::new();
    for n in 0..16 {
        regs.push((Reg::Gpr(n), 0x1111_0000_0000_0000 | u64::from(n)));
    }
    for n in 0..4 {
        regs.push((Reg::Dr(n), 0x2222_0000_0000_0000 | u64::from(n)));
    }
    let whole = [
        Reg::Rip,
        Reg::Rflags,
        Reg::Cr0,
        Reg::Cr2,
        Reg::Cr3,
        Reg::Cr4,
        Reg::Dr6,
        Reg::Dr7,
        Reg::Efer,
        Reg::Pat,
        Reg::DebugCtl,
        Reg::SysenterEsp,
        Reg::SysenterEip,
        Reg::GdtrBase,
        Reg::IdtrBase,
    ];
    for (i, r) in (0..).zip(whole) {
        regs.push((r, 0xfedc_ba98_7654_3210 ^ i));
    }
    regs.extend([
        (Reg::PendingDebug, 0x15),
        (Reg::SysenterCs, 0xabcd_1234),
        (Reg::GdtrLimit, 0xfffe),
        (Reg::IdtrLimit, 0x1234),
    ]);
    let names = [
        Name::Es,
        Name::Cs,
        Name::Ss,
        Name::Ds,
        Name::Fs,
        Name::Gs,
        Name::Ldtr,
        Name::Tr,
    ];
    for (i, n) in (0..).zip(names) {
        regs.extend([
            (Reg::Selector(n), 0xff00 | i),
            (Reg::Base(n), 0x1_0000_0000 * (i + 1)),
            (Reg::Limit(n), 0xffff_f000 | i),
            (Reg::Attributes(n), 0xc0f3 | (i << 8)),
        ]);
    }
    regs
}

#[test]
fn each_register_reads_back_what_was_written_and_nothing_else_changes() {
    let (mut b, _) = block();
    let regs = registers();
    for &(r, v) in &regs {
        b.write(r, v);
        assert_eq!(b.read(r), v, "{r:?}");
    }
    for &(r, v) in &regs {
        assert_eq!(b.read(r), v, "{r:?}");
    }
}

#[test]
fn the_vmcb_holds_what_the_processor_reads() {
    let (mut b, page) = block();
    b.write(Reg::Gpr(0), 1);
    b.write(Reg::Gpr(4), 2);
    b.write(Reg::SysenterCs, 0xabcd_0010);
    b.write(Reg::SysenterEsp, 0x1234_5678_9abc_def0);
    b.write(Reg::GdtrLimit, 0x1234);
    b.write(Reg::Attributes(Name::Ss), 0xcaf3);
    b.write(Reg::Attributes(Name::Cs), 0xa09b);
    b.write(Reg::Efer, 0x500);
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    let s = unsafe { &(*page).save };
    assert_eq!((s.rax, s.rsp), (1, 2));
    // VMLOAD and VMSAVE move SYSENTER_CS's bits 15:0 and SYSENTER_ESP's bits 31:0.
    assert_eq!((s.sysenter_cs, s.sysenter_esp), (0x10, 0x9abc_def0));
    assert_eq!(s.gdtr.limit, 0x1234);
    // Bits 15:12 move to bits 11:8, and bits 11:8 stay beside the VMCB; SS's DPL is the CPL.
    assert_eq!((s.ss.attributes, s.cpl, s.cs.attributes), (0xcf3, 3, 0xa9b));
    // VMRUN needs EFER.SVME, whatever the guest's own.
    assert_eq!(s.efer, 0x500 | SVME);
}

#[test]
fn reads_each_register_from_where_the_block_holds_it() {
    let (mut b, page) = block();
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    let s = unsafe { &mut (*page).save };
    (s.rax, s.rsp, s.rip, s.cr2, s.dr6, s.g_pat) = (1, 2, 3, 4, 5, 6);
    s.efer = 0x1d01;
    // The bits that VMLOAD and VMSAVE don't move aren't the MSRs'.
    (s.sysenter_cs, s.sysenter_esp) = (0xffff_0010, 0xffff_ffff_9abc_def0);
    s.gdtr.limit = 0x1_1234;
    s.cs = Segment {
        selector: 8,
        attributes: 0xa9b,
        limit: 0xffff_ffff,
        base: 0x1000,
    };
    (b.gprs[1], b.dr[3], b.pending_debug) = (7, 8, 0x15);
    (b.sysenter_cs_high, b.sysenter_esp_high, b.reserved[1]) = (0xabcd, 0x1234_5678, 5);
    let whole = [
        Reg::Gpr(0),
        Reg::Gpr(4),
        Reg::Rip,
        Reg::Cr2,
        Reg::Dr6,
        Reg::Pat,
    ];
    assert_eq!(whole.map(|r| b.read(r)), [1, 2, 3, 4, 5, 6]);
    let beside = [Reg::Gpr(1), Reg::Dr(3), Reg::PendingDebug];
    assert_eq!(beside.map(|r| b.read(r)), [7, 8, 0x15]);
    let sysenter = [Reg::SysenterCs, Reg::SysenterEsp, Reg::GdtrLimit];
    assert_eq!(
        sysenter.map(|r| b.read(r)),
        [0xabcd_0010, 0x1234_5678_9abc_def0, 0x1234]
    );
    // The VMCB's bits 11:8 are the view's 15:12, and the view's 11:8 are the block's.
    let n = Name::Cs;
    let cs = [
        Reg::Selector(n),
        Reg::Base(n),
        Reg::Limit(n),
        Reg::Attributes(n),
    ];
    assert_eq!(cs.map(|r| b.read(r)), [8, 0x1000, 0xffff_ffff, 0xa59b]);
    // EFER.SVME is the block's: the VMCB's is always set.
    assert_eq!(b.read(Reg::Efer), 0xd01);
    b.svme = true;
    assert_eq!(b.read(Reg::Efer), 0x1d01);
}

#[test]
fn ss_dpl_is_the_cpl() {
    let (b, page) = block();
    // An exit at CPL 3 leaves SS's DPL bits unspecified, but writes the CPL.
    // SAFETY: as above.
    unsafe { ((*page).save.ss.attributes, (*page).save.cpl) = (0x093, 3) };
    assert_eq!(b.read(Reg::Attributes(Name::Ss)), 0xf3);
}

#[test]
fn a_new_block_names_its_filter_with_nested_paging_on() {
    let (b, page) = block();
    // SAFETY: as above.
    let c = unsafe { &(*page).control };
    // `Filter::new` puts the MSRPM 3000h after the IOPM.
    assert_eq!((c.iopm_base_pa, c.msrpm_base_pa), (0x10_0000, 0x10_3000));
    assert_eq!(
        (c.nested_control, c.nested_cr3, c.tsc_offset),
        (NP_ENABLE, 0, 0)
    );
    // SAFETY: as above.
    let efer = unsafe { (*page).save.efer };
    // The VMCB's EFER sets SVME, which the view's doesn't.
    assert_eq!((efer, b.read(Reg::Efer)), (SVME, 0));
    assert_eq!(b.activity(), Activity::Active);
    let i = b.interruptibility();
    assert!(!i.interrupt_flag && !i.shadow && !i.nmi_blocked);
}

#[test]
fn the_vmcb_holds_the_tsc_offset_the_nested_root_and_the_maps() {
    let (mut b, page) = block();
    b.set_tsc_offset(0xffff_ffff_0000_1000);
    b.set_translation(0x1234_5000, 7);
    b.set_filter(&filter(0x20_0000));
    // SAFETY: as above.
    let c = unsafe { &(*page).control };
    assert_eq!(c.tsc_offset, 0xffff_ffff_0000_1000);
    assert_eq!((c.nested_cr3, b.nested_root()), (0x1234_5000, 0x1234_5000));
    assert_eq!((c.iopm_base_pa, c.msrpm_base_pa), (0x20_0000, 0x20_3000));
}

#[test]
fn the_blocking_the_plan_and_cr_ownership_stay_beside_the_vmcb() {
    let (mut b, page) = block();
    b.write(Reg::Rflags, 0x202);
    b.set_blocking(true, true);
    b.set_cr_ownership(
        Owned {
            mask: 0x6000_0000,
            shadow: 0x2000_0000,
        },
        Owned { mask: 0, shadow: 0 },
    );
    b.set_plan(Plan {
        inject: Some(Injection::Nmi),
        interrupt_window: true,
        nmi_window: false,
    });
    // The shadow is the block's, and the interrupt flag RFLAGS'.
    let i = b.interruptibility();
    assert!(i.interrupt_flag && i.shadow && i.nmi_blocked);
    // Each entry writes the interrupt-state word, the intercepts, and EVENTINJ from the view.
    // SAFETY: as above.
    let c = unsafe { &(*page).control };
    assert_eq!(
        (c.interrupt_state, c.event_injection, c.intercept_cr),
        (0, 0, 0)
    );
}

#[test]
fn spec_ctrl_lives_in_the_vmcb_only_where_the_processor_virtualizes_it() {
    for virtualized in [false, true] {
        let (mut b, page) = block_on(virtualized);
        // SAFETY: the test owns the page, and no block method runs meanwhile.
        let field = || unsafe { (*page).save.spec_ctrl };
        // `Block::new` clears the stale value, which is the VP's where the field is its home.
        assert_eq!((b.spec_ctrl(), field()), (0, 0));
        b.set_spec_ctrl(5);
        assert_eq!(b.spec_ctrl(), 5);
        assert_eq!(field(), if virtualized { 5 } else { 0 });
    }
}

#[test]
fn the_syscall_msrs_live_in_the_vmcb_where_vmload_finds_them_and_nothing_else_changes() {
    let (mut b, page) = block();
    let regs = registers();
    for &(r, v) in &regs {
        b.write(r, v);
    }
    // STAR, LSTAR, CSTAR, SFMASK, and KernelGsBase, as a 64-bit guest may hold them.
    let m = [
        0x0023_0010_0000_0000,
        0xffff_ffff_8160_0000,
        0xffff_ffff_8160_1000,
        0x4_7700,
        0xffff_8880_0100_0000,
    ];
    b.set_syscall_msrs(m);
    assert_eq!(b.syscall_msrs(), m);
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    let s = unsafe { &(*page).save };
    assert_eq!([s.star, s.lstar, s.cstar, s.sfmask, s.kernel_gs_base], m);
    for &(r, v) in &regs {
        assert_eq!(b.read(r), v, "{r:?}");
    }
    assert_eq!(b.spec_ctrl(), 0);
}

#[test]
fn a_vp_s_sfmask_is_its_bits_31_0_alone_whatever_the_vmcb_holds_above() {
    let (mut b, page) = block();
    let m = [0x0023_0010_0000_0000, 0, 0, 0x4_7700, 0];
    b.set_syscall_msrs(m);
    // VMSAVE keeps only SFMASK's bits 31:0, so the field's others may hold anything after a run.
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    unsafe { (*page).save.sfmask |= 0xdead_beef_0000_0000 };
    assert_eq!(b.syscall_msrs(), m);
}

#[test]
fn the_hooks_read_the_filters_msr_decisions_and_the_guests_efer_bits() {
    let (b, _) = block();
    // The tests' filter makes IA32_EFER's accesses exit, its zeroed maps no covered MSR's, and the
    // MSRPM's third range always exits.
    assert!(b.msr_exits(0xc000_0080, false) && b.msr_exits(0xc000_0080, true));
    assert!(!b.msr_exits(0x10, true));
    assert!(b.msr_exits(0xc001_0114, true));
    assert_eq!(b.efer_bits(), BITS.efer);
}

/// The decoder's find: `insn`, `len` bytes long, without LOCK.
fn decoded(insn: Insn, len: u8) -> Decoded {
    Decoded {
        insn,
        len,
        lock: false,
    }
}

/// A plan that injects `inject`, with no window.
fn injecting(inject: Injection) -> Plan {
    Plan {
        inject: Some(inject),
        interrupt_window: false,
        nmi_window: false,
    }
}

#[test]
fn exitintinfo_gives_back_each_kind_of_event() {
    let exception = |vector, error_code| Some(Injection::Exception { vector, error_code });
    assert_eq!(interrupted(0x303, None), None);
    assert_eq!(
        interrupted(0x8000_0020, None),
        Some(Injection::Interrupt { vector: 0x20 })
    );
    assert_eq!(interrupted(0x8000_0202, None), Some(Injection::Nmi));
    assert_eq!(interrupted(0x2_8000_0b0e, None), exception(14, Some(2)));
    // ICEBP always exits on its own intercept, so vector 1 is a hardware #DB.
    assert_eq!(interrupted(0x8000_0301, None), exception(1, None));
    // EXITINTINFO reports INT3 as an exception and INT n as a software interrupt, which each take
    // the length of the instruction that raised them.
    let int3 = Some(decoded(Insn::Int3, 1));
    let software = |vector, insn_len, exception| {
        Some(Injection::Software {
            vector,
            insn_len,
            exception,
        })
    };
    assert_eq!(interrupted(0x8000_0303, int3), software(3, 1, true));
    let int80 = Some(decoded(Insn::IntN(0x80), 3));
    assert_eq!(interrupted(0x8000_0480, int80), software(0x80, 3, false));
    // VINTR's exit reports the interrupt window, and IRET's starts a step instead (V9d, V10).
    assert_eq!(window_exit(0x64), Some(Exit::InterruptWindow));
    assert_eq!(window_exit(0x74), None);
}

#[test]
fn only_the_instruction_that_raised_the_event_matches() {
    let (int80, int3, into) = (
        decoded(Insn::IntN(0x80), 2),
        decoded(Insn::Int3, 1),
        decoded(Insn::Into, 1),
    );
    assert!(insn_matches(0x8000_0480, &int80) && !insn_matches(0x8000_0481, &int80));
    // INT3 raises #BP as an exception, and INT 3 (CD 03) as a software interrupt.
    assert!(insn_matches(0x8000_0303, &int3) && !insn_matches(0x8000_0403, &int3));
    assert!(insn_matches(0x8000_0304, &into) && !insn_matches(0x8000_0303, &into));
    // With LOCK, INT n raises #UD instead.
    let locked = Decoded {
        lock: true,
        ..int80
    };
    assert!(!insn_matches(0x8000_0480, &locked));
}

#[test]
fn only_a_software_event_of_the_guests_own_needs_its_instruction() {
    let (mut b, page) = block();
    b.note_entry(false);
    assert!(b.needs_insn(0x8000_0303) && b.needs_insn(0x8000_0480));
    assert!(!b.needs_insn(0x8000_0020) && !b.needs_insn(0x8000_0301) && !b.needs_insn(0x480));
    // hv's own INT3, which the guest didn't take: it's still where the entry left it.
    b.set_plan(injecting(Injection::Software {
        vector: 3,
        insn_len: 1,
        exception: true,
    }));
    b.note_entry(false);
    assert!(!b.needs_insn(0x8000_0303));
    // Once the guest has moved, the same event is its own.
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    unsafe { (*page).save.rip = 0x2000 };
    assert!(b.needs_insn(0x8000_0303));
}

#[test]
fn an_nmi_that_the_guest_took_blocks_nmis_and_one_cut_short_comes_back() {
    let (mut b, page) = block();
    b.set_plan(injecting(Injection::Nmi));
    b.note_entry(true);
    assert!(b.kicked());
    // The exit cut the delivery short: the NMI comes back, NMIs stay unblocked, the injection is
    // spent, and the shadow is the VMCB's. Every NMI exits before its delivery, so it's the
    // injection even where RIP moved, as a task gate's switch moves it.
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    unsafe {
        (*page).control.interrupt_state = 1;
        (*page).save.rip = 0x3000;
    }
    assert_eq!(b.note_exit(0x8000_0202, 0x400, None), Some(Injection::Nmi));
    let i = b.interruptibility();
    assert!(!i.nmi_blocked && i.shadow);
    assert_eq!(b.window_intercepts().0 & IRET, 0);
    // The guest took it, and its handler runs.
    b.set_plan(injecting(Injection::Nmi));
    b.note_entry(false);
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    unsafe {
        (*page).save.rip = 0x1000;
        (*page).control.interrupt_state = 0;
    }
    assert_eq!(b.note_exit(0, 0x74, None), None);
    let i = b.interruptibility();
    assert!(i.nmi_blocked && !i.shadow && !b.kicked());
}

#[test]
fn a_completed_instruction_moves_rip_at_64_bits_in_long_mode_and_32_elsewhere() {
    let (mut b, _) = block();
    // 16-bit protected-mode code (CS.D clear): RIP passes FFFFh, where the next fetch's segment
    // limit check stops the guest, rather than wrapping to 0.
    b.write(Reg::Cr0, 0x11);
    b.write(Reg::Attributes(Name::Cs), 0x9b);
    b.write(Reg::Rip, 0xfffd);
    b.complete_insn(3);
    assert_eq!(b.read(Reg::Rip), 0x1_0000);
    // 32-bit code wraps at 4 GiB.
    b.write(Reg::Attributes(Name::Cs), 0x409b);
    b.write(Reg::Rip, 0xffff_fffe);
    b.complete_insn(3);
    assert_eq!(b.read(Reg::Rip), 1);
    // 64-bit code doesn't.
    b.write(Reg::Efer, 0x500);
    b.write(Reg::Cr0, 0x8000_0011);
    b.write(Reg::Attributes(Name::Cs), 0x209b);
    b.write(Reg::Rip, 0xffff_fffe);
    b.complete_insn(3);
    assert_eq!(b.read(Reg::Rip), 0x1_0000_0001);
}

#[test]
fn a_completed_instruction_traps_a_single_step_and_ends_rf_and_the_shadow() {
    let (mut b, _) = block();
    // TF set and BTF clear: the single-step trap (BS) joins what was pending, and RF clears.
    b.write(Reg::Rflags, 0x1_0102);
    b.write(Reg::PendingDebug, 0x1);
    b.set_blocking(true, true);
    b.complete_insn(2);
    assert_eq!(
        (b.read(Reg::PendingDebug), b.read(Reg::Rflags)),
        (0x11, 0x102)
    );
    // The shadow ends, and NMI blocking stays.
    let i = b.interruptibility();
    assert!(!i.shadow && i.nmi_blocked);
    // With BTF set, TF traps only on branches, so nothing becomes pending.
    b.write(Reg::DebugCtl, 0x2);
    b.write(Reg::PendingDebug, 0);
    b.complete_insn(2);
    assert_eq!(b.read(Reg::PendingDebug), 0);
    // Without TF, nothing does either, and what was pending stays.
    b.write(Reg::DebugCtl, 0);
    b.write(Reg::Rflags, 0x2);
    b.write(Reg::PendingDebug, 0x4);
    b.complete_insn(2);
    assert_eq!(b.read(Reg::PendingDebug), 0x4);
}
