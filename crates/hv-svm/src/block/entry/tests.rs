// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_hwspec::svm::caps::SvmCaps;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::{Injection, Plan};
use hv_virt::guest::{Owned, Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::eventinj;
use crate::block::events::{OwnDebug, V_IGN_TPR, V_INTR_MASKING, V_IRQ, Window};
use crate::block::{Block, GuestBits};
use crate::filter::{Filter, Maps};
use crate::fixtures::{KEPT, handle};
use crate::intercepts::{HLT, INTR, INVLPGB, IRET, VINTR};
use crate::step::vectors;
use crate::view::CR0_SELECTIVE;
use crate::vmcb::Vmcb;

/// A processor with nested paging, long mode, 48-bit addresses, and the CR4 and EFER bits that the
/// tests' guests set.
fn caps() -> SvmCaps {
    SvmCaps {
        revision: 1,
        nasid: 0x8000,
        features: 1,
        long_mode: true,
        phys_width: 48,
        linear_width: 48,
        guest_phys_width: 48,
        cr4_supported: 0x7ff,
        efer_supported: 0x1d01,
    }
}

/// A block whose guest passes the entry checks, in 64-bit mode at CPL 0, over a VMCB that the test
/// leaks, and the VMCB: a child's if `child`, on a processor that virtualizes IA32_SPEC_CTRL if
/// `spec_ctrl_virtualized`, and whose guest may set IA32_SPEC_CTRL's bits 2:0 and IA32_EFER's SCE,
/// LME, LMA, and NXE.
fn guest_of(child: bool, spec_ctrl_virtualized: bool) -> (Block, *mut Vmcb) {
    // SAFETY: a VMCB is integers, for which zero is a value.
    let page = Box::into_raw(Box::new(unsafe { core::mem::zeroed::<Vmcb>() }));
    // SAFETY: the maps are integers too.
    let maps: &'static Maps = Box::leak(Box::new(unsafe { core::mem::zeroed::<Maps>() }));
    // SAFETY: no processor reads the maps.
    let filter = unsafe { Filter::new(maps, 0x10_0000, KEPT) };
    let pa = page as u64;
    let perm = Tracked::assume_new();
    let bits = GuestBits {
        spec_ctrl: 7,
        efer: 0xd01,
    };
    let mut b = Block::new(
        pa,
        page,
        perm,
        handle(),
        &filter,
        child,
        spec_ctrl_virtualized,
        bits,
    );
    // LME and LMA; PG, ET, and PE; PAE; RFLAGS' bit 1; a 64-bit code segment and a data segment;
    // and a busy TSS.
    for (r, v) in [
        (Reg::Efer, 0x500),
        (Reg::Cr0, 0x8000_0011),
        (Reg::Cr4, 0x20),
        (Reg::Rflags, 2),
        (Reg::Attributes(Name::Cs), 0x209b),
        (Reg::Attributes(Name::Ss), 0x93),
        (Reg::Attributes(Name::Tr), 0x8b),
    ] {
        b.set_reg(r, v);
    }
    (b, page)
}

/// The root's block of `guest_of`, on a processor without IA32_SPEC_CTRL's virtualization.
fn guest() -> (Block, *mut Vmcb) {
    guest_of(false, false)
}

/// Whether `guest`'s block passes the entry checks once `change` has changed it.
fn passes(change: impl FnOnce(&mut Block)) -> bool {
    let (mut b, _) = guest();
    change(&mut b);
    b.check(&caps())
}

#[test]
fn a_64_bit_guest_passes() {
    assert!(passes(|_| {}));
}

#[test]
fn what_each_entry_writes_isnt_read_from_the_vmcb() {
    let (b, page) = guest();
    // What an exit may leave there: S_CET, EVENTINJ, the interrupt-state and virtual-interrupt
    // words, and SPEC_CTRL's field, which this processor doesn't define; and no VMRUN intercept,
    // ASID, or a flush that the model leaves out.
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe {
        (*page).save.s_cet = u64::MAX;
        (*page).save.spec_ctrl = 1;
        (*page).control.event_injection = 0x8000_0102;
        (*page).control.interrupt_state = 2;
        (*page).control.virtual_interrupt = 1 << 9;
        (*page).control.intercept_misc2 = 0;
        (*page).control.guest_asid = 0;
        (*page).control.tlb_control = 7;
        // Whatever the last entry composed in the other intercept vectors.
        (*page).control.intercept_cr = u32::MAX;
        (*page).control.intercept_exceptions = u32::MAX;
        (*page).control.intercept_misc1 = u32::MAX;
        (*page).control.intercept_misc3 = u32::MAX;
    }
    assert!(b.check(&caps()));
}

#[test]
fn compose_writes_what_each_entry_writes_in_full() {
    let (mut b, page) = guest();
    // A child's ownership of CD and NW, read clear; an interrupt window; and NMIs blocked.
    let (cd_nw, none) = (
        Owned {
            mask: 0x6000_0000,
            shadow: 0,
        },
        Owned { mask: 0, shadow: 0 },
    );
    b.set_cr_ownership(cd_nw, none);
    b.set_intercepts(Intercepts {
        hlt: true,
        ..INTR_ONLY
    });
    b.set_plan(window(None));
    b.set_blocking(false, true);
    let before = b.check(&caps());
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe {
        (*page).control.intercept_cr = u32::MAX;
        (*page).control.intercept_dr = u32::MAX;
        (*page).control.intercept_exceptions = u32::MAX;
        (*page).control.intercept_misc1 = u32::MAX;
        (*page).control.intercept_misc2 = 0;
        (*page).control.intercept_misc3 = u32::MAX;
        (*page).save.s_cet = u64::MAX;
    }
    let x = b.entry_vectors();
    assert_eq!((x.cr, x.dr, x.misc3), (0, 0, 0));
    let want = CR0_SELECTIVE | VINTR | IRET | INTR | HLT;
    assert_eq!(x.misc1 & want, want);
    assert_eq!(x.misc2 & 1, 1);
    // An armed step's intercepts, INVLPGB's, and an ASID with a flush.
    let step = vectors(true);
    b.compose(&caps(), true, step, 5, 1);
    // SAFETY: as above.
    let (c, s) = unsafe { ((*page).control, (*page).save) };
    assert_eq!((c.intercept_cr, c.intercept_dr), (x.cr, x.dr));
    assert_eq!(c.intercept_exceptions, x.exceptions | step.0);
    // Every exception but vectors 2 and 9, whose intercepts the APM reserves.
    assert_eq!(c.intercept_exceptions, 0xffff_fdfb);
    assert_eq!(
        (c.intercept_misc1, c.intercept_misc2),
        (x.misc1 | step.1, x.misc2)
    );
    assert_eq!(c.intercept_misc3, INVLPGB);
    assert_eq!((c.guest_asid, c.tlb_control), (5, 1));
    assert_eq!(c.virtual_interrupt, V_INTR_MASKING | V_IRQ | V_IGN_TPR);
    assert_eq!((c.interrupt_state, c.event_injection), (0, 0));
    assert_eq!((s.s_cet, s.spec_ctrl), (0, 0));
    // Nothing that the view or the entry checks read changed.
    assert_eq!(b.check(&caps()), before);
    assert_eq!(b.reg(Reg::Cr0), 0x8000_0011);
}

#[test]
fn only_a_childs_entry_intercepts_smis() {
    // Bit 2 of 00Ch. The root's port I/O runs natively, so an SMI may be due to one of its I/O
    // instructions, for which STGI's effect is undefined after the exit (§15.22.3).
    for child in [false, true] {
        let (mut b, page) = guest_of(child, false);
        b.compose(&caps(), true, vectors(false), 5, 0);
        // SAFETY: the test owns the VMCB, which nothing else reaches while it reads.
        let word = unsafe { (*page).control.intercept_misc1 };
        assert_eq!(word & (1 << 2) != 0, child);
    }
}

#[test]
fn the_view_must_be_one_that_the_vmcb_holds() {
    // Attribute bits 11:8, which VMX reserves, and the SYSENTER MSRs' high bits.
    assert!(!passes(|b| b.set_reg(Reg::Attributes(Name::Ds), 0x100)));
    assert!(!passes(|b| b.set_reg(Reg::SysenterCs, 0x1_0000)));
    assert!(!passes(|b| b.set_reg(Reg::SysenterEip, 1 << 32)));
    // ES's, CS's, SS's, and DS's bases above bit 31, even in an unusable segment, and the others'
    // non-canonical bases.
    assert!(!passes(|b| b.set_reg(Reg::Base(Name::Cs), 1 << 32)));
    assert!(!passes(|b| b.set_reg(Reg::Base(Name::Es), 1 << 32)));
    assert!(passes(|b| b.set_reg(Reg::Base(Name::Fs), 1 << 32)));
    assert!(!passes(|b| b.set_reg(Reg::Base(Name::Fs), 1 << 47)));
    assert!(!passes(|b| b.set_reg(Reg::Base(Name::Ldtr), 1 << 47)));
    assert!(!passes(|b| b.set_reg(Reg::GdtrBase, 1 << 47)));
    assert!(passes(|b| b.set_reg(Reg::IdtrBase, 0xffff_8000_0000_0000)));
    // EFER.SVME, which no guest is offered, though the VMCB's is set either way.
    assert!(!passes(|b| b.set_reg(Reg::Efer, 0x1500)));
    // IA32_DEBUGCTL's BTF, but not LBR, which no block virtualizes, nor BLCKDB.
    assert!(passes(|b| b.set_reg(Reg::DebugCtl, 0x2)));
    assert!(!passes(|b| b.set_reg(Reg::DebugCtl, 0x1)));
    assert!(!passes(|b| b.set_reg(Reg::DebugCtl, 0x6)));
}

#[test]
fn rflags_fixed_bits_have_the_values_that_they_read_as() {
    // Bit 1 clear, or bit 3, 5, 15, 22, or 63 set, which VMX's entry checks refuse too.
    assert!(!passes(|b| b.set_reg(Reg::Rflags, 0)));
    for bit in [3, 5, 15, 22, 63] {
        assert!(!passes(|b| b.set_reg(Reg::Rflags, 2 | 1 << bit)));
    }
    // The bits that the register holds pass, VM aside, which selects virtual-8086 mode.
    assert!(passes(|b| b.set_reg(Reg::Rflags, 0x3d_7fd7)));
}

#[test]
fn rflags_vm_passes_only_where_it_selects_virtual_8086_mode() {
    // VM in long mode and in real mode, which ignore it, as VMX's checks refuse it there.
    assert!(!passes(|b| b.set_reg(Reg::Rflags, 0x2_0002)));
    let real = |b: &mut Block, rflags: u64| {
        for (r, v) in [
            (Reg::Efer, 0),
            (Reg::Cr0, 0x10),
            (Reg::Cr4, 0),
            (Reg::Attributes(Name::Cs), 0x9b),
            (Reg::Attributes(Name::Ss), 0x93),
            (Reg::Rflags, rflags),
        ] {
            b.set_reg(r, v);
        }
    };
    assert!(passes(|b| real(b, 0x2)));
    assert!(!passes(|b| real(b, 0x2_0002)));
    // In protected mode outside long mode, VM selects virtual-8086 mode, whose segments take 0xF3's
    // form, so SS's DPL is VMRUN's CPL of 3 there.
    let v86 = |b: &mut Block| {
        for (r, v) in [
            (Reg::Efer, 0),
            (Reg::Cr0, 0x11),
            (Reg::Cr4, 0),
            (Reg::Rflags, 0x2_0002),
        ] {
            b.set_reg(r, v);
        }
        for n in [Name::Es, Name::Cs, Name::Ss, Name::Ds, Name::Fs, Name::Gs] {
            b.set_reg(Reg::Attributes(n), 0xf3);
            b.set_reg(Reg::Limit(n), 0xffff);
        }
    };
    assert!(passes(v86));
}

#[test]
fn a_usable_segment_has_a_limit_that_a_descriptor_can_express() {
    assert!(!passes(|b| b.set_reg(Reg::Limit(Name::Ss), 0x10_0000)));
    // With G, which the limit needs.
    assert!(passes(|b| {
        b.set_reg(Reg::Limit(Name::Ss), 0x10_0fff);
        b.set_reg(Reg::Attributes(Name::Ss), 0x8093);
    }));
    // DS isn't usable, so no descriptor gave it its limit.
    assert!(passes(|b| b.set_reg(Reg::Limit(Name::Ds), 0x10_0000)));
}

#[test]
fn the_attribute_bits_that_an_exit_doesnt_give_back_are_the_backends() {
    // An accessed data segment passes, but not one that isn't accessed, or that has AVL set.
    assert!(passes(|b| b.set_reg(Reg::Attributes(Name::Ds), 0x93)));
    assert!(!passes(|b| b.set_reg(Reg::Attributes(Name::Ds), 0x92)));
    assert!(!passes(|b| b.set_reg(Reg::Attributes(Name::Ds), 0x1093)));
    // G without a limit that needs it.
    assert!(!passes(|b| b.set_reg(Reg::Attributes(Name::Ds), 0x8093)));
    // A conforming CS, a null segment with bits but P, and a TSS that isn't busy.
    assert!(!passes(|b| b.set_reg(Reg::Attributes(Name::Cs), 0x209f)));
    assert!(!passes(|b| b.set_reg(Reg::Attributes(Name::Es), 0x13)));
    assert!(!passes(|b| b.set_reg(Reg::Attributes(Name::Tr), 0x89)));
}

#[test]
fn ss_dpl_is_the_cpl_that_vmrun_gives() {
    // Real mode, with a 16-bit code segment and SS's attributes `ss`.
    let real = |b: &mut Block, ss: u64| {
        for (r, v) in [
            (Reg::Efer, 0),
            (Reg::Cr0, 0x10),
            (Reg::Cr4, 0),
            (Reg::Attributes(Name::Cs), 0x9b),
            (Reg::Attributes(Name::Ss), ss),
        ] {
            b.set_reg(r, v);
        }
    };
    assert!(passes(|b| real(b, 0x93)));
    assert!(!passes(|b| real(b, 0xf3)));
}

#[test]
fn the_vps_spec_ctrl_sets_only_the_blocks_bits() {
    let (mut b, _) = guest();
    b.set_spec_ctrl(4);
    assert!(b.check(&caps()));
    // Where the processor virtualizes the MSR, a value that it wrote in SPEC_CTRL's field.
    let virtualized = SvmCaps {
        features: 1 | (1 << 20),
        ..caps()
    };
    let (b, page) = guest_of(false, true);
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe { (*page).save.spec_ctrl = 4 };
    assert!(b.check(&virtualized));
    // SAFETY: as above.
    unsafe { (*page).save.spec_ctrl = 0x80 };
    assert!(!b.check(&virtualized));
}

#[test]
fn an_injection_must_be_one_that_vmrun_delivers() {
    let inject = |b: &mut Block, i: Injection| {
        b.set_plan(Plan {
            inject: Some(i),
            interrupt_window: false,
            nmi_window: false,
        })
    };
    let fault = |vector: u8, error_code: Option<u32>| Injection::Exception { vector, error_code };
    assert!(passes(|b| inject(b, fault(13, Some(0)))));
    assert!(!passes(|b| inject(b, fault(13, None))));
    // #OF in 64-bit mode, where INTO doesn't exist.
    assert!(!passes(|b| inject(b, fault(4, None))));
    assert!(passes(|b| inject(b, Injection::Nmi)));
}

#[test]
fn eventinj_encodes_each_injection() {
    let software = |vector: u8, exception: bool| {
        Some(Injection::Software {
            vector,
            insn_len: 1,
            exception,
        })
    };
    assert_eq!(eventinj(None), 0);
    assert_eq!(
        eventinj(Some(Injection::Interrupt { vector: 0x20 })),
        0x8000_0020
    );
    assert_eq!(eventinj(Some(Injection::Nmi)), 0x8000_0202);
    let page_fault = Injection::Exception {
        vector: 14,
        error_code: Some(2),
    };
    assert_eq!(eventinj(Some(page_fault)), 0x2_8000_0b0e);
    // INT n as a software interrupt, and INT3, INTO, and ICEBP's #DB as exceptions.
    assert_eq!(eventinj(software(0x80, false)), 0x8000_0480);
    assert_eq!(eventinj(software(3, true)), 0x8000_0303);
    assert_eq!(eventinj(software(1, true)), 0x8000_0301);
}

/// Intercepts with only the INTR intercept, as a child's block has it among others.
const INTR_ONLY: Intercepts = Intercepts {
    external_interrupt: true,
    nmi: false,
    hlt: false,
    mwait: false,
    monitor: false,
    pause: false,
    wbinvd: false,
    rdpmc: false,
    cr8: false,
    exceptions: 0,
};

/// A plan that asks for an interrupt window, and injects `inject`.
fn window(inject: Option<Injection>) -> Plan {
    Plan {
        inject,
        interrupt_window: true,
        nmi_window: false,
    }
}

#[test]
fn an_interrupt_window_enters_with_a_virtual_interrupt_and_vintr() {
    let (mut b, _) = guest();
    assert_eq!((b.virtual_interrupt(), b.window_intercepts()), (0, (0, 0)));
    // The root's block takes interrupts natively, so only the window's request is set.
    b.set_plan(window(None));
    assert_eq!(b.virtual_interrupt(), V_IRQ | V_IGN_TPR);
    assert_eq!(b.window_intercepts(), (VINTR, 0));
    assert!(b.check(&caps()));
    // A child's block, with the INTR intercept, masks virtual interrupts as well.
    b.set_intercepts(INTR_ONLY);
    assert_eq!(b.virtual_interrupt(), V_INTR_MASKING | V_IRQ | V_IGN_TPR);
    assert!(b.check(&caps()));
    b.set_plan(Plan {
        interrupt_window: false,
        ..window(None)
    });
    assert_eq!(b.virtual_interrupt(), V_INTR_MASKING);
}

#[test]
fn a_blocked_or_injected_nmi_intercepts_iret() {
    let (mut b, _) = guest();
    b.set_blocking(false, true);
    assert_eq!(b.window_intercepts(), (IRET, 0));
    // The NMI's handler may return in the run that delivers it.
    b.set_blocking(false, false);
    b.set_plan(window(Some(Injection::Nmi)));
    assert_eq!(b.window_intercepts(), (VINTR | IRET, 0));
    b.set_plan(window(Some(Injection::Interrupt { vector: 0x20 })));
    assert_eq!(b.window_intercepts(), (VINTR, 0));
    // The step over the IRET runs it, so its entries leave IRET's intercept off.
    b.set_blocking(false, true);
    b.start_iret_step();
    assert!(b.iret_step() && b.window_intercepts() == (VINTR, 0));
    // An IRET that faulted leaves NMIs blocked, with the intercept; one that completed ends them.
    b.end_iret_step(false);
    assert!(!b.iret_step() && b.interruptibility().nmi_blocked);
    assert_eq!(b.window_intercepts(), (VINTR | IRET, 0));
    b.start_iret_step();
    b.end_iret_step(true);
    assert!(!b.interruptibility().nmi_blocked && b.window_intercepts() == (VINTR, 0));
}

#[test]
fn the_nmi_window_waits_kicks_steps_or_is_open() {
    let (mut b, _) = guest();
    let asking = |inject| Plan {
        inject,
        interrupt_window: false,
        nmi_window: true,
    };
    let interrupt = Some(Injection::Interrupt { vector: 0x20 });
    // A block that didn't ask waits.
    b.set_plan(window(None));
    assert!(b.window_at_entry() == Window::Wait && !b.window_open());
    // With nothing in the way, the window is open before the guest runs.
    b.set_plan(asking(None));
    assert!(b.window_at_entry() == Window::Open && b.window_open());
    // An interrupt shadow takes a step over the instruction that it covers.
    b.set_blocking(true, false);
    assert!(b.window_at_entry() == Window::Shadow && !b.window_open());
    // A planned event takes a kick, shadow or not, but an NMI, whose delivery blocks NMIs.
    b.set_plan(asking(interrupt));
    assert!(b.window_at_entry() == Window::Kick && !b.window_open());
    b.set_plan(asking(Some(Injection::Nmi)));
    assert_eq!(b.window_at_entry(), Window::Wait);
    // A blocked NMI waits for its IRET, whatever is planned; the window opens once it completes.
    b.set_blocking(false, true);
    b.set_plan(asking(interrupt));
    assert!(b.window_at_entry() == Window::Wait && !b.window_open());
    b.set_plan(asking(None));
    b.start_iret_step();
    b.end_iret_step(true);
    assert!(b.window_at_entry() == Window::Open && b.window_open());
}

/// `INT 80h`, as an exit cuts its delivery short.
const INT_80: Injection = Injection::Software {
    vector: 0x80,
    insn_len: 2,
    exception: false,
};

/// A plan that asks for both windows and injects `inject`, as hv-virt's plan does with events
/// waiting behind a pending debug exception.
fn both_windows(inject: Option<Injection>) -> Plan {
    Plan {
        inject,
        interrupt_window: true,
        nmi_window: true,
    }
}

#[test]
fn a_pending_single_step_goes_in_first_and_kicks_for_the_nmi_window() {
    let (mut b, _) = guest();
    // A single step pending, with B0 left set in DR6 and no breakpoint enabled.
    b.set_reg(Reg::Dr6, 0xffff_0ff1);
    b.set_reg(Reg::PendingDebug, 0x10);
    b.set_plan(both_windows(None));
    assert_eq!(b.window_at_entry(), Window::Open);
    assert_eq!(b.take_debug(), OwnDebug::Injected);
    // DR6 gains BS and keeps B3 to B0, the #DB leaves the pending exceptions, and the NMI window
    // now kicks for the #DB's delivery.
    assert_eq!(
        (b.reg(Reg::Dr6), b.reg(Reg::PendingDebug)),
        (0xffff_4ff1, 0)
    );
    assert_eq!(b.window_at_entry(), Window::Kick);
    assert!(b.check(&caps()));
    let debug = Injection::Exception {
        vector: 1,
        error_code: None,
    };
    assert_eq!(b.take_injection(), Some(debug));
    // Nothing is pending any more.
    assert_eq!(b.take_debug(), OwnDebug::Nothing);
}

#[test]
fn a_pending_breakpoint_rewrites_b3_to_b0_but_a_disabled_one_waits_for_nothing() {
    let (mut b, _) = guest();
    // B1 and B2 pending, with only breakpoint 1 enabled (L1), and B0 and BD left set in DR6.
    b.set_reg(Reg::Dr7, 0x404);
    b.set_reg(Reg::Dr6, 0xffff_2ff1);
    b.set_reg(Reg::PendingDebug, 0x6);
    b.set_plan(both_windows(None));
    assert_eq!(b.take_debug(), OwnDebug::Injected);
    // B3 to B0 become the enabled breakpoint detected, and BD stays. B2 is gone with it.
    assert_eq!(
        (b.reg(Reg::Dr6), b.reg(Reg::PendingDebug)),
        (0xffff_2ff2, 0)
    );
    // A breakpoint that DR7 doesn't enable isn't delivered, and it's gone, as VMX's exit clears it.
    let (mut c, _) = guest();
    c.set_reg(Reg::PendingDebug, 0x1);
    c.set_plan(both_windows(None));
    assert_eq!(c.take_debug(), OwnDebug::Discarded);
    assert_eq!((c.reg(Reg::PendingDebug), c.take_injection()), (0, None));
    // So a guest that enables it later takes no #DB for it.
    c.set_reg(Reg::Dr7, 0x401);
    c.set_plan(both_windows(None));
    assert_eq!(c.take_debug(), OwnDebug::Nothing);
    assert_eq!(c.take_injection(), None);
}

#[test]
fn a_delivery_discards_a_pending_debug_exception() {
    let (mut b, _) = guest();
    let fault = Injection::Exception {
        vector: 14,
        error_code: Some(2),
    };
    b.set_reg(Reg::PendingDebug, 0x10);
    b.set_plan(both_windows(Some(fault)));
    assert_eq!(b.take_debug(), OwnDebug::Discarded);
    assert_eq!((b.reg(Reg::PendingDebug), b.reg(Reg::Dr6)), (0, 0));
    assert_eq!(b.take_injection(), Some(fault));
    // A software interrupt's redelivery discards it too.
    b.set_reg(Reg::PendingDebug, 0x10);
    b.set_plan(both_windows(Some(INT_80)));
    assert_eq!(b.take_debug(), OwnDebug::Discarded);
}

#[test]
fn an_intercepted_pending_debug_exception_is_reported_rather_than_injected() {
    let (mut b, _) = guest();
    // A child's block always intercepts #DB.
    b.set_intercepts(Intercepts {
        exceptions: 1 << 1,
        ..INTR_ONLY
    });
    b.set_reg(Reg::Dr6, 0xffff_0ff0);
    b.set_reg(Reg::PendingDebug, 0x10);
    b.set_plan(both_windows(None));
    assert_eq!(b.take_debug(), OwnDebug::Intercepted);
    // DR6 gains BS, as the #DB's detection sets it before an intercept, the #DB leaves the
    // pending exceptions, and nothing is planned: the run reports the #DB's exit instead.
    assert_eq!(
        (b.reg(Reg::Dr6), b.reg(Reg::PendingDebug)),
        (0xffff_4ff0, 0)
    );
    assert_eq!(b.take_injection(), None);
    assert_eq!(b.take_debug(), OwnDebug::Nothing);
}

#[test]
fn a_delivery_discards_pending_bits_that_dr7_doesnt_enable() {
    let (mut b, _) = guest();
    let fault = Injection::Exception {
        vector: 14,
        error_code: Some(2),
    };
    // B0 pending, with breakpoint 0 disabled: no #DB is deliverable, but the delivery's entry
    // clears the whole field, as VMX's does.
    b.set_reg(Reg::PendingDebug, 0x1);
    b.set_plan(both_windows(Some(fault)));
    assert_eq!(b.take_debug(), OwnDebug::Discarded);
    assert_eq!(b.reg(Reg::PendingDebug), 0);
    // So enabling the breakpoint later finds nothing stale to deliver.
    assert_eq!(b.take_injection(), Some(fault));
    b.set_reg(Reg::Dr7, 0x401);
    b.set_plan(both_windows(None));
    assert_eq!(b.take_debug(), OwnDebug::Nothing);
}

#[test]
fn the_checks_refuse_a_debug_exception_that_is_pending_in_a_shadow() {
    let (mut b, _) = guest();
    let rflags = b.reg(Reg::Rflags);
    // RFLAGS.TF, DR7, the pending debug exceptions, and whether the checks take them in a shadow.
    let rows = [
        (0, 0x400, 0, true),
        (0x100, 0x400, 0, true),
        (0x100, 0x400, 0x10, false),
        (0, 0x400, 0x10, false),
        // Breakpoint 0, which DR7 enables, or doesn't, so that no entry delivers it.
        (0, 0x401, 0x1, false),
        (0, 0x400, 0x1, true),
    ];
    for (tf, dr7, pending, taken) in rows {
        b.set_reg(Reg::Rflags, rflags | tf);
        b.set_reg(Reg::Dr7, dr7);
        b.set_reg(Reg::PendingDebug, pending);
        // The view can't tell MOV SS's shadow, which holds the #DB back, from STI's, which doesn't,
        // whatever goes in. Without a shadow, the checks take each of them.
        for inject in [
            None,
            Some(INT_80),
            Some(Injection::Interrupt { vector: 0x20 }),
        ] {
            b.set_plan(both_windows(inject));
            b.set_blocking(true, false);
            assert_eq!(b.check(&caps()), taken, "{tf:#x} {dr7:#x} {pending:#x}");
            b.set_blocking(false, false);
            assert!(b.check(&caps()), "{tf:#x} {dr7:#x} {pending:#x}");
        }
    }
}

#[test]
fn a_disabled_breakpoint_pending_in_a_shadow_is_discarded() {
    let (mut b, _) = guest();
    b.set_reg(Reg::PendingDebug, 0x1);
    b.set_plan(both_windows(None));
    b.set_blocking(true, false);
    assert_eq!(b.take_debug(), OwnDebug::Discarded);
    assert_eq!((b.reg(Reg::PendingDebug), b.take_injection()), (0, None));
}

/// `caps`, with the next-RIP save if `nrips` (Fn8000_000A_EDX[3]).
fn caps_with_nrips(nrips: bool) -> SvmCaps {
    SvmCaps {
        features: if nrips { 9 } else { 1 },
        ..caps()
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
fn a_software_injection_enters_past_its_instruction_and_its_cut_short_delivery_rewinds() {
    let (mut b, page) = guest();
    b.set_reg(Reg::Rip, 0x1000);
    let int80 = Injection::Software {
        vector: 0x80,
        insn_len: 2,
        exception: false,
    };
    b.set_plan(injecting(int80));
    b.advance_for_injection(&caps_with_nrips(true));
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    let rips = || unsafe { ((*page).save.rip, (*page).control.next_rip) };
    assert_eq!(rips(), (0x1002, 0x1002));
    b.note_entry(false);
    // The exit cut the delivery short: RIP goes back, and the injection comes back as it was.
    assert_eq!(b.note_exit(0x8000_0480, 0x400, None), Some(int80));
    assert_eq!(b.reg(Reg::Rip), 0x1000);
    // A #NP that the delivery raised pushes the instruction's own RIP too.
    b.set_plan(injecting(int80));
    b.advance_for_injection(&caps_with_nrips(false));
    b.note_entry(false);
    let not_present = Injection::Exception {
        vector: 11,
        error_code: Some(8),
    };
    assert_eq!(b.note_exit(0x8_8000_0b0b, 0x400, None), Some(not_present));
    assert_eq!(b.reg(Reg::Rip), 0x1000);
    // Without the next-RIP save, next RIP stays as it was.
    assert_eq!(rips(), (0x1000, 0x1002));
}

#[test]
fn sixteen_bit_code_enters_past_ffffh_rather_than_wrapping() {
    // In real mode, RIP past the instruction is EIP's, as the processor retires it
    // (`complete::next_rip`): the fetch there fails the segment limit check instead.
    let (mut b, _) = guest();
    for (r, v) in [(Reg::Efer, 0), (Reg::Cr0, 0x10), (Reg::Rip, 0xffff)] {
        b.set_reg(r, v);
    }
    b.set_plan(injecting(Injection::Software {
        vector: 3,
        insn_len: 1,
        exception: true,
    }));
    b.advance_for_injection(&caps());
    assert_eq!(b.reg(Reg::Rip), 0x1_0000);
}

#[test]
fn an_injection_on_the_instruction_enters_with_next_rip_at_rip() {
    // A processor with the next-RIP save pushes next RIP for an injected #BP, as for INT3's trap.
    let (mut b, page) = guest();
    b.set_reg(Reg::Rip, 0x1000);
    b.set_plan(injecting(Injection::Exception {
        vector: 3,
        error_code: None,
    }));
    b.advance_for_injection(&caps_with_nrips(true));
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    let rips = unsafe { ((*page).save.rip, (*page).control.next_rip) };
    assert_eq!(rips, (0x1000, 0x1000));
}
