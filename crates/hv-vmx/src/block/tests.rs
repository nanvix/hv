// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_virt::event::Injection;

use super::*;
use crate::caps::{PROC2_USER_WAIT, Raw, discover};
use crate::filter::{Bitmaps, IoBitmaps, MsrBitmap};
use crate::fixtures::{ICR_ONLY, NESTED, host, region};

/// A block under nested VMX, with a filter that intercepts only the MSRs that it doesn't cover and
/// writes of the x2APIC ICR.
pub(super) fn block() -> (Caps, Block) {
    block_of(false)
}

/// `block()`, holding a child's VP if `child`.
fn block_of(child: bool) -> (Caps, Block) {
    let caps = discover(&NESTED).unwrap();
    let bitmaps: &'static Bitmaps = Box::leak(Box::new(Bitmaps {
        io: [0; 1024],
        msr: ICR_ONLY,
    }));
    // SAFETY: the test never hands the filter or the block to a processor.
    let filter = unsafe { Filter::new(bitmaps, 0x30_0000) };
    let block = Block::new(&caps, host(), region(0x40_0000), &filter, child);
    (caps, block)
}

#[test]
fn a_new_block_holds_a_real_mode_guest() {
    let (_, block) = block();
    let reads = [
        (Reg::Rflags, 2),
        (Reg::Gpr(4), 0),
        (Reg::Selector(Segment::Cs), 0),
        (Reg::Limit(Segment::Ss), 0xffff),
        (Reg::Attributes(Segment::Cs), 0x9b),
        (Reg::Attributes(Segment::Ldtr), 0x82),
        (Reg::GdtrLimit, 0xffff),
    ];
    for (r, v) in reads {
        assert_eq!(block.read(r), v);
    }
    assert_eq!(block.vmcs.checked.controls.msr_bitmap, 0x30_2000);
}

#[test]
fn a_split_filter_points_the_controls_at_both_parts() {
    let (caps, mut block) = translated();
    let io: &'static IoBitmaps = Box::leak(Box::new(IoBitmaps {
        words: [u64::MAX; 1024],
    }));
    let msr: &'static MsrBitmap = Box::leak(Box::new(MsrBitmap { words: ICR_ONLY }));
    // SAFETY: the test never hands the filter or the block to a processor.
    let filter = unsafe { Filter::split(io, 0x50_0000, msr, 0x60_3000) };
    block.set_filter(&filter);
    let c = &block.vmcs.checked.controls;
    assert_eq!(
        (c.io_bitmap_a, c.io_bitmap_b, c.msr_bitmap),
        (0x50_0000, 0x50_1000, 0x60_3000)
    );
    assert!(block.vmcs.check(&caps));
}

#[test]
fn an_unusable_segment_reads_as_not_present() {
    let (_, mut block) = block();
    // The access rights that a VM exit may save for an unusable LDTR: bit 16 with P still set.
    block.vmcs.checked.guest.ldtr.access_rights = 0x1_0082;
    assert_eq!(block.read(Reg::Attributes(Segment::Ldtr)), 0x02);
}

#[test]
fn pending_debug_exceptions_read_in_the_abi_layout() {
    let (_, mut block) = block();
    // B0, B1, an enabled breakpoint (bit 12), BS, and RTM (bit 16): the ABI holds B0 to B3 and
    // SingleStep (bit 4) only.
    block.vmcs.checked.guest.pending_debug = 0x1_5003;
    assert_eq!(block.read(Reg::PendingDebug), 0x13);
}

/// `block()`, with the root's translation: an EPT at 2 MiB and VPID 1.
fn translated() -> (Caps, Block) {
    let (caps, mut block) = block();
    assert!(!block.vmcs.check(&caps));
    block.vmcs.checked.controls.eptp = 0x20_001e;
    block.vmcs.checked.controls.vpid = 1;
    assert!(block.vmcs.check(&caps));
    (caps, block)
}

#[test]
fn registers_read_back_what_was_written() {
    let (_, mut block) = block();
    let writes = [
        (Reg::Gpr(4), 0x7000),
        (Reg::Gpr(3), 0x1234),
        (Reg::Cr2, 0xdead_0000),
        (Reg::Dr(2), 0x10),
        (Reg::Selector(Segment::Gs), 0x18),
        (Reg::Limit(Segment::Gs), 0xffff_ffff),
        (Reg::GdtrLimit, 0x37),
    ];
    for (r, v) in writes {
        block.write(r, v);
    }
    for (r, v) in writes {
        assert_eq!(block.read(r), v);
    }
    assert_eq!(block.vmcs.unchecked.rsp, 0x7000);
    // A segment that isn't present is unusable, and reads back as written.
    block.write(Reg::Attributes(Segment::Ldtr), 0);
    assert_eq!(block.vmcs.checked.guest.ldtr.access_rights, 0x1_0000);
    assert_eq!(block.read(Reg::Attributes(Segment::Ldtr)), 0);
}

#[test]
fn an_ap_enters_at_its_sipi_vector_as_after_init() {
    // SDM Table 12-1 after INIT, then a SIPI with vector 9Ah: CS's attributes are 93h, a data
    // type, which VM entry allows with unrestricted guest.
    let (caps, mut block) = translated();
    for s in [
        Segment::Ss,
        Segment::Ds,
        Segment::Es,
        Segment::Fs,
        Segment::Gs,
    ] {
        block.write(Reg::Attributes(s), 0x93);
    }
    let writes = [
        (Reg::Selector(Segment::Cs), 0x9a00),
        (Reg::Base(Segment::Cs), 0x9_a000),
        (Reg::Limit(Segment::Cs), 0xffff),
        (Reg::Attributes(Segment::Cs), 0x93),
        (Reg::Attributes(Segment::Ldtr), 0x82),
        (Reg::Attributes(Segment::Tr), 0x8b),
        (Reg::Rip, 0),
        (Reg::Rflags, 0x2),
        (Reg::Efer, 0),
    ];
    for (r, v) in writes {
        block.write(r, v);
    }
    assert!(block.vmcs.check(&caps));
}

#[test]
fn a_single_step_trap_that_blocking_holds_back_is_single_step() {
    let (caps, mut block) = translated();
    // Blocking by STI, then RFLAGS.TF: VM entry needs the trap pending in BS, and no RFLAGS
    // write puts it there.
    block.vmcs.checked.guest.interruptibility = 1;
    block.write(Reg::Rflags, 0x302);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0);
    assert!(!block.vmcs.check(&caps));
    block.write(Reg::PendingDebug, 0x10);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x4000);
    assert!(block.vmcs.check(&caps));
    block.write(Reg::Rflags, 0x202);
    assert!(!block.vmcs.check(&caps));
    block.write(Reg::PendingDebug, 0);
    assert!(block.vmcs.check(&caps));
}

#[test]
fn pending_debug_exceptions_take_the_abi_layout() {
    let (caps, mut block) = translated();
    // DR7 enables breakpoint 1 (L1); B0, B1, and SingleStep are pending.
    block.write(Reg::Dr7, 0x404);
    block.write(Reg::PendingDebug, 0x13);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x5003);
    assert_eq!(block.read(Reg::PendingDebug), 0x13);
    assert!(block.vmcs.check(&caps));
    // Neither breakpoint is enabled any more, then breakpoint 0 is (G0).
    block.write(Reg::Dr7, 0x400);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x4003);
    block.write(Reg::Dr7, 0x402);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x5003);
    assert_eq!(block.read(Reg::PendingDebug), 0x13);
}

#[test]
fn a_new_block_enters_once_it_has_a_translation() {
    let (caps, mut block) = block();
    assert_eq!((block.active_on(), block.launched()), (None, false));
    block.set_translation(0x20_0000, 1);
    assert!(block.vmcs.check(&caps));
    let c = &block.vmcs.checked.controls;
    assert_eq!((c.eptp, c.vpid), (0x20_001e, 1));
    // An unaligned root or a tag beyond 16 bits fails the checks instead of aliasing a VP's.
    block.set_translation(0x20_0010, 1);
    assert!(!block.vmcs.check(&caps));
    block.set_translation(0x20_0000, 0x1_0001);
    assert!(!block.vmcs.check(&caps));
}

#[test]
fn waiting_for_a_sipi_stays_in_the_shadow() {
    let (caps, mut block) = translated();
    block.set_activity(Activity::WaitForSipi);
    assert_eq!(block.activity(), Activity::WaitForSipi);
    // Nested VMX has no wait-for-SIPI state, so no entry could carry it.
    assert!(!block.vmcs.check(&caps));
    block.set_activity(Activity::Halted);
    assert!(block.vmcs.check(&caps));
}

#[test]
fn init_discards_the_pending_debug_exceptions_that_the_view_doesnt_hold() {
    let (caps, mut block) = translated();
    // A data breakpoint (B0) that DR7 enables (bit 12), a single-step trap (BS), and an RTM debug
    // exception (bit 16), caught pending as by an NMI exit.
    block.vmcs.checked.guest.pending_debug = 0x1_5001;
    block.set_activity(Activity::Active);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x1_5001);
    block.set_activity(Activity::WaitForSipi);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x4001);
    assert_eq!(block.read(Reg::PendingDebug), 0x11);
    // INIT's own registers clear the rest.
    block.write(Reg::PendingDebug, 0);
    block.set_activity(Activity::Active);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0);
    assert!(block.vmcs.check(&caps));
}

#[test]
fn init_discards_blocking_by_smi_and_by_enclave_interruption() {
    let (_, mut block) = translated();
    // Blocking by STI, MOV SS, SMI, NMI, and enclave interruption.
    block.vmcs.checked.guest.interruptibility = 0x1f;
    block.set_activity(Activity::WaitForSipi);
    // The blocking that hv-virt sees stays, for INIT's own `set_blocking`.
    assert_eq!(block.vmcs.checked.guest.interruptibility, 0xb);
    assert!(block.interruptibility().shadow && block.interruptibility().nmi_blocked);
}

#[test]
fn a_new_shadow_blocks_by_sti_with_interrupts_enabled() {
    let (caps, mut block) = translated();
    block.set_reg(Reg::Rflags, 0x302);
    block.set_blocking(true, false);
    let g = &block.vmcs.checked.guest;
    assert_eq!((g.interruptibility, g.pending_debug), (1, 0));
    // RFLAGS.TF under the shadow needs the single-step trap pending.
    assert!(block.interruptibility().shadow && !block.vmcs.check(&caps));
    block.set_reg(Reg::PendingDebug, 0x10);
    assert!(block.vmcs.check(&caps));
}

#[test]
fn the_hlt_state_needs_the_single_step_trap_that_tf_raises() {
    // A HLT that hv completed with RFLAGS.TF set (`hv_vp::root::complete`).
    let (caps, mut block) = translated();
    block.set_reg(Reg::Rflags, 0x302);
    block.set_activity(Activity::Halted);
    assert!(!block.vmcs.check(&caps));
    block.set_reg(Reg::PendingDebug, 0x10);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x4000);
    assert!(block.vmcs.check(&caps));
    // IA32_DEBUGCTL.BTF keeps single steps for branches, so none may be pending.
    block.set_reg(Reg::DebugCtl, 0x2);
    assert!(!block.vmcs.check(&caps));
    block.set_reg(Reg::PendingDebug, 0);
    assert!(block.vmcs.check(&caps));
}

#[test]
fn a_shadow_by_sti_without_interrupts_blocks_by_mov_ss() {
    let (caps, mut block) = translated();
    block.set_reg(Reg::Rflags, 0x202);
    block.set_blocking(true, false);
    assert_eq!(block.vmcs.checked.guest.interruptibility, 1);
    // A VMM clears IF: blocking by STI would fail the entry checks.
    block.set_reg(Reg::Rflags, 2);
    assert_eq!(block.vmcs.checked.guest.interruptibility, 2);
    assert!(block.interruptibility().shadow && block.vmcs.check(&caps));
}

#[test]
fn plans_and_intercepts_set_their_controls() {
    let (caps, mut block) = translated();
    block.set_plan(Plan {
        inject: Some(Injection::Interrupt { vector: 0x30 }),
        interrupt_window: false,
        nmi_window: true,
    });
    let x = Intercepts {
        external_interrupt: true,
        nmi: true,
        hlt: true,
        mwait: true,
        monitor: true,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions: 1 << 14,
    };
    block.set_intercepts(x);
    let c = &block.vmcs.checked.controls;
    assert_eq!(c.event, 0x8000_0030);
    assert_eq!((c.pin & 0x29, c.proc1 & 0x40_0004), (0x29, 0x40_0000));
    assert_eq!(block.vmcs.unchecked.exception_bitmap, 1 << 14);
    // An external interrupt needs RFLAGS.IF at entry (§29.3.1.4).
    assert!(!block.vmcs.check(&caps));
    block.set_reg(Reg::Rflags, 0x202);
    assert!(block.vmcs.check(&caps));
}

#[test]
fn a_child_exits_on_db_and_ac_whatever_its_vmm_asks() {
    // CVE-2015-5307 and CVE-2015-8104: without these exits, a guest can keep its processor
    // delivering #DB or #AC forever, so hv-virt enters a child's block only with them. A child's
    // #MC exits too, since hv takes the machine check itself (#1018).
    let (caps, mut block) = block_of(true);
    block.set_translation(0x20_0000, 1);
    assert!(block.child() && !translated().1.child());
    let asked = Intercepts {
        external_interrupt: false,
        nmi: false,
        hlt: true,
        mwait: true,
        monitor: true,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions: 0,
    };
    let x = asked.for_child();
    assert!(x.child_safe() && caps.offer().allows(x));
    block.set_intercepts(x);
    assert_eq!(
        block.vmcs.unchecked.exception_bitmap,
        (1 << 1) | (1 << 17) | (1 << 18)
    );
    assert!(block.vmcs.check(&caps));
}

#[test]
fn a_child_exits_on_cr8_and_rdpmc_and_every_block_offsets_the_tsc() {
    let (caps, mut child) = block_of(true);
    let (_, mut root) = translated();
    let proc1 = |b: &Block| b.vmcs.checked.controls.proc1;
    // Both use TSC offsetting (bit 3), with no offset until one is set.
    assert_eq!((proc1(&child) & 8, proc1(&root) & 8), (8, 8));
    assert_eq!(child.vmcs.unchecked.tsc_offset, 0);
    child.set_tsc_offset(0x1000);
    assert_eq!(child.vmcs.unchecked.tsc_offset, 0x1000);
    child.set_translation(0x20_0000, 2);
    // Nested VMX forces HLT, MWAIT, and MONITOR exiting on.
    let fewest = Intercepts {
        external_interrupt: false,
        nmi: true,
        hlt: true,
        mwait: true,
        monitor: true,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions: 0,
    };
    // A child's intercepts bring RDPMC exiting (bit 11) and CR8-load and CR8-store exiting (19,
    // 20); the root's don't.
    child.set_intercepts(fewest.for_child());
    assert_eq!(proc1(&child) & 0x18_0800, 0x18_0800);
    assert!(child.vmcs.check(&caps));
    root.set_intercepts(fewest);
    assert_eq!(proc1(&root) & 0x18_0800, 0);
    assert!(root.vmcs.check(&caps));
}

#[test]
fn children_neither_wait_natively_nor_reach_supervisor_state() {
    let (caps, child) = block_of(true);
    let (_, mut root) = block();
    let user_wait = |b: &Block| u64::from(b.vmcs.checked.controls.proc2) & PROC2_USER_WAIT;
    assert_eq!((user_wait(&child), user_wait(&root)), (0, PROC2_USER_WAIT));
    let xss_exiting = |b: &Block| b.vmcs.unchecked.xss_exiting;
    assert_eq!((xss_exiting(&child), xss_exiting(&root)), (u64::MAX, 0));
    // An entry keeps the child's user wait off, on whichever processor it runs (`vmcs::adopt`).
    let adopted = |b: &Block| {
        let c = vmcs::adopt(&caps, &b.vmcs.checked.controls, 0x20_0000, 1, !b.child);
        u64::from(c.proc2) & PROC2_USER_WAIT
    };
    assert_eq!((adopted(&child), adopted(&root)), (0, PROC2_USER_WAIT));
    // The choice is the block's, not its controls': a root block that ran on a processor without
    // user wait and pause, whose controls then lack them, gets them back on one that has them.
    let without = discover(&Raw {
        procbased2: NESTED.procbased2 & !(PROC2_USER_WAIT << 32),
        ..NESTED
    })
    .unwrap();
    root.vmcs.checked.controls = vmcs::adopt(
        &without,
        &root.vmcs.checked.controls,
        0x20_0000,
        1,
        !root.child,
    );
    assert_eq!(user_wait(&root), 0);
    assert_eq!(adopted(&root), PROC2_USER_WAIT);
}

#[test]
fn an_exits_state_takes_the_form_that_the_view_reads() {
    let (_, mut block) = translated();
    // The processor may leave an unusable segment's P bit set, which the view reads as clear.
    block.vmcs.checked.guest.ldtr.access_rights = 0x1_0082;
    let attributes = block.read(Reg::Attributes(Segment::Ldtr));
    assert!(canonicalize(&mut block.vmcs.checked.guest));
    assert_eq!(block.vmcs.checked.guest.ldtr.access_rights, 0x1_0002);
    assert_eq!(block.read(Reg::Attributes(Segment::Ldtr)), attributes);
}

#[test]
fn a_state_that_the_view_cant_express_isnt_canonical() {
    let cases: [fn(&mut VmcsGuest); 6] = [
        |g| g.link_pointer = 0,
        // Blocking by STI and by MOV SS at once, by STI with interrupts disabled, and by SMI.
        |g| g.interruptibility = 3,
        |g| g.interruptibility = 1,
        |g| g.interruptibility = 4,
        // A pending debug exception in a transaction (RTM).
        |g| g.pending_debug = 0x1_0000,
        |g| g.gdtr_limit = 0x1_0000,
    ];
    for (i, change) in cases.into_iter().enumerate() {
        let (_, mut block) = translated();
        assert!(canonicalize(&mut block.vmcs.checked.guest), "case {i}");
        change(&mut block.vmcs.checked.guest);
        assert!(!canonicalize(&mut block.vmcs.checked.guest), "case {i}");
    }
}

#[test]
fn the_guests_efer_decides_its_ia32e_mode() {
    // A 64-bit state as linux-direct-boot loads it into the root's block: paging with PAE, EFER.LME
    // and LMA, a busy 64-bit TSS, and a 64-bit code segment.
    let (caps, mut block) = translated();
    let long = [
        (Reg::Cr0, 0x8000_0031),
        (Reg::Cr3, 0x10_0000),
        (Reg::Cr4, 0x2020),
        (Reg::Efer, 0x500),
        (Reg::Attributes(Segment::Cs), 0x209b),
        (Reg::Attributes(Segment::Tr), 0x8b),
    ];
    for (r, v) in long {
        block.write(r, v);
    }
    // The shadow's "IA-32e mode guest" control is still 0, which VM entry rejects with LMA set, so
    // an entry takes it from EFER.LMA.
    assert!(!block.vmcs.check(&caps));
    let c = &block.vmcs.checked;
    block.vmcs.checked.controls = view::in_mode(&c.controls, c.guest.efer);
    assert_eq!(block.vmcs.checked.controls.entry & 0x200, 0x200);
    assert!(block.vmcs.check(&caps));
    // Leaving long mode clears it again.
    for (r, v) in [
        (Reg::Cr0, 0x31),
        (Reg::Efer, 0),
        (Reg::Attributes(Segment::Cs), 0x9b),
    ] {
        block.write(r, v);
    }
    let c = &block.vmcs.checked;
    block.vmcs.checked.controls = view::in_mode(&c.controls, c.guest.efer);
    assert_eq!(block.vmcs.checked.controls.entry & 0x200, 0);
    assert!(block.vmcs.check(&caps));
}
