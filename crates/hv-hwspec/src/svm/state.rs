// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The values that SVM's world switches move (APM Vol. 2 §15.5.1, §15.5.2, §15.6, §15.7.1, and
//! Table B-2's notes), next to `svm::regs`, which says which registers they move: what VMRUN loads
//! from a VMCB, what #VMEXIT writes back to it, what VMLOAD and VMSAVE move, and what a VMRUN that
//! its checks refuse leaves in the VMCB.
//!
//! The processor's guest state is written in the VMCB's format, as a `svm::vmcb::Vmcb`: segment
//! bases and limits expanded, a segment's attributes in the 12-bit packing, the CPL in its own
//! field, and the interrupt shadow, V_TPR, and V_IRQ in the control area. Hardware observes only
//! some attribute bits of each segment register (§15.5.1, "Segment State in the VMCB"). VMRUN and
//! VMLOAD ignore the others (`observed`), and the model leaves them unspecified after #VMEXIT and
//! VMSAVE, and P too in CS and TR, which "never contain NULL segments", and all but P in a null
//! segment (`segment_agrees`).
//!
//! Some fields are wider than what their registers hold: RFLAGS, DR6, and DR7 have bits that read
//! as fixed values (Figures 3-8, 13-2, and 13-3); CR0 has reserved bits, and ET, which the
//! processor forces to 1 (§3.1.1); only bits 31:0 of ES's, CS's, SS's, and DS's bases and bits 15:0
//! of GDTR's and IDTR's limits are implemented (Table B-2); and SFMASK's bits 63:32 read as 0, as
//! SYSENTER_CS has 16 bits and SYSENTER_ESP and SYSENTER_EIP 32 (§6.1.1, Figure 6-2). And outside
//! 64-bit mode, bits 63:32 of RAX and RSP are undefined, as of every general register (Vol. 3
//! §B.1). The model compares such fields on the bits that their registers hold (`rflags_held` and
//! the like): loads ignore the others, and saves leave them unspecified. Where the APM doesn't say
//! what a load does with a non-canonical address, for a VMRUN's GDTR or IDTR base or for what
//! VMLOAD loads, the model covers only canonical ones.
//!
//! The model covers VMCBs that `svm::vmrun::vmcb_modeled` allows. Like `svm::regs`, it leaves out
//! CET's state, which VMRUN and #VMEXIT canonicalize (§15.5.1), and SPEC_CTRL's guest copy is
//! `svm::regs`'s.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::regs::{SegmentReg, gpr_held};
#[cfg(verus_only)]
use crate::svm::caps::*;
#[cfg(verus_only)]
use crate::svm::exit::{VMEXIT_INVALID, VMEXIT_SHUTDOWN, rip_defined};
#[cfg(verus_only)]
use crate::svm::regs::vmrun_segment;
#[cfg(verus_only)]
use crate::svm::vmcb::*;
#[cfg(verus_only)]
use crate::svm::vmrun::{long_mode, mode};

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The attribute bits that hardware observes in segment register `s`, in the VMCB's packing of
/// the descriptor's bits 55:52 and 47:40 as bits 11:8 and 7:0 (§15.5.1). G and AVL aren't among
/// them, since the VMCB's limits are expanded.
pub open spec fn observed(s: SegmentReg) -> u16 {
    match s {
        // D, L, P, and R.
        SegmentReg::Cs => 0x682,
        // B, P, E, W, and the code/data bit.
        SegmentReg::Ss => 0x48e,
        // P, S, and the type.
        SegmentReg::Ldtr => 0x9f,
        // P, S, and the type bit that tells a 32-bit TSS from a 16-bit one.
        SegmentReg::Tr => 0x98,
        // ES, DS, FS, and GS: D, P, DPL, E, W, and the code/data bit.
        _ => 0x4ee,
    }
}

/// The attribute bits of segment register `s` that #VMEXIT and VMSAVE write as the processor holds
/// them, with attributes `a` there (§15.5.1): the observed bits, but P in CS and TR, which "never
/// contain NULL segments and so their P bit is ignored", and of a null segment, with P clear, only
/// P.
pub open spec fn compared(s: SegmentReg, a: u16) -> u16 {
    match s {
        SegmentReg::Cs => 0x602,
        SegmentReg::Tr => 0x18,
        _ => if a & 0x80 == 0 {
            0x80
        } else {
            observed(s)
        },
    }
}

/// The bits of a base that segment register `s` holds: bits 31:0 for ES, CS, SS, and DS (Table
/// B-2), and all of them for FS, GS, LDTR, and TR.
pub open spec fn base_held(s: SegmentReg, base: u64) -> u64 {
    if vmrun_segment(s) {
        base & 0xffff_ffff
    } else {
        base
    }
}

/// Whether segments `a` and `b` agree on what segment register `s` holds, as #VMEXIT and VMSAVE
/// write it: the selector, the base's held bits, the limit, and the attribute bits that `compared`
/// gives for `a`.
pub open spec fn segment_agrees(s: SegmentReg, a: Segment, b: Segment) -> bool {
    let m = compared(s, a.attributes);
    &&& a.selector == b.selector
    &&& base_held(s, a.base) == base_held(s, b.base)
    &&& a.limit == b.limit
    &&& a.attributes & m == b.attributes & m
}

/// Whether segment register `s` holds `g` once VMRUN or VMLOAD loads it from `v` (§15.5.1,
/// §15.5.2): the selector, the limit, the observed attribute bits, and the base's held bits, of a
/// canonical base for FS, GS, LDTR, and TR.
pub open spec fn segment_loaded(caps: SvmCaps, s: SegmentReg, v: Segment, g: Segment) -> bool {
    &&& g.selector == v.selector
    &&& g.limit == v.limit
    &&& g.attributes & observed(s) == v.attributes & observed(s)
    &&& vmrun_segment(s) || canonical(caps, v.base) ==> base_held(s, g.base) == base_held(s, v.base)
}

/// Whether `a` and `b` agree on what GDTR or IDTR holds: the base, and the limit's bits 15:0. The
/// selector and attributes are reserved (Table B-2).
pub open spec fn table_agrees(a: Segment, b: Segment) -> bool {
    a.base == b.base && a.limit & 0xffff == b.limit & 0xffff
}

/// Whether GDTR or IDTR holds `g` once VMRUN loads it from `v`: the limit's bits 15:0, and a
/// canonical base.
pub open spec fn table_loaded(caps: SvmCaps, v: Segment, g: Segment) -> bool {
    &&& g.limit & 0xffff == v.limit & 0xffff
    &&& canonical(caps, v.base) ==> g.base == v.base
}

/// RFLAGS's bits that the register holds: all but bit 1, which reads as 1, and bits 3, 5, 15, and
/// 63:22, which read as 0 (Figure 3-8).
pub open spec fn rflags_held(x: u64) -> u64 {
    x & 0x3f_7fd5
}

/// CR0's bits that the register holds as software writes them: PE, MP, EM, TS, NE, WP, AM, NW,
/// CD, and PG, but neither ET, which the processor forces to 1, nor the reserved bits (§3.1.1).
pub open spec fn cr0_held(x: u64) -> u64 {
    x & 0xe005_002f
}

/// DR6's bits that the register holds: B0 to B3, BLD, BD, BS, and BT; the others read as fixed
/// values or must be zero (Figure 13-2).
pub open spec fn dr6_held(x: u64) -> u64 {
    x & 0xe80f
}

/// DR7's bits that the register holds: L0 to G3, LE, GE, GD, and the breakpoints' R/W and LEN
/// fields; the others read as fixed values or must be zero (Figure 13-3).
pub open spec fn dr7_held(x: u64) -> u64 {
    x & 0xffff_23ff
}

/// RAX and RSP in state-save area `s`, on the bits that the guest's mode has (`regs::gpr_held`).
pub open spec fn gprs_held(s: Save) -> (u64, u64) {
    (gpr_held(mode(s), 0, s.rax), gpr_held(mode(s), 4, s.rsp))
}

/// The CPL that VMRUN gives a guest whose state-save area is `s` (§15.5.1): 0 in real mode, with
/// CR0.PE clear, paged real mode included; 3 in virtual-8086 mode, with RFLAGS.VM set outside long
/// mode; and otherwise the VMCB's CPL field.
pub open spec fn vmrun_cpl(s: Save) -> u8 {
    if !bit(s.cr0, 0) {
        0
    } else if bit(s.rflags, 17) && !long_mode(s) {
        3
    } else {
        s.cpl
    }
}

/// The interrupt shadow, V_TPR's bits 3:0, and V_IRQ, as control area `c` holds them (068h bit 0,
/// 060h bits 3:0 and 8).
pub open spec fn interrupt_bits(c: Control) -> (bool, u64, bool) {
    (bit(c.interrupt_state, 0), c.virtual_interrupt & 0xf, bit(c.virtual_interrupt, 8))
}

/// Whether VMCBs `a` and `b` agree on the guest state that VMRUN loads and #VMEXIT writes back
/// (§15.5.1, §15.6), as the registers hold it: ES, CS, SS, and DS (`segment_agrees`); GDTR and
/// IDTR (`table_agrees`); the CPL; the held bits of RFLAGS, CR0, DR6, DR7, RAX, and RSP; EFER, CR2,
/// CR3, CR4, RIP, and G_PAT; and the interrupt shadow, V_TPR, and V_IRQ.
pub open spec fn switched_agree(a: Vmcb, b: Vmcb) -> bool {
    let (x, y) = (a.save, b.save);
    &&& segment_agrees(SegmentReg::Es, x.es, y.es)
    &&& segment_agrees(SegmentReg::Cs, x.cs, y.cs)
    &&& segment_agrees(SegmentReg::Ss, x.ss, y.ss)
    &&& segment_agrees(SegmentReg::Ds, x.ds, y.ds)
    &&& table_agrees(x.gdtr, y.gdtr)
    &&& table_agrees(x.idtr, y.idtr)
    &&& x.cpl == y.cpl
    &&& rflags_held(x.rflags) == rflags_held(y.rflags)
    &&& cr0_held(x.cr0) == cr0_held(y.cr0)
    &&& dr6_held(x.dr6) == dr6_held(y.dr6)
    &&& dr7_held(x.dr7) == dr7_held(y.dr7)
    &&& gprs_held(x) == gprs_held(y)
    &&& x.efer == y.efer && x.cr2 == y.cr2 && x.cr3 == y.cr3 && x.cr4 == y.cr4
    &&& x.rip == y.rip && x.g_pat == y.g_pat
    &&& interrupt_bits(a.control) == interrupt_bits(b.control)
}

/// Whether the processor holds guest state `g`, written in the VMCB's format, once VMRUN loads it
/// from VMCB `v` on a processor with capabilities `caps` (§15.5.1, "Loading Guest State"): ES, CS,
/// SS, and DS as `segment_loaded` says; GDTR and IDTR as `table_loaded` says; the CPL that
/// `vmrun_cpl` gives; and `switched_agree`'s other registers, on their held bits.
pub open spec fn vmrun_loaded(caps: SvmCaps, v: Vmcb, g: Vmcb) -> bool {
    let (x, y) = (v.save, g.save);
    &&& segment_loaded(caps, SegmentReg::Es, x.es, y.es)
    &&& segment_loaded(caps, SegmentReg::Cs, x.cs, y.cs)
    &&& segment_loaded(caps, SegmentReg::Ss, x.ss, y.ss)
    &&& segment_loaded(caps, SegmentReg::Ds, x.ds, y.ds)
    &&& table_loaded(caps, x.gdtr, y.gdtr)
    &&& table_loaded(caps, x.idtr, y.idtr)
    &&& y.cpl == vmrun_cpl(x)
    &&& rflags_held(y.rflags) == rflags_held(x.rflags)
    &&& cr0_held(y.cr0) == cr0_held(x.cr0)
    &&& dr6_held(y.dr6) == dr6_held(x.dr6)
    &&& dr7_held(y.dr7) == dr7_held(x.dr7)
    &&& gprs_held(y) == gprs_held(x)
    &&& y.efer == x.efer && y.cr2 == x.cr2 && y.cr3 == x.cr3 && y.cr4 == x.cr4
    &&& y.rip == x.rip && y.g_pat == x.g_pat
    &&& interrupt_bits(g.control) == interrupt_bits(v.control)
}

/// Whether VMCB `after` keeps the fields of VMCB `before` that neither #VMEXIT nor a VMRUN that its
/// checks refuse writes (§15.5.1, §15.6). Unspecified are the state that VMRUN loads, CET's state,
/// and SPEC_CTRL; EXITCODE, EXITINFO1, EXITINFO2, and EXITINTINFO, which `svm::exit` and
/// `svm::delivery` describe; the interrupt-state word, and the virtual-interrupt word's V_TPR and
/// V_IRQ (bits 8:0); EVENTINJ, which the APM doesn't say that VMRUN consumes; the next RIP and the
/// fetched instruction bytes; and the PAUSE filter count, which VMRUN loads into a counter that
/// PAUSE counts down, and which the APM doesn't say that #VMEXIT leaves alone (§15.14.4), unlike
/// the bus-lock counter, which it writes back (§15.14.5). Kept are the state that VMLOAD and
/// VMSAVE move, the other bits of the virtual-interrupt word, and the other controls. *Reading:*
/// §15.5.1 says that "most of these fields are not written back to the VMCB on #VMEXIT, since they
/// cannot change during guest execution"; the model takes as the exceptions the controls that
/// §15.6 writes back or that describe the exit, and the PAUSE filter count.
pub open spec fn switch_frame(before: Vmcb, after: Vmcb) -> bool {
    let (b, a) = (before.save, after.save);
    &&& a == Save {
        es: a.es,
        cs: a.cs,
        ss: a.ss,
        ds: a.ds,
        gdtr: a.gdtr,
        idtr: a.idtr,
        cpl: a.cpl,
        efer: a.efer,
        cr4: a.cr4,
        cr3: a.cr3,
        cr0: a.cr0,
        dr7: a.dr7,
        dr6: a.dr6,
        rflags: a.rflags,
        rip: a.rip,
        rsp: a.rsp,
        s_cet: a.s_cet,
        ssp: a.ssp,
        isst_addr: a.isst_addr,
        rax: a.rax,
        cr2: a.cr2,
        g_pat: a.g_pat,
        spec_ctrl: a.spec_ctrl,
        ..b
    }
    &&& after.control == Control {
        pause_filter_count: after.control.pause_filter_count,
        interrupt_state: after.control.interrupt_state,
        virtual_interrupt: after.control.virtual_interrupt,
        exit_code: after.control.exit_code,
        exit_info1: after.control.exit_info1,
        exit_info2: after.control.exit_info2,
        exit_int_info: after.control.exit_int_info,
        event_injection: after.control.event_injection,
        next_rip: after.control.next_rip,
        bytes_fetched: after.control.bytes_fetched,
        guest_instruction_bytes: after.control.guest_instruction_bytes,
        ..before.control
    }
    &&& after.control.virtual_interrupt & !0x1ffu64 == before.control.virtual_interrupt & !0x1ffu64
}

/// Whether VMCB `after` is what #VMEXIT may leave of VMCB `before` when the guest's state, written
/// in the VMCB's format, is `g` (§15.6, §15.7.1), for the exit that `after`'s EXITCODE reports. It
/// writes back "the same subset of processor state as is loaded by the VMRUN instruction", so that
/// `after` agrees with `g` on it, but for RIP after an intercepted #DF, which is undefined
/// (`exit::rip_defined`), and keeps the fields that `switch_frame` keeps. After a shutdown, the
/// state-save area is undefined, and so are the control area's bytes 60h, 61h, and 68h (§15.14.3,
/// `exit::save_defined`): only the rest of the control area is kept (`shutdown_frame`). VMRUN's
/// refusal, VMEXIT_INVALID, is `vmrun_refused`'s.
pub open spec fn vmexit_written(before: Vmcb, g: Vmcb, after: Vmcb) -> bool {
    let code = after.control.exit_code;
    if code == VMEXIT_SHUTDOWN {
        shutdown_frame(before, after)
    } else if code == VMEXIT_INVALID {
        vmrun_refused(before, after)
    } else {
        &&& switched_agree(
            after,
            if rip_defined(code) {
                g
            } else {
                with_rip(g, after.save.rip)
            },
        )
        &&& switch_frame(before, after)
    }
}

/// VMCB `g` with RIP `rip` in its state-save area.
pub open spec fn with_rip(g: Vmcb, rip: u64) -> Vmcb {
    Vmcb { save: Save { rip, ..g.save }, ..g }
}

/// Whether VMCB `after` keeps what a shutdown exit leaves of VMCB `before` (§15.14.3): the control
/// area that `switch_frame` keeps, but for the virtual-interrupt word's bytes 060h and 061h, which
/// are undefined, as the interrupt-state word (068h) and the whole state-save area are.
pub open spec fn shutdown_frame(before: Vmcb, after: Vmcb) -> bool {
    &&& after.control == Control {
        pause_filter_count: after.control.pause_filter_count,
        interrupt_state: after.control.interrupt_state,
        virtual_interrupt: after.control.virtual_interrupt,
        exit_code: after.control.exit_code,
        exit_info1: after.control.exit_info1,
        exit_info2: after.control.exit_info2,
        exit_int_info: after.control.exit_int_info,
        event_injection: after.control.event_injection,
        next_rip: after.control.next_rip,
        bytes_fetched: after.control.bytes_fetched,
        guest_instruction_bytes: after.control.guest_instruction_bytes,
        ..before.control
    }
    &&& after.control.virtual_interrupt & !0xffffu64 == before.control.virtual_interrupt
        & !0xffffu64
}

/// Whether VMCB `after` is what a VMRUN that its checks refuse may leave of VMCB `before` (§15.5.1,
/// §15.6): EXITCODE is VMEXIT_INVALID; the state that VMRUN loads is unspecified, since VMRUN
/// loaded it before checking it and #VMEXIT wrote back what it had loaded; and `switch_frame`'s
/// fields are kept. The guest ran no instruction. Whether VMRUN carried out the TLB_CONTROL command
/// depends on what refused it: in its pseudocode (Vol. 3), the #VMEXIT for failed consistency
/// checks comes before the command, and one that its event injection causes (§15.20), as when the
/// guest's mode makes the event impossible, may come after it (`svm::tlb::vmrun_tlb`).
pub open spec fn vmrun_refused(before: Vmcb, after: Vmcb) -> bool {
    after.control.exit_code == VMEXIT_INVALID && switch_frame(before, after)
}

/// Whether save areas `a` and `b` agree on what VMLOAD loads and VMSAVE saves (§15.5.2), as the
/// registers hold it: FS, GS, TR, and LDTR (`segment_agrees`); KernelGsBase, STAR, LSTAR, and
/// CSTAR; SFMASK's bits 31:0; SYSENTER_CS's bits 15:0; and SYSENTER_ESP's and SYSENTER_EIP's bits
/// 31:0.
pub open spec fn vmsave_agree(a: Save, b: Save) -> bool {
    &&& segment_agrees(SegmentReg::Fs, a.fs, b.fs)
    &&& segment_agrees(SegmentReg::Gs, a.gs, b.gs)
    &&& segment_agrees(SegmentReg::Tr, a.tr, b.tr)
    &&& segment_agrees(SegmentReg::Ldtr, a.ldtr, b.ldtr)
    &&& a.kernel_gs_base == b.kernel_gs_base && a.star == b.star
    &&& a.lstar == b.lstar && a.cstar == b.cstar
    &&& a.sfmask & 0xffff_ffff == b.sfmask & 0xffff_ffff
    &&& a.sysenter_cs & 0xffff == b.sysenter_cs & 0xffff
    &&& a.sysenter_esp & 0xffff_ffff == b.sysenter_esp & 0xffff_ffff
    &&& a.sysenter_eip & 0xffff_ffff == b.sysenter_eip & 0xffff_ffff
}

/// Whether the processor holds `g`'s state that VMLOAD moves once VMLOAD loads it from save area
/// `v` on a processor with capabilities `caps` (§15.5.2): FS, GS, TR, and LDTR as
/// `segment_loaded` says, and `vmsave_agree`'s MSRs, of canonical values for KernelGsBase, LSTAR,
/// and CSTAR.
pub open spec fn vmload_loaded(caps: SvmCaps, v: Save, g: Save) -> bool {
    &&& segment_loaded(caps, SegmentReg::Fs, v.fs, g.fs)
    &&& segment_loaded(caps, SegmentReg::Gs, v.gs, g.gs)
    &&& segment_loaded(caps, SegmentReg::Tr, v.tr, g.tr)
    &&& segment_loaded(caps, SegmentReg::Ldtr, v.ldtr, g.ldtr)
    &&& canonical(caps, v.kernel_gs_base) ==> g.kernel_gs_base == v.kernel_gs_base
    &&& canonical(caps, v.lstar) ==> g.lstar == v.lstar
    &&& canonical(caps, v.cstar) ==> g.cstar == v.cstar
    &&& g.star == v.star
    &&& g.sfmask & 0xffff_ffff == v.sfmask & 0xffff_ffff
    &&& g.sysenter_cs & 0xffff == v.sysenter_cs & 0xffff
    &&& g.sysenter_esp & 0xffff_ffff == v.sysenter_esp & 0xffff_ffff
    &&& g.sysenter_eip & 0xffff_ffff == v.sysenter_eip & 0xffff_ffff
}

/// Whether save area `after` is what VMSAVE may write over save area `before` when the processor
/// holds `g` (§15.5.2): `after` agrees with `g` on what VMSAVE saves (`vmsave_agree`), and every
/// other field is as it was.
pub open spec fn vmsave_written(before: Save, g: Save, after: Save) -> bool {
    &&& vmsave_agree(after, g)
    &&& after == Save {
        fs: after.fs,
        gs: after.gs,
        tr: after.tr,
        ldtr: after.ldtr,
        kernel_gs_base: after.kernel_gs_base,
        star: after.star,
        lstar: after.lstar,
        cstar: after.cstar,
        sfmask: after.sfmask,
        sysenter_cs: after.sysenter_cs,
        sysenter_esp: after.sysenter_esp,
        sysenter_eip: after.sysenter_eip,
        ..before
    }
}

} // verus!
