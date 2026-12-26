// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What VMRUN's checks make of an entry of a block: the VMCB that the entry composes (`entered`),
//! the checks on it with the view's refusals (`valid`), and their parts, the checks on the block's
//! controls (`controls_ok`) and those on its view's guest state (`accepts`).

use hv_hwspec::bits::{bit, mask};
use hv_hwspec::svm::caps::{SvmCaps, canonical, np, nrips, phys_addr_ok, spec_ctrl_virt};
use hv_hwspec::svm::state::{rflags_held, vmrun_cpl};
use hv_hwspec::svm::vmcb::{Control, Save, Segment, Vmcb};
use hv_hwspec::svm::vmrun::{control_ok, pat_ok, save_ok, vmcb_modeled, vmrun_checks_pass};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::debug_pending;
use hv_virt::guest::spec::GuestState;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use crate::block::events::spec::{injected_rip, software, virtual_interrupt, window_intercepts};
use crate::block::events::{V_IGN_TPR, V_INTR_MASKING, V_IRQ};
use crate::block::{Block, DEBUGCTL_BTF, SVME};
use crate::intercepts::spec::{flag, vectors};
use crate::intercepts::{INVLPGB, SMI, VINTR, Vectors};
use crate::view::spec::{
    cr_intercepts, interrupt_state, normalized, reserved, segment_reg, vmcb_attributes,
};

verus! {

/// EVENTINJ for injection `i` (§15.20): V (bit 31), TYPE (bits 10:8), and the vector (7:0), with
/// EV (bit 11) and the error code (63:32) for an exception that pushes one. INT n goes as a
/// software interrupt (TYPE 4), with INT n's checks; INT3, INTO, and ICEBP's #DB go as exceptions
/// (TYPE 3), which §15.20 treats as their instructions' traps, without INT n's IOPL check and
/// redirection in virtual-8086 mode, as natively, as EXITINTINFO reports them, and as VMX's
/// software exceptions go (docs/architecture/svm-events-and-paging.md, "Software interrupts and
/// exceptions").
pub open spec fn eventinj(i: Option<Injection>) -> u64 {
    match i {
        None => 0,
        Some(Injection::Interrupt { vector }) => 0x8000_0000 | vector as u64,
        Some(Injection::Nmi) => 0x8000_0202,
        Some(Injection::Exception { vector, error_code }) => match error_code {
            Some(code) => ((code as u64) << 32u64) | 0x8000_0b00 | vector as u64,
            None => 0x8000_0300 | vector as u64,
        },
        Some(Injection::Software { vector, exception, .. }) => if exception {
            0x8000_0300 | vector as u64
        } else {
            0x8000_0400 | vector as u64
        },
    }
}

/// The intercept vectors that each entry of block `b` writes in full (§15.9), but for those that
/// the processor and a step add (`composed`):
/// - hv-virt's intercepts (`intercepts::spec::vectors`), with what every VMCB intercepts, VMRUN
///   among it;
/// - the CR0 and CR4 intercepts that hv's ownership of their bits needs while the guest's CR0 and
///   CR4 hold what they hold (`view::spec::cr_intercepts`);
/// - the intercepts of the windows that the plan asks for (`events::spec::window_intercepts`);
/// - for a child, SMIs, which SMM then takes in hv's context, once hv sets GIF again, rather than in
///   the child's. Not for the root: most of its port I/O runs natively, and of an SMI that an I/O
///   instruction raised, the exit loses the processor's own (Table 15-14), while with another
///   pending, "the effect of executing STGI in the hypervisor is undefined" (§15.22.3). A child's
///   port I/O all exits (hv-vp's `lemma_ports_exit`).
pub open spec fn entry_vectors(b: Block) -> Vectors {
    let g = b.guest();
    let x = vectors(g.intercepts, false);
    let o = cr_intercepts(g.cr0_owned, g.cr4_owned, g.reg(Reg::Cr0), g.reg(Reg::Cr4));
    let w = window_intercepts(g, b.spec_iret_step());
    Vectors {
        cr: x.cr | o.0,
        dr: x.dr,
        exceptions: x.exceptions,
        misc1: x.misc1 | o.1 | w.0 | flag(b.placement().child, SMI),
        misc2: x.misc2 | 1 | w.1,
        misc3: x.misc3,
    }
}

/// The VMCB with which block `b` enters on a processor with capabilities `caps`: the block's, with
/// what every entry writes in full from the block (V10):
/// - the intercept vectors (`entry_vectors`), VMRUN's among them;
/// - the virtual-interrupt word (`events::spec::virtual_interrupt`), the interrupt shadow (068h),
///   and the planned injection (EVENTINJ), with RIP past the instruction of a software injection
///   (`events::spec::injected_rip`). On a processor with the next-RIP save, which pushes next RIP
///   (0C8h) for an injected INT n, #BP, or #OF (hv-hwspec's `delivery::injected_return_ok`), an
///   entry that injects writes that RIP there too, past the instruction or not;
/// - S_CET as 0, since hv hides CET;
/// - SPEC_CTRL's field: the VP's value where the processor virtualizes IA32_SPEC_CTRL, and 0
///   elsewhere, where the field is undefined.
///
/// Each entry also writes the ASID and TLB_CONTROL, of which the checks read only whether they're
/// in range: ASID 1 and no flush stand for whatever in-range values an entry writes. Likewise, no
/// INVLPGB intercept and no step stand for the intercepts that an entry adds for those, since the
/// checks read no intercept vector but VMRUN's (`composed`).
pub open spec fn entered(caps: SvmCaps, b: Block) -> Vmcb {
    let v = b.page()@;
    let g = b.guest();
    let x = entry_vectors(b);
    let rip = if software(g) {
        injected_rip(g)
    } else {
        v.save.rip
    };
    Vmcb {
        control: Control {
            intercept_cr: x.cr,
            intercept_dr: x.dr,
            intercept_exceptions: x.exceptions,
            intercept_misc1: x.misc1,
            intercept_misc2: x.misc2,
            intercept_misc3: x.misc3,
            guest_asid: 1,
            tlb_control: 0,
            virtual_interrupt: virtual_interrupt(g),
            interrupt_state: interrupt_state(g.shadow),
            event_injection: eventinj(g.injection),
            next_rip: if g.injection is Some && nrips(caps) {
                rip
            } else {
                v.control.next_rip
            },
            ..v.control
        },
        save: Save {
            rip,
            s_cet: 0,
            spec_ctrl: if spec_ctrl_virt(caps) {
                b.spec_ctrl_view()
            } else {
                0
            },
            ..v.save
        },
    }
}

/// The VMCB that `Block::compose` leaves for an entry of block `b` on a processor with
/// capabilities `caps`: `entered`'s, with INVLPGB's intercept if `invlpgb` (Fn8000_0008_EBX[3]),
/// a step's intercepts `step` of exceptions (008h) and of vector 3 (00Ch), ASID `asid`, and
/// TLB_CONTROL `tlb`, and with the block's RIP and next RIP, which `advance_for_injection` writes
/// after it. Once advanced, it passes VMRUN's checks exactly when `entered`'s does
/// (`proofs::lemma_composed_checks`).
pub open spec fn composed(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
) -> Vmcb {
    let v = b.page()@;
    let e = entered(caps, b);
    Vmcb {
        control: Control {
            intercept_exceptions: e.control.intercept_exceptions | step.0,
            intercept_misc1: e.control.intercept_misc1 | step.1,
            intercept_misc3: e.control.intercept_misc3 | flag(invlpgb, INVLPGB),
            guest_asid: asid,
            tlb_control: tlb,
            next_rip: v.control.next_rip,
            ..e.control
        },
        save: Save { rip: v.save.rip, ..e.save },
    }
}

/// The VMCB with which VMRUN enters block `b`, once `Block::compose` and then
/// `advance_for_injection` have written it: `composed`'s, with `entered`'s RIP and next RIP.
pub open spec fn at_vmrun(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
) -> Vmcb {
    let c = composed(caps, b, invlpgb, step, asid, tlb);
    let e = entered(caps, b);
    Vmcb {
        control: Control { next_rip: e.control.next_rip, ..c.control },
        save: Save { rip: e.save.rip, ..c.save },
    }
}

/// VMCB `v` leaves every APIC feature off (hv-virt's `Processor::apic_unvirtualized`): its
/// virtual-interrupt word (060h) sets nothing but V_INTR_MASKING (bit 24), V_IGN_TPR (bit 20), and
/// V_IRQ (bit 8), so the AVIC's and the x2AVIC's enables (bits 31 and 30) are clear, as are virtual
/// NMIs' and virtual GIF's, and V_TPR is 0. It sets V_IRQ only with V_IGN_TPR and the VINTR
/// intercept (00Ch bit 4), so the CPU never delivers that virtual interrupt, which exits first, and
/// never weighs it against V_TPR (APM Vol. 2 §15.21.4, §15.21.6, §15.29). V_INTR_MASKING, which a
/// child's block sets, doesn't count: with it, the guest's RFLAGS.IF no longer masks physical
/// interrupts and its CR8 reaches only V_TPR (§15.21.1, §15.21.2), and a child's CR8 accesses exit
/// anyway. An entry's later steps keep it, since they keep the word and only add intercepts
/// (`at_vmrun`, `proofs::lemma_apic_unvirtualized_at_vmrun`).
pub open spec fn apic_unvirtualized(v: Vmcb) -> bool {
    let w = v.control.virtual_interrupt;
    &&& w & !(V_INTR_MASKING | V_IGN_TPR | V_IRQ) == 0
    &&& w & V_IRQ != 0 ==> w & V_IGN_TPR != 0 && v.control.intercept_misc1 & VINTR != 0
}

/// Segment register `n` of view `s`, as the VMCB holds it.
pub open spec fn segment_of(s: GuestState, n: Name) -> Segment {
    Segment {
        selector: (s.reg)(Reg::Selector(n)) as u16,
        attributes: vmcb_attributes((s.reg)(Reg::Attributes(n))) as u16,
        limit: (s.reg)(Reg::Limit(n)) as u32,
        base: (s.reg)(Reg::Base(n)),
    }
}

/// A descriptor-table register with base `base` and limit `limit`, as the VMCB holds it.
pub open spec fn table_of(base: u64, limit: u64) -> Segment {
    Segment { selector: 0, attributes: 0, limit: limit as u32, base }
}

/// The state-save area that holds view `s` as the block's setters write it, with S_CET 0, as each
/// entry writes it: hv-virt's registers, with EFER.SVME set, SS's DPL as the CPL, and the SYSENTER
/// MSRs' low bits, and 0 in the fields that the view leaves out, the MSRs that VMLOAD moves, the
/// LBR records, and SPEC_CTRL's among them.
pub open spec fn save_of(s: GuestState) -> Save {
    let r = s.reg;
    Save {
        es: segment_of(s, Name::Es),
        cs: segment_of(s, Name::Cs),
        ss: segment_of(s, Name::Ss),
        ds: segment_of(s, Name::Ds),
        fs: segment_of(s, Name::Fs),
        gs: segment_of(s, Name::Gs),
        gdtr: table_of(r(Reg::GdtrBase), r(Reg::GdtrLimit)),
        ldtr: segment_of(s, Name::Ldtr),
        idtr: table_of(r(Reg::IdtrBase), r(Reg::IdtrLimit)),
        tr: segment_of(s, Name::Tr),
        cpl: view_cpl(s),
        efer: r(Reg::Efer) | SVME,
        cr4: r(Reg::Cr4),
        cr3: r(Reg::Cr3),
        cr0: r(Reg::Cr0),
        dr7: r(Reg::Dr7),
        dr6: r(Reg::Dr6),
        rflags: r(Reg::Rflags),
        rip: r(Reg::Rip),
        rsp: r(Reg::Gpr(4)),
        s_cet: 0,
        ssp: 0,
        isst_addr: 0,
        rax: r(Reg::Gpr(0)),
        star: 0,
        lstar: 0,
        cstar: 0,
        sfmask: 0,
        kernel_gs_base: 0,
        sysenter_cs: r(Reg::SysenterCs) & 0xffff,
        sysenter_esp: r(Reg::SysenterEsp) & 0xffff_ffff,
        sysenter_eip: r(Reg::SysenterEip) & 0xffff_ffff,
        cr2: r(Reg::Cr2),
        g_pat: r(Reg::Pat),
        dbgctl: 0,
        br_from: 0,
        br_to: 0,
        last_excp_from: 0,
        last_excp_to: 0,
        spec_ctrl: 0,
    }
}

/// The CPL of a guest in state `s`: SS's DPL, which the VMCB's CPL field holds.
pub open spec fn view_cpl(s: GuestState) -> u8 {
    (((s.reg)(Reg::Attributes(Name::Ss)) >> 5) & 3) as u8
}

/// A guest in state `s` is in virtual-8086 mode: RFLAGS.VM is set in protected mode, outside long
/// mode (`vmrun_cpl`).
pub open spec fn v86(s: GuestState) -> bool {
    bit((s.reg)(Reg::Cr0), 0) && bit((s.reg)(Reg::Rflags), 17) && !bit((s.reg)(Reg::Efer), 10)
}

/// Segment register `n` of view `s` is usable: it's present (P, bit 7), as hv-virt's view says.
pub open spec fn usable(s: GuestState, n: Name) -> bool {
    (s.reg)(Reg::Attributes(n)) & 0x80 != 0
}

/// A descriptor can express segment limit `limit`: it's at most FFFFFh, in bytes, or has bits 11:0
/// set, in 4-KByte units.
pub open spec fn expressible(limit: u64) -> bool {
    limit <= 0xf_ffff || limit & 0xfff == 0xfff
}

/// Segment register `n` of view `s` is one that the VMCB and the block hold, and that an exit gives
/// back as the view gives it:
/// - no attribute bit 11:8, which VMX reserves;
/// - its attribute bits that #VMEXIT and VMSAVE don't give back are already in the form that the
///   backend gives them after an exit (`view::spec::normalized`). VMX's checks ask for most of that
///   form too, but not for a non-conforming CS, a code CS in real mode, AVL clear, L clear outside
///   CS, D/B and the DPL clear in LDTR and TR, the bits but P clear in a null segment, or G clear
///   with a limit of at most FFFFFh;
/// - a limit that a descriptor can express, if the segment is usable;
/// - usable or not, a base whose bits the processor holds: bits 31:0 for ES, CS, SS, and DS, and a
///   canonical one for FS, GS, LDTR, and TR, which VMRUN and VMLOAD load only then (hv-hwspec's
///   `segment_loaded`). VMX's checks skip the bases of unusable ES, SS, DS, and LDTR.
///
/// The processor never makes the states that VMX's checks accept and these refuse.
pub open spec fn segment_holds(caps: SvmCaps, s: GuestState, n: Name) -> bool {
    let base = (s.reg)(Reg::Base(n));
    let a = vmcb_attributes((s.reg)(Reg::Attributes(n))) as u16;
    &&& reserved((s.reg)(Reg::Attributes(n))) == 0
    &&& normalized(segment_reg(n), a, (s.reg)(Reg::Limit(n)) as u32, view_cpl(s), v86(s)) == a
    &&& usable(s, n) ==> expressible((s.reg)(Reg::Limit(n)))
    &&& if n == Name::Es || n == Name::Cs || n == Name::Ss || n == Name::Ds {
        base >> 32 == 0
    } else {
        canonical(caps, base)
    }
}

/// RFLAGS value `x` has the values that the register's fixed bits read as (`rflags_held`): bit 1
/// set, and bits 3, 5, 15, and 63:22 clear. These are the forms that VMX's entry checks accept
/// (SDM Vol. 3C §29.3.1.4, hv-hwspec's `vmx::guest::guest_rip_rflags_ok`).
pub open spec fn rflags_fixed(x: u64) -> bool {
    rflags_held(x) | 2 == x
}

/// RFLAGS value `rflags` sets VM (bit 17) only in protected mode outside long mode, with CR0
/// `cr0` and IA32_EFER `efer`, where it selects virtual-8086 mode. Real and long mode ignore it,
/// and VMX's entry checks refuse it there (SDM Vol. 3C §29.3.1.4, hv-hwspec's
/// `vmx::guest::guest_rip_rflags_ok`), so a VMM sees one acceptance of it on both backends.
pub open spec fn vm_ok(rflags: u64, cr0: u64, efer: u64) -> bool {
    bit(rflags, 17) ==> bit(cr0, 0) && !bit(efer, 10)
}

/// View `s` is one that the VMCB and the block hold, and that an exit gives back as the view gives
/// it, on the bits that the registers hold (docs/architecture/svm-control-blocks.md, "Control
/// blocks"). CR0's, DR6's, and DR7's other bits, which read as fixed values, come back as the
/// processor saves them (hv-hwspec's `svm::state`, `cr0_held` and the like):
/// - RFLAGS' fixed bits have the values that they read as (`rflags_fixed`), as on VMX, so that a
///   VMM sees one acceptance of them on both backends. The model leaves the bits that a save gives
///   them unspecified, so the run path gives them those values after each exit
///   (`run::spec::settled`), and no run gives back a form that the next entry refuses;
/// - RFLAGS.VM is set only in protected mode outside long mode (`vm_ok`), as on VMX. The run path
///   clears it after an exit outside that mode, where the processor ignores it, so no run gives
///   back a VM that the next entry refuses either;
/// - each segment register is (`segment_holds`);
/// - SYSENTER_CS's bits 31:16, and SYSENTER_ESP's and SYSENTER_EIP's bits 63:32, are clear, since
///   the processor doesn't hold them;
/// - the GDTR and IDTR bases are canonical, as VMRUN loads them only then (`table_loaded`);
/// - SS's DPL, which is the VMCB's CPL field, is the CPL that VMRUN gives the guest: 0 in real
///   mode, and 3 in virtual-8086 mode (`vmrun_cpl`);
/// - EFER.SVME is clear: no guest is offered SVM, and the VMCB's, which VMRUN requires set, isn't
///   the view's;
/// - IA32_DEBUGCTL sets no bit but BTF (`DEBUGCTL_BTF`): the trampoline loads it for the run
///   (`run_msrs`), and no block virtualizes the LBR records. The root's AMD table completes BTF
///   alone, and a child's value is 0.
pub open spec fn holds(caps: SvmCaps, s: GuestState) -> bool {
    let r = s.reg;
    &&& rflags_fixed(r(Reg::Rflags))
    &&& vm_ok(r(Reg::Rflags), r(Reg::Cr0), r(Reg::Efer))
    &&& forall|n: Name| #[trigger] segment_holds(caps, s, n)
    &&& r(Reg::SysenterCs) >> 16 == 0
    &&& r(Reg::SysenterEsp) >> 32 == 0 && r(Reg::SysenterEip) >> 32 == 0
    &&& canonical(caps, r(Reg::GdtrBase)) && canonical(caps, r(Reg::IdtrBase))
    &&& save_of(s).cpl == vmrun_cpl(save_of(s))
    &&& r(Reg::Efer) & SVME == 0
    &&& r(Reg::DebugCtl) & !DEBUGCTL_BTF == 0
}

/// Guest state `s` has a #DB pending that an entry delivers, a single step or a breakpoint that DR7
/// enables (hv-virt's `event::debug_pending`), in an interrupt shadow. hv-svm delivers such a #DB
/// itself (`Block::take_debug`), and can't tell when it comes: under blocking by MOV SS, VMX's entry
/// holds it until after the next instruction, and keeps it over a software event's delivery, and
/// under blocking by STI, it delivers the #DB at once, or discards it for that delivery (SDM Vol. 3C
/// §29.7.3). The view's one shadow bit doesn't say which it is. No run leaves such a state: the
/// block has nothing pending while the guest runs, and hv ends the shadow where it completes an
/// instruction and owes the guest a single step for it.
pub open spec fn debug_in_shadow(s: GuestState) -> bool {
    s.shadow && debug_pending((s.reg)(Reg::PendingDebug), (s.reg)(Reg::Dr7))
}

/// The entry checks accept a guest in state `s` on a processor with capabilities `caps`, whatever
/// hv's controls (hv-virt's `Processor::accepts`): VMRUN's checks on the guest state (`save_ok`)
/// and on the guest's PAT (`vmrun::nested_ok`'s), and the refusals (`holds`, `debug_in_shadow`).
pub open spec fn accepts(caps: SvmCaps, s: GuestState) -> bool {
    &&& save_ok(caps, save_of(s))
    &&& pat_ok((s.reg)(Reg::Pat))
    &&& holds(caps, s)
    &&& !debug_in_shadow(s)
}

/// Nested paging's checks on controls `c`: `vmrun::nested_ok`'s, without the guest's PAT.
pub open spec fn nested_controls_ok(caps: SvmCaps, c: Control) -> bool {
    &&& np(caps)
    &&& c.nested_cr3 & (mask(63, 52) | mask(11, 0)) == 0
    &&& phys_addr_ok(caps, c.nested_cr3)
}

/// The VP's IA32_SPEC_CTRL in block `b` sets only the block's bits of it (`spec_ctrl_bits`), which
/// the trampoline's WRMSR, or VMRUN's load of SPEC_CTRL's field, then takes. A canonical block's
/// VP's value always does: the entry checks check it again, in case the processor wrote another.
pub open spec fn spec_ctrl_ok(b: Block) -> bool {
    b.spec_ctrl_view() & !b.spec_ctrl_bits() == 0
}

/// The entry checks on the controls with which block `b` enters on a processor with capabilities
/// `caps` (`entered`), leaving any injection aside (hv-virt's `Processor::controls_ok`): VMRUN's
/// checks on the VMCB but those that `accepts` takes, and the bound on the VP's IA32_SPEC_CTRL.
pub open spec fn controls_ok(caps: SvmCaps, b: Block) -> bool {
    let v = entered(caps, b);
    let c = Control { event_injection: 0, ..v.control };
    &&& vmcb_modeled(caps, v)
    &&& control_ok(caps, c, v.save)
    &&& nested_controls_ok(caps, c)
    &&& spec_ctrl_ok(b)
}

/// An entry of block `b` on a processor with capabilities `caps` passes the entry checks (T8;
/// hv-virt's `Processor::valid`): VMRUN's consistency checks on the VMCB that it enters with
/// (`vmrun_checks_pass`), the refusals of view states that the VMCB can't hold (`holds`) and of a #DB
/// pending in an interrupt shadow (`debug_in_shadow`), and the bound on the VP's IA32_SPEC_CTRL
/// (`spec_ctrl_ok`).
pub open spec fn valid(caps: SvmCaps, b: Block) -> bool {
    &&& vmrun_checks_pass(caps, entered(caps, b))
    &&& holds(caps, b.guest().state())
    &&& !debug_in_shadow(b.guest().state())
    &&& spec_ctrl_ok(b)
}

} // verus!
