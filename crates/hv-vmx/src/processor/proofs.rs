// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry split for VMX: a canonical block's entry checks split into the ones on the controls
//! that it enters with and the ones on its guest's view (`lemma_valid_splits`, T7), and the former
//! pass on every CPU for every block whose controls hv keeps well formed for the capabilities
//! that the CPUs share (`lemma_controls_ok`). The guest half holds because a canonical block's
//! guest state and the one that its view stands for (`spec::guest`) pass the checks alike
//! (`lemma_guest_view`): the view holds every register that the checks read but the kind of the
//! shadow, the enabled-breakpoint bit of the pending debug exceptions, and the PDPTEs, which the
//! checks don't tell apart where RFLAGS.IF is set, read only with RTM's bit, and read only under
//! PAE paging. Also what taking a block's controls for an entry again keeps
//! (`lemma_adopted_again`), and that controls that pass the checks leave every APIC feature off
//! (`lemma_apic_unvirtualized`).

use hv_hwspec::bits::{bit, mask};
use hv_hwspec::regs::{IA32_EFER, Reg as HwReg};
use hv_hwspec::vmx::caps::{VmxCaps, allowed_settings};
use hv_hwspec::vmx::controls::{
    VmcsControls, controls_allowed, controls_modeled, event_injection_ok, execution_controls_ok,
};
use hv_hwspec::vmx::entry::{Vmcs, vm_entry_checks_pass};
use hv_hwspec::vmx::guest::{
    VmcsGuest, guest_control_registers_ok, guest_modeled, guest_non_register_state_ok,
    guest_pdptes_ok, guest_rip_rflags_ok, guest_segments_ok, guest_state_ok, pdpte_ok,
};
use hv_hwspec::vmx::host::{VmcsHost, host_state_ok};
use hv_intrinsics::vmx::Switch;
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::controls_wf;
use hv_virt::caps::Caps as Shared;
use hv_virt::event::Injection;
use hv_virt::exit::spec::fits;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::guest::proofs::lemma_regs;
use hv_virt::guest::spec::{GuestState, cr0_switch};
use hv_virt::guest::{Activity, Reg, Segment};
use hv_virt::held::Held;
use vstd::prelude::*;

use super::spec::{
    accepts, access_rights, apic_unvirtualized, child_kept, controls, controls_pass, cpu_ok,
    entry_ran, fields_concluded, fields_switched, gave, gave_up_on, guest, handed_back, holds_read,
    plain, ran_once, reached, read_with, readied, recorded, said, same_end, soft_concluded,
    soft_switched, spec_ctrl_concluded, took, unblocked, undone,
};
use crate::block::Block;
use crate::block::spec::{canonical_controls, canonical_guest, canonical_rights};
use crate::caps::spec::{narrowed, requirements_met};
use crate::cpu::Cpu;
use crate::cpu::spec::switch;
use crate::processor::Gave;
use crate::run;
use crate::run::fields::{self, child_due, due, held, kept, of};
use crate::run::soft_spec::{
    SPEC_CTRL, at, general, gpr, in_mode, own, passed_on, passes, put_back, ran, ran_as, soft,
    switched, waits,
};
use crate::view::spec as view;
use crate::vmcs::spec::{adopted, code_switches, entered, transitions_switch};

pub mod exits;

verus! {

/// A processor stays what `cpu_ok` says once hv narrows its IA32_DEBUGCTL bits to those in
/// `debugctl` (`Cpu::share`): neither its offer nor the checks on its host state read them.
pub(crate) proof fn lemma_narrowed_cpu(
    caps: VmxCaps,
    keyid_bits: u64,
    hypervisor: bool,
    shared: Shared,
    host: VmcsHost,
    debugctl: u64,
)
    requires
        cpu_ok(caps, keyid_bits, hypervisor, shared, host),
    ensures
        cpu_ok(narrowed(caps, debugctl), keyid_bits, hypervisor, shared, host),
{
    crate::caps::proofs::lemma_narrowed_bits(caps.debugctl_supported, debugctl);
}

/// The controls that `msr` forces on, plus `chosen`, which it allows to be 1, are an allowed
/// setting, if it allows the controls that it forces on.
proof fn lemma_allowed(msr: u64, chosen: u64)
    requires
        msr & 0xffff_ffff & !(msr >> 32) == 0,
        chosen & !(msr >> 32) == 0,
        chosen >> 32 == 0,
    ensures
        allowed_settings(msr, ((msr & 0xffff_ffff) | chosen) as u32),
{
    let v = (msr & 0xffff_ffff) | chosen;
    assert(((v as u32) as u64) == v && msr & 0xffff_ffff & !v == 0 && v & !(msr >> 32) == 0)
        by (bit_vector)
        requires
            v == (msr & 0xffff_ffff) | chosen,
            msr & 0xffff_ffff & !(msr >> 32) == 0,
            chosen & !(msr >> 32) == 0,
            chosen >> 32 == 0,
    ;
}

/// An entry's controls, once the exit cleared their injection (`now`), take from the processor
/// what the block's controls `c` took, so adopting them again changes nothing that
/// `Processor::controls_ok` reads. They're canonical if `c` was and NMIs exit.
pub(crate) proof fn lemma_adopted_again(
    caps: VmxCaps,
    c: VmcsControls,
    now: VmcsControls,
    root: u64,
    tag: u64,
    root_vp: bool,
    efer: u64,
)
    requires
        now == (VmcsControls {
            event: 0,
            event_error_code: 0,
            entry_instruction_length: 0,
            ..view::in_mode(adopted(caps, c, root, tag, root_vp), efer)
        }),
    ensures
        plain(adopted(caps, now, root, tag, root_vp)) == plain(
            adopted(caps, c, root, tag, root_vp),
        ),
        canonical_controls(c) && c.pin & 8 != 0 ==> canonical_controls(now),
{
    let (fp, f1, f2, fe) = (caps.pinbased, caps.procbased, caps.procbased2, caps.entry);
    let (pin, proc1, proc2) = (c.pin, c.proc1, c.proc2);
    let (ap, a1, a2, ae) = (now.pin, now.proc1, now.proc2, now.entry);
    let n = crate::vmcs::spec::optional(root_vp);
    assert({
        &&& ((fp & 0xffff_ffff) | (ap as u64 & 0x29)) as u32 == ap
        &&& ((f1 & 0xffff_ffff) | 0x9200_0008 | (a1 as u64 & 0x6040_0c84) | (if a1 & 0x18_0000
            == 0x18_0000 {
            0x18_0000u64
        } else {
            0
        })) as u32 == a1
        &&& ((f2 & 0xffff_ffff) | 0xa2 | (n & (f2 >> 32)) | (a2 as u64 & 0x40)) as u32 == a2
        &&& a1 & 0x8000_0000 != 0 && a2 & 0x80 != 0 && ae & 0xc004 == 0xc004
        &&& (pin & 0x20 != 0) == (pin & 8 != 0) && pin & 8 != 0 ==> (ap & 0x20 != 0) == (ap & 8
            != 0)
    }) by (bit_vector)
        requires
            ap == ((fp & 0xffff_ffff) | (pin as u64 & 0x29)) as u32,
            a1 == ((f1 & 0xffff_ffff) | 0x9200_0008 | (proc1 as u64 & 0x6040_0c84) | (if proc1
                & 0x18_0000 == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            })) as u32,
            a2 == ((f2 & 0xffff_ffff) | 0xa2 | (n & (f2 >> 32)) | (proc2 as u64 & 0x40)) as u32,
            n == 0x8000u64 | 0x0410_1008u64 || n == 0x8000u64 | (0x0410_1008u64 & !0x0400_0000u64),
            ae == ((fe & 0xffff_ffff) | 0xc004) as u32 | 0x200 || ae == ((fe & 0xffff_ffff)
                | 0xc004) as u32 & !0x200,
    ;
    assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
}

/// Bit `i` of `v`, for the bits that the checks read, as a mask (`bit`).
proof fn lemma_bit_masks()
    ensures
        1u64 << 0u64 == 1 && 1u64 << 1u64 == 2 && 1u64 << 2u64 == 4 && 1u64 << 3u64 == 8,
        1u64 << 4u64 == 0x10 && 1u64 << 5u64 == 0x20 && 1u64 << 6u64 == 0x40,
        1u64 << 7u64 == 0x80 && 1u64 << 9u64 == 0x200 && 1u64 << 12u64 == 0x1000,
        1u64 << 14u64 == 0x4000 && 1u64 << 15u64 == 0x8000 && 1u64 << 16u64 == 0x1_0000,
        1u64 << 22u64 == 0x40_0000 && 1u64 << 25u64 == 0x200_0000,
        1u64 << 31u64 == 0x8000_0000,
        mask(2, 0) == 7 && mask(5, 3) == 0x38 && mask(11, 7) == 0xf80,
        mask(63, 12) == 0xffff_ffff_ffff_f000,
        mask(11, 4) == 0xff0 && mask(63, 17) == 0xffff_ffff_fffe_0000,
        mask(10, 8) == 0x700 && mask(24, 16) == 0x1ff_0000,
{
    assert(1u64 << 0u64 == 1 && 1u64 << 1u64 == 2 && 1u64 << 2u64 == 4 && 1u64 << 3u64 == 8)
        by (bit_vector);
    assert(1u64 << 4u64 == 0x10 && 1u64 << 5u64 == 0x20 && 1u64 << 6u64 == 0x40) by (bit_vector);
    assert(1u64 << 7u64 == 0x80 && 1u64 << 9u64 == 0x200 && 1u64 << 12u64 == 0x1000)
        by (bit_vector);
    assert(1u64 << 14u64 == 0x4000 && 1u64 << 15u64 == 0x8000 && 1u64 << 16u64 == 0x1_0000)
        by (bit_vector);
    assert(1u64 << 22u64 == 0x40_0000 && 1u64 << 25u64 == 0x200_0000) by (bit_vector);
    assert(1u64 << 31u64 == 0x8000_0000) by (bit_vector);
    assert(mask(2, 0) == 7 && mask(5, 3) == 0x38 && mask(11, 7) == 0xf80) by (compute);
    assert(mask(63, 12) == 0xffff_ffff_ffff_f000) by (compute);
    assert(mask(11, 4) == 0xff0 && mask(63, 17) == 0xffff_ffff_fffe_0000) by (compute);
    assert(mask(10, 8) == 0x700 && mask(24, 16) == 0x1ff_0000) by (compute);
}

/// The control checks with the controls `e` that a canonical block with no injection enters with
/// are the ones on those controls without the windows and the IA-32e mode control (`plain`): the
/// processor allows the windows and IA-32e mode guest, which hv requires, and the NMI window comes
/// with virtual NMIs, which come with NMI exits in a canonical block.
proof fn lemma_controls_split(
    caps: VmxCaps,
    c: VmcsControls,
    root: u64,
    tag: u64,
    root_vp: bool,
    efer: u64,
    cr0: u64,
    host: VmcsHost,
)
    requires
        requirements_met(caps),
        canonical_controls(c),
        view::injection(c.event, c.event_error_code, c.entry_instruction_length) is None,
        view::nmi_window(c.proc1) ==> c.pin & 8 != 0,
    ensures
        ({
            let a = adopted(caps, c, root, tag, root_vp);
            let e = view::in_mode(a, efer);
            &&& controls_modeled(e) == controls_modeled(plain(a))
            &&& hv_hwspec::vmx::controls::controls_ok(caps, e, cr0)
                == hv_hwspec::vmx::controls::controls_ok(caps, plain(a), 0)
            &&& host_state_ok(caps, e, host) == host_state_ok(caps, plain(a), host)
            &&& !e.injects(0) && !e.injects(2)
            &&& !bit(e.event as u64, 31)
        }),
{
    lemma_bit_masks();
    let a = adopted(caps, c, root, tag, root_vp);
    let e = view::in_mode(a, efer);
    let p = plain(a);
    let (f1, fe, fp) = (caps.procbased, caps.entry, caps.pinbased);
    let (e1, ee, ep, p1, pe, ev) = (e.proc1, e.entry, e.pin, p.proc1, p.entry, c.event);
    let (pin, proc1) = (c.pin, c.proc1);
    assert({
        &&& p1 == e1 & !0x40_0004 && pe == ee & !0x200
        &&& (e1 as u64) & !0xffd9_fffe == (p1 as u64) & !0xffd9_fffe
        &&& (ee as u64) & !0x2_d3ff == (pe as u64) & !0x2_d3ff
        &&& (f1 & 0xffff_ffff & !(e1 as u64) == 0) == (f1 & 0xffff_ffff & !(p1 as u64) == 0)
        &&& ((e1 as u64) & !(f1 >> 32) == 0) == ((p1 as u64) & !(f1 >> 32) == 0)
        &&& (fe & 0xffff_ffff & !(ee as u64) == 0) == (fe & 0xffff_ffff & !(pe as u64) == 0)
        &&& ((ee as u64) & !(fe >> 32) == 0) == ((pe as u64) & !(fe >> 32) == 0)
        &&& (e1 as u64) & (1u64 << 22u64) != 0 ==> (ep as u64) & (1u64 << 5u64) != 0
        &&& (p1 as u64) & (1u64 << 22u64) == 0
        &&& ((e1 as u64) & (1u64 << 25u64) != 0) == ((p1 as u64) & (1u64 << 25u64) != 0)
        &&& ((e1 as u64) & (1u64 << 28u64) != 0) == ((p1 as u64) & (1u64 << 28u64) != 0)
        &&& ((e1 as u64) & (1u64 << 31u64) != 0) == ((p1 as u64) & (1u64 << 31u64) != 0)
        &&& (ev as u64) & (1u64 << 31u64) == 0
    }) by (bit_vector)
        requires
            ep == ((fp & 0xffff_ffff) | (pin as u64 & 0x29)) as u32,
            e1 == ((f1 & 0xffff_ffff) | 0x9200_0008 | (proc1 as u64 & 0x6040_0c84) | (if proc1
                & 0x18_0000 == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            })) as u32,
            p1 == e1 & !0x40_0004,
            ee == ((fe & 0xffff_ffff) | 0xc004) as u32 | 0x200 || ee == ((fe & 0xffff_ffff)
                | 0xc004) as u32 & !0x200,
            pe == ((fe & 0xffff_ffff) | 0xc004) as u32 & !0x200,
            f1 & 0xffff_ffff & !0xf600_65f2u64 == 0,
            fe & 0xffff_ffff & !0xd1ffu64 == 0,
            0xb258_0c8cu64 & !(f1 >> 32) == 0,
            0xc204u64 & !(fe >> 32) == 0,
            proc1 & 0x40_0000 != 0 ==> pin & 8 != 0,
            (pin & 0x20 != 0) == (pin & 8 != 0),
            ev & 0x8000_0000 == 0,
    ;
    assert(controls_allowed(caps, e) == controls_allowed(caps, p));
    assert(execution_controls_ok(caps, e) == execution_controls_ok(caps, p));
    assert(event_injection_ok(caps, e, cr0) && event_injection_ok(caps, p, 0)) by {
        assert(0u64 & (1u64 << 31u64) == 0) by (bit_vector);
    }
}

/// The checks on guest state `g` read the controls only through unrestricted guest, loading the
/// debug controls, IA32_PAT, and IA32_EFER, IA-32e mode guest, and the injection, so two sets of
/// controls that agree on those, and inject nothing, check `g` alike.
proof fn lemma_guest_controls(caps: VmxCaps, e: VmcsControls, r: VmcsControls, g: VmcsGuest)
    requires
        e.unrestricted_guest() == r.unrestricted_guest(),
        e.load_debug_controls() == r.load_debug_controls(),
        e.ia32e_guest() == r.ia32e_guest(),
        e.entry_load_pat() == r.entry_load_pat(),
        e.entry_load_efer() == r.entry_load_efer(),
        !bit(e.event as u64, 31) && !bit(r.event as u64, 31),
    ensures
        guest_state_ok(caps, e, g) == guest_state_ok(caps, r, g),
{
    assert(!e.injects(0) && !r.injects(0) && !e.injects(2) && !r.injects(2));
    assert(guest_control_registers_ok(caps, e, g) == guest_control_registers_ok(caps, r, g));
    assert(guest_segments_ok(caps, e, g) == guest_segments_ok(caps, r, g));
    assert(guest_rip_rflags_ok(caps, e, g) == guest_rip_rflags_ok(caps, r, g));
    assert(guest_non_register_state_ok(caps, e, g) == guest_non_register_state_ok(caps, r, g));
    assert(guest_pdptes_ok(caps, e, g) == guest_pdptes_ok(caps, r, g));
}

/// Access rights that are canonical are what `view::access_rights` makes of their attributes.
proof fn lemma_rights_round_trip(ar: u32)
    requires
        canonical_rights(ar),
    ensures
        super::spec::access_rights(view::attributes(ar)) == ar,
{
    if ar & 0x1_0000 != 0 {
        assert(((ar & 0xff7f) as u64) & 0x80 == 0 && (((ar & 0xff7f) as u64) as u32) | 0x1_0000
            == ar) by (bit_vector)
            requires
                ar < 0x2_0000 && ar & 0x1_0000 != 0 && ar & 0x80 == 0,
        ;
    } else {
        assert(((ar & 0xffff) as u64) & 0x80 != 0 && (((ar & 0xffff) as u64) as u32) == ar)
            by (bit_vector)
            requires
                ar < 0x2_0000 && ar & 0x1_0000 == 0 && ar & 0x80 != 0,
        ;
    }
}

/// Segment register `seg` of a canonical block `b` comes back whole from `b`'s view
/// (`spec::descriptor`): its canonical access rights come back from their attributes.
proof fn lemma_view_segment(b: Block, seg: Segment)
    requires
        canonical_rights(crate::block::spec::descriptor(b.vmcs.checked.guest, seg).access_rights),
    ensures
        super::spec::descriptor(b.guest().state(), seg) == crate::block::spec::descriptor(
            b.vmcs.checked.guest,
            seg,
        ),
{
    lemma_regs(Reg::Selector(seg));
    lemma_regs(Reg::Base(seg));
    lemma_regs(Reg::Limit(seg));
    lemma_regs(Reg::Attributes(seg));
    lemma_rights_round_trip(
        crate::block::spec::descriptor(b.vmcs.checked.guest, seg).access_rights,
    );
}

/// The registers that a canonical block `b`'s view holds whole come back from it (`guest`).
proof fn lemma_view_scalars(b: Block)
    requires
        canonical_guest(b.vmcs.checked.guest),
    ensures
        ({
            let g = b.vmcs.checked.guest;
            let v = guest(b.guest().state());
            &&& v.cr0 == g.cr0 && v.cr3 == g.cr3 && v.cr4 == g.cr4 && v.dr7 == g.dr7
            &&& v.rip == g.rip && v.rflags == g.rflags && v.debugctl == g.debugctl
            &&& v.sysenter_esp == g.sysenter_esp && v.sysenter_eip == g.sysenter_eip
            &&& v.pat == g.pat && v.efer == g.efer && v.gdtr_base == g.gdtr_base
            &&& v.idtr_base == g.idtr_base && v.gdtr_limit == g.gdtr_limit
            &&& v.idtr_limit == g.idtr_limit && v.activity == g.activity
            &&& v.link_pointer == g.link_pointer
        }),
{
    reveal(canonical_guest);
    let g = b.vmcs.checked.guest;
    lemma_regs(Reg::Cr0);
    lemma_regs(Reg::Cr3);
    lemma_regs(Reg::Cr4);
    lemma_regs(Reg::Dr7);
    lemma_regs(Reg::Rip);
    lemma_regs(Reg::Rflags);
    lemma_regs(Reg::DebugCtl);
    lemma_regs(Reg::SysenterEsp);
    lemma_regs(Reg::SysenterEip);
    lemma_regs(Reg::Pat);
    lemma_regs(Reg::Efer);
    lemma_regs(Reg::GdtrBase);
    lemma_regs(Reg::IdtrBase);
    lemma_regs(Reg::GdtrLimit);
    lemma_regs(Reg::IdtrLimit);
    let (gl, il) = (g.gdtr_limit, g.idtr_limit);
    assert(((gl & 0xffff) as u64) as u32 == gl && ((il & 0xffff) as u64) as u32 == il)
        by (bit_vector)
        requires
            gl <= 0xffff && il <= 0xffff,
    ;
}

/// The guest state that a canonical block `b`'s view stands for (`guest`) is `b`'s own but for
/// the kind of the shadow, the enabled-breakpoint bit of the pending debug exceptions, and the
/// PDPTEs, none of which the view holds.
proof fn lemma_view_fields(b: Block)
    requires
        canonical_guest(b.vmcs.checked.guest),
    ensures
        ({
            let g = b.vmcs.checked.guest;
            let v = guest(b.guest().state());
            v == (VmcsGuest {
                interruptibility: v.interruptibility,
                pending_debug: v.pending_debug,
                pdpte0: 0,
                pdpte1: 0,
                pdpte2: 0,
                pdpte3: 0,
                ..g
            })
        }),
{
    reveal(canonical_guest);
    lemma_view_scalars(b);
    lemma_view_segment(b, Segment::Es);
    lemma_view_segment(b, Segment::Cs);
    lemma_view_segment(b, Segment::Ss);
    lemma_view_segment(b, Segment::Ds);
    lemma_view_segment(b, Segment::Fs);
    lemma_view_segment(b, Segment::Gs);
    lemma_view_segment(b, Segment::Ldtr);
    lemma_view_segment(b, Segment::Tr);
}

/// Guest state `g` of a canonical block and `g` with interruptibility state `vi` and pending debug
/// exceptions `vp` as the block's view stands for them, and no PDPTEs, pass the checks with
/// controls `r` alike, where `r`'s IA-32e mode control is the guest's EFER.LMA and the guest
/// doesn't page in PAE mode: the checks don't tell blocking by STI from blocking by MOV SS where
/// RFLAGS.IF is set, read the enabled-breakpoint bit only with RTM's, and read the PDPTEs only
/// under PAE paging.
proof fn lemma_checks_alike(caps: VmxCaps, r: VmcsControls, g: VmcsGuest, vi: u32, vp: u64)
    requires
        canonical_guest(g),
        r.ia32e_guest() == (g.efer & 0x400 != 0),
        !(g.cr0 & 0x8000_0000 != 0 && g.cr4 & 0x20 != 0 && g.efer & 0x400 == 0),
        vi == (if g.interruptibility & 3 != 0 {
            2u32
        } else {
            0
        }) | (if g.interruptibility & 8 != 0 {
            8u32
        } else {
            0
        }),
        vp == (((g.pending_debug & 0xf) | (g.pending_debug >> 14 & 1) << 4) & 0xf) | (((
        g.pending_debug & 0xf) | (g.pending_debug >> 14 & 1) << 4) >> 4 & 1) << 14,
    ensures
        ({
            let v = VmcsGuest {
                interruptibility: vi,
                pending_debug: vp,
                pdpte0: 0,
                pdpte1: 0,
                pdpte2: 0,
                pdpte3: 0,
                ..g
            };
            &&& guest_modeled(g) == guest_modeled(v)
            &&& guest_state_ok(caps, r, g) == guest_state_ok(caps, r, v)
        }),
{
    reveal(canonical_guest);
    lemma_bit_masks();
    let v = VmcsGuest {
        interruptibility: vi,
        pending_debug: vp,
        pdpte0: 0,
        pdpte1: 0,
        pdpte2: 0,
        pdpte3: 0,
        ..g
    };
    let (i, p, rf) = (g.interruptibility, g.pending_debug, g.rflags);
    assert(mask(11, 4) | 0xa000 | mask(63, 17) == 0xffff_ffff_fffe_aff0u64) by (compute);
    assert({
        &&& ((i as u64) & 1 != 0 || (i as u64) & 2 != 0) == ((vi as u64) & 1 != 0 || (vi as u64) & 2
            != 0)
        &&& (i as u64) >> 5u64 == 0 && (vi as u64) >> 5u64 == 0
        &&& !((i as u64) & 1 != 0 && (i as u64) & 2 != 0) && !((vi as u64) & 1 != 0 && (vi as u64)
            & 2 != 0)
        &&& ((i as u64) & 1 != 0 ==> rf & 0x200 != 0) && (vi as u64) & 1 == 0
        &&& (i as u64) & 4 == 0 && (vi as u64) & 4 == 0 && (i as u64) & 0x10 == 0 && (vi as u64)
            & 0x10 == 0
        &&& ((i as u64) & 8 != 0) == ((vi as u64) & 8 != 0)
        &&& p & 0xffff_ffff_fffe_aff0 == 0 && vp & 0xffff_ffff_fffe_aff0 == 0
        &&& (p & 0x4000 != 0) == (vp & 0x4000 != 0) && p & 0x1_0000 == 0 && vp & 0x1_0000 == 0
    }) by (bit_vector)
        requires
            i & !0xb == 0 && i & 3 != 3,
            i & 1 != 0 ==> rf & 0x200 != 0,
            vi == (if i & 3 != 0 {
                2u32
            } else {
                0
            }) | (if i & 8 != 0 {
                8u32
            } else {
                0
            }),
            p & !0x500f == 0,
            vp == (((p & 0xf) | (p >> 14 & 1) << 4) & 0xf) | (((p & 0xf) | (p >> 14 & 1) << 4) >> 4
                & 1) << 14,
    ;
    assert(guest_control_registers_ok(caps, r, g) == guest_control_registers_ok(caps, r, v));
    assert(guest_segments_ok(caps, r, g) == guest_segments_ok(caps, r, v));
    assert(guest_rip_rflags_ok(caps, r, g) == guest_rip_rflags_ok(caps, r, v));
    assert(guest_non_register_state_ok(caps, r, g) == guest_non_register_state_ok(caps, r, v));
    assert(guest_pdptes_ok(caps, r, g) && guest_pdptes_ok(caps, r, v));
}

/// The guest state of a canonical block `b` and the one that its view stands for (`guest`) pass
/// the checks with controls `r` alike, where `r`'s IA-32e mode control is the guest's EFER.LMA
/// and the guest doesn't page in PAE mode (`lemma_view_fields`, `lemma_checks_alike`).
pub(crate) proof fn lemma_guest_view(caps: VmxCaps, r: VmcsControls, b: Block)
    requires
        canonical_guest(b.vmcs.checked.guest),
        r.ia32e_guest() == (b.vmcs.checked.guest.efer & 0x400 != 0),
        !b.guest().state().pae(),
    ensures
        guest_modeled(b.vmcs.checked.guest) == guest_modeled(guest(b.guest().state())),
        guest_state_ok(caps, r, b.vmcs.checked.guest) == guest_state_ok(
            caps,
            r,
            guest(b.guest().state()),
        ),
{
    let g = b.vmcs.checked.guest;
    let s = b.guest().state();
    let v = guest(s);
    lemma_view_fields(b);
    lemma_regs(Reg::Cr0);
    lemma_regs(Reg::Cr4);
    lemma_regs(Reg::Efer);
    lemma_regs(Reg::PendingDebug);
    assert((s.reg)(Reg::Cr0) == g.cr0 && (s.reg)(Reg::Cr4) == g.cr4 && (s.reg)(Reg::Efer)
        == g.efer);
    assert((s.reg)(Reg::PendingDebug) == view::pending_debug(g.pending_debug));
    lemma_checks_alike(caps, r, g, v.interruptibility, v.pending_debug);
}

/// `Processor::lemma_valid_splits` for a CPU that keeps its invariant: the entry checks on a
/// canonical block with no injection, whose NMI window comes with NMI exits and whose guest
/// doesn't page in PAE mode, are the control checks (`controls_pass`) and the checks on its
/// view's guest state (`accepts`).
pub(crate) proof fn lemma_valid_splits(caps: VmxCaps, host: VmcsHost, b: Block)
    requires
        requirements_met(caps),
        b.is_canonical(),
        b.guest().injection is None,
        b.guest().nmi_window ==> b.guest().intercepts.nmi,
        !b.guest().state().pae(),
    ensures
        ({
            let a = adopted(caps, b.vmcs.checked.controls, b.nested_root, b.vp_tag, !b.child);
            let g = b.vmcs.checked.guest;
            vm_entry_checks_pass(
                caps,
                Vmcs { controls: view::in_mode(a, g.efer), host, guest: g },
                b.launched,
                b.launched,
            ) == (controls_pass(caps, plain(a), host) && accepts(caps, b.guest().state()))
        }),
{
    reveal(accepts);
    lemma_bit_masks();
    let c = b.vmcs.checked.controls;
    let g = b.vmcs.checked.guest;
    let a = adopted(caps, c, b.nested_root, b.vp_tag, !b.child);
    let e = view::in_mode(a, g.efer);
    let s = b.guest().state();
    let r = controls(s);
    lemma_controls_split(caps, c, b.nested_root, b.vp_tag, !b.child, g.efer, g.cr0, host);
    lemma_regs(Reg::Efer);
    assert((s.reg)(Reg::Efer) == g.efer);
    assert(0u64 & (1u64 << 31u64) == 0) by (bit_vector);
    let (e1, e2, ee, ev) = (e.proc1, e.proc2, e.entry, e.event);
    let efer = g.efer;
    let (f1, f2, fe) = (caps.procbased, caps.procbased2, caps.entry);
    let (proc1, proc2, n) = (c.proc1, c.proc2, crate::vmcs::spec::optional(!b.child));
    assert({
        &&& (e1 as u64) & (1u64 << 31u64) != 0 && (e2 as u64) & (1u64 << 7u64) != 0
        &&& (ee as u64) & (1u64 << 2u64) != 0 && (ee as u64) & (1u64 << 14u64) != 0
        &&& (ee as u64) & (1u64 << 15u64) != 0
        &&& ((ee as u64) & (1u64 << 9u64) != 0) == (efer & 0x400 != 0)
        &&& 0x8000_0000u64 & (1u64 << 31u64) != 0 && 0x80u64 & (1u64 << 7u64) != 0
        &&& 0xc004u64 & (1u64 << 2u64) != 0 && 0xc004u64 & (1u64 << 14u64) != 0
        &&& 0xc004u64 & (1u64 << 15u64) != 0 && 0xc004u64 & (1u64 << 9u64) == 0
        &&& 0xc204u64 & (1u64 << 2u64) != 0 && 0xc204u64 & (1u64 << 14u64) != 0
        &&& 0xc204u64 & (1u64 << 15u64) != 0 && 0xc204u64 & (1u64 << 9u64) != 0
    }) by (bit_vector)
        requires
            e1 == ((f1 & 0xffff_ffff) | 0x9200_0008 | (proc1 as u64 & 0x6040_0c84) | (if proc1
                & 0x18_0000 == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            })) as u32,
            e2 == ((f2 & 0xffff_ffff) | 0xa2 | (n & (f2 >> 32)) | (proc2 as u64 & 0x40)) as u32,
            efer & 0x400 != 0 ==> ee == ((fe & 0xffff_ffff) | 0xc004) as u32 | 0x200,
            efer & 0x400 == 0 ==> ee == ((fe & 0xffff_ffff) | 0xc004) as u32 & !0x200,
    ;
    lemma_guest_controls(caps, e, r, g);
    lemma_guest_view(caps, r, b);
}

/// `Processor::lemma_controls_ok` for a CPU that keeps its invariant: the control checks pass for
/// a canonical block whose controls are well formed for the capabilities that the CPU shows
/// hv-virt (`controls_wf`), since hv's entries take what the CPU forces on and allows from the
/// CPU itself (`adopted`), the CPU allows every exit that those capabilities do, and its host
/// state passes (`cpu_ok`).
pub(crate) proof fn lemma_controls_ok(
    caps: VmxCaps,
    keyid_bits: u64,
    hypervisor: bool,
    shared: Shared,
    host: VmcsHost,
    b: Block,
)
    requires
        cpu_ok(caps, keyid_bits, hypervisor, shared, host),
        b.is_canonical(),
        controls_wf(&b, shared),
    ensures
        controls_pass(
            caps,
            plain(adopted(caps, b.vmcs.checked.controls, b.nested_root, b.vp_tag, !b.child)),
            host,
        ),
{
    lemma_bit_masks();
    let c = b.vmcs.checked.controls;
    let (root, tag) = (b.nested_root, b.vp_tag);
    let a = adopted(caps, c, root, tag, !b.child);
    let p = plain(a);
    let x = b.guest().intercepts;
    assert(crate::offer::spec::offer(caps, keyid_bits, hypervisor).allows(x));
    let (fp, f1, f2, fx, fe) = (
        caps.pinbased,
        caps.procbased,
        caps.procbased2,
        caps.exit,
        caps.entry,
    );
    let (pin, proc1, proc2, n) = (c.pin, c.proc1, c.proc2, crate::vmcs::spec::optional(!b.child));
    let (pp, p1, p2, px, pe) = (p.pin, p.proc1, p.proc2, p.exit, p.entry);
    // The controls that the CPU forces on, plus the ones that hv and the block chose, which the
    // CPU allows: hv's because hv requires them, and the block's exits because the capabilities
    // that they were checked against are within the CPU's offer.
    let chosen1 = 0x9200_0008u64 | (proc1 as u64 & 0x6000_0c80) | (if proc1 & 0x18_0000
        == 0x18_0000 {
        0x18_0000u64
    } else {
        0
    });
    let chosen2 = 0xa2u64 | (n & (f2 >> 32)) | (proc2 as u64 & 0x40);
    assert({
        &&& (pin as u64 & 0x29) & !(fp >> 32) == 0 && (pin as u64 & 0x29) >> 32 == 0
        &&& p1 == ((f1 & 0xffff_ffff) | chosen1) as u32
        &&& p2 == ((f2 & 0xffff_ffff) | chosen2) as u32
        &&& chosen1 & !(f1 >> 32) == 0 && chosen1 >> 32 == 0
        &&& chosen2 & !(f2 >> 32) == 0 && chosen2 >> 32 == 0
        &&& 0x3c_0204u64 & !(fx >> 32) == 0 && 0xc004u64 & !(fe >> 32) == 0
        &&& pe == ((fe & 0xffff_ffff) | 0xc004) as u32
        &&& (pp as u64) & !0x7f == 0 && (p1 as u64) & !0xffd9_fffe == 0
        &&& (p2 as u64) & !0x4619_9cee == 0 && (px as u64) & !0x0fff_efff == 0
        &&& (pe as u64) & !0x2_d3ff == 0
        &&& (p1 as u64) & (1u64 << 31u64) != 0 && (p2 as u64) & (1u64 << 1u64) != 0
        &&& (p2 as u64) & (1u64 << 7u64) != 0 && (p2 as u64) & (1u64 << 25u64) == 0
        &&& (p1 as u64) & (1u64 << 22u64) == 0 && (px as u64) & (1u64 << 22u64) == 0
        &&& (pp as u64) & (1u64 << 3u64) != 0
    }) by (bit_vector)
        requires
            pp == ((fp & 0xffff_ffff) | (pin as u64 & 0x29)) as u32,
            p1 == ((f1 & 0xffff_ffff) | 0x9200_0008 | (proc1 as u64 & 0x6040_0c84) | (if proc1
                & 0x18_0000 == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            })) as u32 & !0x40_0004,
            p2 == ((f2 & 0xffff_ffff) | 0xa2 | (n & (f2 >> 32)) | (proc2 as u64 & 0x40)) as u32,
            n == 0x8000u64 | 0x0410_1008u64 || n == 0x8000u64 | (0x0410_1008u64 & !0x0400_0000u64),
            px == ((fx & 0xffff_ffff) | 0x3c_0204) as u32,
            pe == ((fe & 0xffff_ffff) | 0xc004) as u32 & !0x200,
            chosen1 == 0x9200_0008u64 | (proc1 as u64 & 0x6000_0c80) | (if proc1 & 0x18_0000
                == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            }),
            chosen2 == 0xa2u64 | (n & (f2 >> 32)) | (proc2 as u64 & 0x40),
            0x29u64 & !(fp >> 32) == 0 && fp & 0xffff_ffff & !0x3fu64 == 0,
            0xb258_0c8cu64 & !(f1 >> 32) == 0 && f1 & 0xffff_ffff & !0xf600_65f2u64 == 0,
            0xa2u64 & !(f2 >> 32) == 0 && f2 & 0xffff_ffff & !0xa2u64 == 0,
            0x3c_0204u64 & !(fx >> 32) == 0 && fx & 0xffff_ffff & !0x3f_6fffu64 == 0,
            0xc204u64 & !(fe >> 32) == 0 && fe & 0xffff_ffff & !0xd1ffu64 == 0,
            proc1 & 0x800 != 0 ==> f1 & (1u64 << 43u64) != 0,
            proc1 & 0x4000_0000 != 0 ==> f1 & (1u64 << 62u64) != 0,
            proc1 & 0x18_0000 == 0x18_0000 ==> f1 & (1u64 << 51u64) != 0 && f1 & (1u64 << 52u64)
                != 0,
            proc2 & 0x40 != 0 ==> f2 & (1u64 << 38u64) != 0,
            pin & 8 != 0,
    ;
    assert(0x3c_0204u64 >> 32 == 0 && 0xc004u64 >> 32 == 0) by (bit_vector);
    lemma_allowed(fp, pin as u64 & 0x29);
    lemma_allowed(f1, chosen1);
    lemma_allowed(f2, chosen2);
    lemma_allowed(fx, 0x3c_0204);
    lemma_allowed(fe, 0xc004);
    assert(controls_allowed(caps, p));
    // The addresses: the bitmaps and the EPT root lie below the width that the CPUs share, so
    // below this CPU's, and the VPID is the block's tag, which is 1 to FFFFh.
    let w = shared.phys_width;
    let pw = hv_hwspec::vmx::caps::phys_width(caps);
    assert(w <= pw && pw <= 52);
    let (io_a, io_b, msr) = (c.io_bitmap_a, c.io_bitmap_b, c.msr_bitmap);
    let cap = caps.ept_vpid_cap;
    assert({
        &&& io_a >> pw == 0 && io_b >> pw == 0 && msr >> pw == 0 && root >> pw == 0
        &&& root & 0xfff == 0
        &&& ((root | 0x1e) & 7) >> 0u64 == 6 && ((root | 0x1e) & 0x38) >> 3u64 == 3
        &&& (root | 0x1e) & (1u64 << 6u64) == 0 && (root | 0x1e) & (1u64 << 7u64) == 0
        &&& (root | 0x1e) & 0xf80 == 0 && ((root | 0x1e) & 0xffff_ffff_ffff_f000) >> pw == 0
        &&& cap & (1u64 << 6u64) != 0 && cap & (1u64 << 14u64) != 0
    }) by (bit_vector)
        requires
            io_a >> w == 0 && io_b >> w == 0 && msr >> w == 0 && root >> w == 0,
            w <= pw && pw <= 52,
            root % 4096 == 0,
            cap & 0x0601_0610_4040 == 0x0601_0610_4040,
    ;
    assert(tag as u16 != 0);
    assert(execution_controls_ok(caps, p));
    assert(event_injection_ok(caps, p, 0)) by {
        assert(0u64 & (1u64 << 31u64) == 0) by (bit_vector);
    }
    assert(controls_modeled(p));
    assert(host_state_ok(caps, p, host));
}

/// `Processor::lemma_apic_unvirtualized` for a CPU that keeps its invariant: controls within
/// hv-hwspec's model leave every APIC feature off, since the model covers none of them
/// (`PIN_MODELED`, `PROC1_MODELED`, and `PROC2_MODELED`), and the VM-entry checks that a valid
/// block passes hold only of such controls (`vm_entry_checks_pass`).
pub(crate) proof fn lemma_apic_unvirtualized(c: VmcsControls)
    requires
        controls_modeled(c),
    ensures
        apic_unvirtualized(c),
{
    let (pin, proc1, proc2) = (c.pin as u64, c.proc1 as u64, c.proc2_in_effect());
    assert(pin & !0x7fu64 == 0 ==> pin & 0x80 == 0) by (bit_vector);
    assert(proc1 & !0xffd9_fffeu64 == 0 ==> proc1 & 0x22_0000 == 0) by (bit_vector);
    assert(proc2 & !0x4619_9ceeu64 == 0 ==> proc2 & 0x311 == 0) by (bit_vector);
}

/// What `enter` hands back when the guest didn't run, or when hv puts the block back: the view of the
/// block that it entered with, but for the injection, which the entry took out of the controls, and
/// with NMIs unblocked if `planned` is one (`unblocked`).
pub(crate) proof fn lemma_put_back(pre: Block, post: Block, planned: Option<Injection>)
    requires
        post.vmcs.checked.guest == unblocked(pre.vmcs.checked.guest, planned),
        post.vmcs.gprs == pre.vmcs.gprs,
        post.vmcs.unchecked == pre.vmcs.unchecked,
        post.vmcs.soft == pre.vmcs.soft,
        post.vmcs.checked.controls == (VmcsControls {
            event: 0,
            event_error_code: 0,
            entry_instruction_length: 0,
            ..pre.vmcs.checked.controls
        }),
        post.filter == pre.filter,
        post.timer == pre.timer,
        post.nested_root == pre.nested_root,
        post.vp_tag == pre.vp_tag,
        post.spec_ctrl == pre.spec_ctrl,
    ensures
        post.guest() == (hv_virt::guest::spec::Guest {
            injection: None,
            nmi_blocked: pre.guest().nmi_blocked && planned != Some(Injection::Nmi),
            ..pre.guest()
        }),
{
    let x = pre.vmcs.checked.guest.interruptibility;
    assert((x & !8u32) & 3 == x & 3 && (x & !8u32) & 8 == 0) by (bit_vector);
    assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
    assert(post.guest().regs =~= pre.guest().regs);
}

/// A run keeps every part of a block's view that the guest can't change (`ran`), when it kept the
/// VMCS fields that the view reads beside the guest state, the bits of CR0 and CR4 that hv owns,
/// and the controls, but for the injection that the entry took out of them.
pub(crate) proof fn lemma_kept_view(pre: Block, post: Block)
    requires
        post.vmcs.checked.controls == (VmcsControls {
            event: 0,
            event_error_code: 0,
            entry_instruction_length: 0,
            ..pre.vmcs.checked.controls
        }),
        post.vmcs.unchecked.exception_bitmap == pre.vmcs.unchecked.exception_bitmap,
        post.vmcs.unchecked.cr0_mask == pre.vmcs.unchecked.cr0_mask,
        post.vmcs.unchecked.cr0_read_shadow == pre.vmcs.unchecked.cr0_read_shadow,
        post.vmcs.unchecked.cr4_mask == pre.vmcs.unchecked.cr4_mask,
        post.vmcs.unchecked.cr4_read_shadow == pre.vmcs.unchecked.cr4_read_shadow,
        post.vmcs.unchecked.tsc_offset == pre.vmcs.unchecked.tsc_offset,
        post.vmcs.checked.guest.cr0 & pre.vmcs.unchecked.cr0_mask == pre.vmcs.checked.guest.cr0
            & pre.vmcs.unchecked.cr0_mask,
        post.vmcs.checked.guest.cr4 & pre.vmcs.unchecked.cr4_mask == pre.vmcs.checked.guest.cr4
            & pre.vmcs.unchecked.cr4_mask,
        post.filter == pre.filter,
        post.timer == pre.timer,
        post.nested_root == pre.nested_root,
        post.vp_tag == pre.vp_tag,
    ensures
        hv_virt::guest::spec::ran(pre.guest(), post.guest()),
{
    assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
    lemma_regs(Reg::Cr0);
    lemma_regs(Reg::Cr4);
}

/// Writing a block's host state, its controls, and the host's IA32_SYSENTER_CS keeps the registers
/// that its view shows (`Block::reg_view`), which read none of those. `Processor::ready` gets this
/// from here, where the registers' map is compared on its own.
pub(crate) proof fn lemma_same_regs(pre: Block, post: Block)
    requires
        post.vmcs.checked.guest == pre.vmcs.checked.guest,
        post.vmcs.unchecked == (crate::vmcs::Unchecked {
            host_sysenter_cs: post.vmcs.unchecked.host_sysenter_cs,
            ..pre.vmcs.unchecked
        }),
        post == (Block {
            vmcs: crate::vmcs::Vmcs {
                checked: post.vmcs.checked,
                unchecked: post.vmcs.unchecked,
                ..pre.vmcs
            },
            ..pre
        }),
    ensures
        post.guest().regs == pre.guest().regs,
{
    assert(post.guest().regs =~= pre.guest().regs);
}

/// A child's run whose guest state kept what `spec::child_kept` says, from block `pre` to block
/// `post`, kept what hv-virt's `Processor::enter` promises of the view: IA32_DEBUGCTL gained no
/// bit, and the guest is active, or has the activity that it had.
pub(crate) proof fn lemma_child_kept(pre: Block, post: Block)
    requires
        child_kept(pre.vmcs.checked.guest, post.vmcs.checked.guest),
    ensures
        post.guest().reg(Reg::DebugCtl) & !pre.guest().reg(Reg::DebugCtl) == 0,
        post.guest().activity == Activity::Active || post.guest().activity == pre.guest().activity,
{
    lemma_regs(Reg::DebugCtl);
}

/// What an entry did with the registers that hv-vmx's code switches (`soft_switched`), from
/// processor `p` and block `b` to processor `q` and block `c`: what its run did, with outcome
/// `outcome`, from the block that `enter` prepared (`pre`) to the one that the run left (`after`),
/// and what `Cpu::conclude` then handed back (`c`'s shadow) with exit `concluded`, which `enter`
/// reports as `exit`, where the entry ended as `ended` records.
pub(crate) proof fn lemma_soft_switched(
    p: Cpu,
    b: Block,
    q: Cpu,
    c: Block,
    pre: Block,
    after: Block,
    outcome: Result<run::Exit, run::NotRun>,
    concluded: Exit,
    exit: Exit,
    ended: Gave,
)
    requires
        own(pre.vmcs, pre.child) == own(b.vmcs, b.child),
        c.child == b.child,
        !(outcome matches Err(run::NotRun::Failed(_))),
        switched(outcome, p.soft, own(pre.vmcs, pre.child), q.soft, own(after.vmcs, pre.child)),
        soft_concluded(
            own(pre.vmcs, pre.child),
            own(after.vmcs, pre.child),
            outcome,
            own(c.vmcs, pre.child),
            concluded,
            ended,
        ),
        undone(c.spec_gave()) == undone(ended),
        exit == concluded || exit is Unsupported && concluded.entered(),
    ensures
        soft_switched(p, b, q, c, exit),
{
    reveal(switched);
    reveal(soft_concluded);
    reveal(soft_switched);
    reveal(ran);
    reveal(waits);
    let (g, a, h) = (own(pre.vmcs, pre.child), own(after.vmcs, pre.child), own(c.vmcs, pre.child));
    if outcome is Ok {
        assert(q.soft.runs().len() == p.soft.runs().len() + 1);
    }
    if undone(ended) {
        run::lemma_put_back(p.soft, g, q.soft, a, h);
    }
}

/// What `enter` records of an unsupported exit (`spec::gave`): the reason `g` that `conclude` gave
/// of exit `info` with report `m`, from processor `p` and block `b`, or that hv refuses the access
/// to a control register that `info` is (`exits::confirm_cr`), where that made exit `r`
/// unsupported. Neither keeping the refusal in processor `q` nor the report and the reason in block
/// `c` changes either.
pub(crate) proof fn lemma_gave(
    p: Cpu,
    b: Block,
    q: Cpu,
    c: Block,
    m: hv_spec::exit::ExitInfo,
    g: Gave,
    info: ExitInfo,
    r: ExitInfo,
)
    requires
        q == (Cpu { refused: q.refused, ..p }),
        c == (Block { exit_report: c.exit_report, gave: c.gave, ..b }),
        c.exit_report@ == m,
        if r.exit is Unsupported && !(info.exit is Unsupported) {
            c.gave@ matches Gave::Refused(e, _, _) && e == info.exit
        } else {
            c.gave@ == g
        },
        info.exit is Unsupported ==> gave(p, b, m, g),
        info.exit is CrAccess ==> fits(b.guest(), info.exit),
        info.exit.described(m),
        r == info || (info.exit is CrAccess && !b.guest().cr_exit_ok(info.exit)
            && r.exit is Unsupported),
    ensures
        r.exit is Unsupported ==> gave(q, c, c.exit_report@, c.gave@),
{
    reveal(gave);
    assert(b.guest().regs =~= c.guest().regs);
    assert(b.guest() == c.guest());
    if r.exit is Unsupported && info.exit is Unsupported {
        if let Gave::Unfit(v, s, _) = g {
            let (x, y) = (
                Block { vmcs: v, spec_ctrl: s, ..b },
                Block { vmcs: v, spec_ctrl: s, ..c },
            );
            assert(x.guest().regs =~= y.guest().regs);
            assert(x.guest() == y.guest());
            assert(p.spec_valid(&x) == q.spec_valid(&y));
        }
        assert(gave(q, c, m, g));
    } else if r.exit is Unsupported {
        assert(gave(q, c, m, c.gave@));
    }
}

/// How the processor took exit `info` with report `m` (`spec::took`), as `conclude` gave it for block
/// `b`, `g`, stays how it took the exit `r` with which `enter` ends, once block `c` keeps it: `info`
/// itself, or the unsupported exit that hv makes of an access to a control register that it refuses
/// (`exits::confirm_cr`).
pub(crate) proof fn lemma_took(
    b: Block,
    c: Block,
    m: hv_spec::exit::ExitInfo,
    g: Gave,
    info: ExitInfo,
    r: ExitInfo,
)
    requires
        c == (Block { exit_report: c.exit_report, gave: c.gave, ..b }),
        took(g, m, info, b),
        if r.exit is Unsupported && !(info.exit is Unsupported) {
            g matches Gave::Decoded(raw, v) ==> c.gave@ == Gave::Refused(info.exit, raw, v)
        } else {
            c.gave@ == g
        },
        r == info || (info.exit is CrAccess && r == (ExitInfo {
            exit: Exit::Unsupported { reason: info.reason },
            ..info
        })),
    ensures
        took(c.gave@, m, r, c),
        same_end(g, c.gave@),
{
    reveal(took);
    assert(b.guest().regs =~= c.guest().regs);
    match g {
        Gave::Decoded(raw, v) | Gave::Refused(_, raw, v) => lemma_holds_read(b, c, v, raw),
        _ => {},
    }
}

/// Block `c`, which is `b` with another report of its exit, holds what VMREADs gave in shadow `v`
/// after exit `e` where `b` does (`spec::holds_read`).
proof fn lemma_holds_read(b: Block, c: Block, v: crate::vmcs::Vmcs, e: run::Exit)
    requires
        c == (Block { exit_report: c.exit_report, gave: c.gave, ..b }),
    ensures
        holds_read(b, v, e) ==> holds_read(c, v, e),
{
    let (x, y) = (Block { vmcs: v, ..b }, Block { vmcs: v, ..c });
    assert(b.guest().regs =~= c.guest().regs);
    assert(x.guest().regs =~= y.guest().regs);
}

/// VMREADs gave the guest state of shadow `w` after exit `e` (`run::spec::read_back`) if they gave
/// `v`'s, and it's the same.
pub(crate) proof fn lemma_read_back_kept(v: crate::vmcs::Vmcs, w: crate::vmcs::Vmcs, e: run::Exit)
    requires
        w.checked.guest == v.checked.guest,
        w.unchecked == v.unchecked,
    ensures
        run::spec::read_back(v, e) ==> run::spec::read_back(w, e),
{
    reveal(run::spec::guest_read);
    reveal(run::spec::read_back);
}

/// The processor took no exit that `enter` reports, or one that it put the block back for
/// (`spec::took`): `enter` ends with the unsupported exit of a put-back, `info`, for the reason `g`.
pub(crate) proof fn lemma_took_put_back(
    g: Gave,
    m: hv_spec::exit::ExitInfo,
    info: ExitInfo,
    b: Block,
)
    requires
        info.exit == (Exit::Unsupported { reason: u32::MAX }),
        match g {
            Gave::Invalid(_) => info.reason == 0,
            Gave::Unfit(_, _, raw) | Gave::Unkept(_, _, raw) => run::spec::read(raw) && info.reason
                == raw.reason,
            _ => false,
        },
    ensures
        took(g, m, info, b),
{
    reveal(took);
}

/// hv learns of each NMI's and each machine check's exit (`said`). `conclude` says that the entry of
/// block `b` ended as `g` records, with report `m` and exit `info` (`took`), and `enter` reports exit
/// `e`, and records the entry as `h`, as for `lemma_took`.
pub(crate) proof fn lemma_said(
    b: Block,
    g: Gave,
    m: hv_spec::exit::ExitInfo,
    info: ExitInfo,
    e: Exit,
    h: Gave,
)
    requires
        took(g, m, info, b),
        info.exit.described(m),
        info.wf(),
        e == info.exit || info.exit is CrAccess && e is Unsupported,
        if e is Unsupported && !(info.exit is Unsupported) {
            g matches Gave::Decoded(raw, v) ==> h == Gave::Refused(info.exit, raw, v)
        } else {
            h == g
        },
    ensures
        said(h, e, gave_up_on(g, e)),
{
    reveal(took);
    if let Gave::Decoded(raw, _) = g {
        // A machine check that failed the entry has basic reason 41, and the other two have 0.
        assert(0x8000_0029u32 & 0xffff == 0x29) by (bit_vector);
        crate::exits::proofs::lemma_reasons();
        if raw.reason != 0x8000_0029 && !(info.exit is Unsupported) {
            crate::exits::proofs::lemma_acted_on(m, info.exit);
        }
    }
}

/// What `Cpu::run` added to the processor's record (`ran_once`), from processor `p` and block `b` to
/// `q` and `c`: what `run::run` says of its run, with outcome `outcome`, for the switch that the
/// processor's mitigations ask for (`before`), which the run left as `after`.
pub(crate) proof fn lemma_ran_once(
    p: Cpu,
    b: Block,
    q: Cpu,
    c: Block,
    outcome: Result<run::Exit, run::NotRun>,
    before: Switch,
    after: Switch,
)
    requires
        !(outcome matches Err(run::NotRun::Failed(_))),
        switched(outcome, p.soft, own(b.vmcs, b.child), q.soft, own(c.vmcs, b.child)),
        outcome is Ok ==> ran_as(q.soft.runs().last(), b.vmcs, b.child, before, after),
        outcome matches Ok(exit) ==> exit == run::spec::exit_in(q.soft.runs().last().saved)
            && fields::ran(q.soft.runs().last(), b.vmcs, c.vmcs),
        before == switch(p.spec_mitigations(), p.spec_host().ds, b.child, b.spec_ctrl),
        c.spec_ctrl == after.guest_spec_ctrl,
    ensures
        ran_once(p, b, q, c, outcome),
{
    reveal(ran_once);
    reveal(switched);
    reveal(ran);
    reveal(waits);
}

/// What `Cpu::run` did in the registers that hv switches itself (`passes`), from processor `p` to `q`,
/// whose run (`ran_once`) had outcome `outcome`: what `run::run` says of what the processor held in
/// them, `before`, and holds, `after`.
pub(crate) proof fn lemma_passes(
    p: Cpu,
    b: Block,
    q: Cpu,
    c: Block,
    outcome: Result<run::Exit, run::NotRun>,
    before: Held,
    after: Held,
)
    requires
        ran_once(p, b, q, c, outcome),
        outcome is Ok ==> passed_on(q.spec_runs().last(), before, after),
        outcome is Err ==> after == before,
    ensures
        passes(p.spec_runs(), q.spec_runs(), before, after),
{
    reveal(ran_once);
    reveal(passes);
}

/// What an entry ran (`entry_ran`), from processor `p` and block `b` to `q` and `c`: what its run
/// did, with outcome `outcome`, from the processor and the block that `enter` prepared (`m`, `pre`)
/// to those that the run left (`n`, `after`), and what `Cpu::conclude` then handed back of
/// IA32_SPEC_CTRL, with exit `concluded`, which `enter` reports as `info`, where the entry ended as
/// `ended` records. And what the entry did with the registers that the VM transitions switch
/// (`fields_switched`), and that what the block records of its exit is the run's (`recorded`).
pub(crate) proof fn lemma_entry_ran(
    p: Cpu,
    b: Block,
    m: Cpu,
    pre: Block,
    n: Cpu,
    after: Block,
    q: Cpu,
    c: Block,
    outcome: Result<run::Exit, run::NotRun>,
    concluded: Exit,
    info: ExitInfo,
    ended: Gave,
)
    requires
        pre.vmcs == readied(p, b) && pre.child == b.child && pre.spec_ctrl == b.spec_ctrl,
        pre.guest() == b.guest(),
        m == (Cpu { cached: m.cached, ..p }),
        ran_once(m, pre, n, after, outcome),
        spec_ctrl_concluded(pre.spec_ctrl, after.spec_ctrl, outcome, c.spec_ctrl, concluded, ended),
        fields_concluded(
            pre.guest(),
            after.vmcs,
            outcome,
            c.guest(),
            c.vmcs,
            info.interrupted,
            ended,
        ),
        same_end(ended, c.spec_gave()),
        reached(ended) == (match outcome {
            Ok(raw) => Some(raw),
            Err(_) => None,
        }),
        read_with(ended) matches Some(v) ==> v.checked.guest == after.vmcs.checked.guest
            && v.unchecked == after.vmcs.unchecked,
        q.soft == n.soft,
        info.exit == concluded || info.exit is Unsupported && concluded is CrAccess,
        canonical_guest(b.vmcs.checked.guest),
        canonical_guest(c.vmcs.checked.guest),
    ensures
        entry_ran(p, b, q, c, info.exit),
        fields_switched(p, b, q, c, info.interrupted),
        recorded(p, q, c),
{
    reveal(ran_once);
    reveal(entry_ran);
    assert(recorded(p, q, c)) by {
        reveal(recorded);
        reveal(fields::ran);
    }
    if outcome is Ok {
        assert(q.soft.runs().len() == p.soft.runs().len() + 1);
    }
    lemma_fields_switched(p, b, m, pre, n, after, q, c, outcome, info.interrupted, ended);
}

/// What an entry did with the registers that the VM transitions switch (`fields_switched`), by the
/// same steps as `lemma_entry_ran`'s.
proof fn lemma_fields_switched(
    p: Cpu,
    b: Block,
    m: Cpu,
    pre: Block,
    n: Cpu,
    after: Block,
    q: Cpu,
    c: Block,
    outcome: Result<run::Exit, run::NotRun>,
    interrupted: Option<Injection>,
    ended: Gave,
)
    requires
        pre.vmcs == readied(p, b) && pre.guest() == b.guest(),
        m == (Cpu { cached: m.cached, ..p }),
        ran_once(m, pre, n, after, outcome),
        fields_concluded(pre.guest(), after.vmcs, outcome, c.guest(), c.vmcs, interrupted, ended),
        undone(c.spec_gave()) == undone(ended),
        q.soft == n.soft,
        canonical_guest(b.vmcs.checked.guest),
        canonical_guest(c.vmcs.checked.guest),
    ensures
        fields_switched(p, b, q, c, interrupted),
{
    reveal(ran_once);
    reveal(fields_concluded);
    reveal(fields_switched);
    if outcome is Ok {
        let run = q.soft.runs().last();
        let e = pre.vmcs.checked.controls;
        assert(q.soft.runs().len() == p.soft.runs().len() + 1);
        crate::vmcs::proofs::lemma_entry_controls(&p, &b);
        crate::vmcs::proofs::lemma_entered(e);
        fields::lemma_written(run.prepared, pre.vmcs.launched);
        fields::lemma_view_mode(b);
        reveal(fields::ran);
        assert forall|r: HwReg| transitions_switch(r) implies #[trigger] (run.found)(r) == due(
            b.guest(),
            r,
        ) by {
            assert(fields::moved(e, r));
            fields::lemma_view(b, e, r);
        }
        if fields::same(after.vmcs, c.vmcs) {
            reveal(fields::same);
            fields::lemma_view_mode(c);
            let x = HwReg::Msr(IA32_EFER);
            assert(held(of(c.vmcs), x) == held(of(after.vmcs), x));
            assert forall|r: HwReg| transitions_switch(r) implies kept(
                (b.guest().cr0_owned.mask, b.guest().cr4_owned.mask),
                r,
                #[trigger] (run.left)(r),
                due(c.guest(), r),
            ) by {
                assert(fields::moved(e, r));
                fields::lemma_view(c, e, r);
                assert(held(of(c.vmcs), r) == held(of(after.vmcs), r));
            }
        }
    }
}

/// What an entry did for a child, by `enter`'s own contracts, in the interface's words (hv-virt's
/// `Processor::lemma_own`), from processor `p` and block `b` to `q` and `c`, with exit `info`: the child
/// didn't run, and the same is due to it (`fields::child_due`), or it ran once, found that, and hv took
/// what it left, or put the block back. `on` says whether hv switches IA32_SPEC_CTRL on `p`.
pub(crate) proof fn lemma_own(on: bool, p: Cpu, b: Block, q: Cpu, c: Block, info: ExitInfo)
    requires
        on == (p.spec_mitigations().spec_ctrl is Some),
        b.child,
        entry_ran(p, b, q, c, info.exit),
        soft_switched(p, b, q, c, info.exit),
        fields_switched(p, b, q, c, info.interrupted),
        hv_virt::guest::spec::ran(b.guest(), c.guest()),
    ensures
        p.spec_runs().is_prefix_of(q.spec_runs()),
        q.spec_runs().len() <= p.spec_runs().len() + 1,
        info.exit is Gated ==> q.spec_runs() == p.spec_runs(),
        !info.exit.may_be_made() ==> q.spec_runs().len() > p.spec_runs().len(),
        q.spec_runs().len() == p.spec_runs().len() ==> forall|r: HwReg|
            fields::exact(on, r) ==> #[trigger] child_due(c.guest(), r) == child_due(b.guest(), r),
        q.spec_runs().len() > p.spec_runs().len() ==> {
            let run = q.spec_runs().last();
            &&& forall|r: HwReg|
                fields::exact(on, r) ==> #[trigger] (run.found)(r) == child_due(b.guest(), r)
            &&& fields::takes(on, run, c.guest()) || {
                &&& info.exit is Unsupported || info.exit == (Exit::MachineCheck { entry: true })
                &&& forall|r: HwReg|
                    fields::exact(on, r) ==> #[trigger] (run.found)(r) == child_due(c.guest(), r)
            }
        },
{
    let (runs, run) = (q.spec_runs(), q.spec_runs().last());
    let back = undone(c.spec_gave());
    assert({
        &&& runs == p.spec_runs() && back || runs == p.spec_runs().push(run)
        &&& back ==> c.guest().regs == b.guest().regs
    }) by {
        reveal(fields_switched);
    }
    assert({
        &&& info.exit is Gated ==> runs == p.spec_runs()
        &&& back ==> info.exit is Unsupported || !info.exit.entered()
        &&& back ==> c.guest().spec_ctrl == b.guest().spec_ctrl
    }) by {
        reveal(entry_ran);
    }
    assert forall|r: HwReg| back && fields::exact(on, r) implies #[trigger] child_due(c.guest(), r)
        == child_due(b.guest(), r) by {
        lemma_same_due(b.guest(), c.guest(), r);
    }
    if runs.len() > p.spec_runs().len() {
        assert forall|r: HwReg| fields::exact(on, r) implies #[trigger] (run.found)(r) == child_due(
            b.guest(),
            r,
        ) by {
            lemma_own_found(on, p, b, q, c, info, r);
        }
        if back {
            assert(info.exit is Unsupported || !info.exit.entered() && !(info.exit is Gated)) by {
                reveal(entry_ran);
            }
        } else {
            assert forall|r: HwReg| fields::exact(on, r) implies kept(
                (c.guest().cr0_owned.mask, c.guest().cr4_owned.mask),
                r,
                #[trigger] (run.left)(r),
                child_due(c.guest(), r),
            ) by {
                lemma_own_left(on, p, b, q, c, info, r);
            }
        }
    }
}

/// What's due to a child goes by its registers alone, IA32_SPEC_CTRL among them (`fields::child_due`).
pub(crate) proof fn lemma_same_due(
    g: hv_virt::guest::spec::Guest,
    h: hv_virt::guest::spec::Guest,
    r: HwReg,
)
    requires
        forall|x: Reg| #[trigger] g.reg(x) == h.reg(x),
        r == SPEC_CTRL ==> g.spec_ctrl == h.spec_ctrl,
    ensures
        child_due(g, r) == child_due(h, r),
{
}

/// A child that ran found in register `r` what was due to it (`lemma_own`).
proof fn lemma_own_found(on: bool, p: Cpu, b: Block, q: Cpu, c: Block, info: ExitInfo, r: HwReg)
    requires
        on == (p.spec_mitigations().spec_ctrl is Some),
        b.child,
        entry_ran(p, b, q, c, info.exit),
        soft_switched(p, b, q, c, info.exit),
        fields_switched(p, b, q, c, info.interrupted),
        q.spec_runs() == p.spec_runs().push(q.spec_runs().last()),
        fields::exact(on, r),
    ensures
        (q.spec_runs().last().found)(r) == child_due(b.guest(), r),
{
    let run = q.spec_runs().last();
    assert(q.spec_runs().len() == p.spec_runs().len() + 1);
    lemma_soft_view(b, r);
    if transitions_switch(r) {
        reveal(fields_switched);
    } else if r == SPEC_CTRL {
        reveal(entry_ran);
    } else {
        let g = own(b.vmcs, b.child);
        assert((run.found)(r) == in_mode(b.guest().mode(), r, run::soft_spec::due(p.soft, g, r)))
            by {
            assert(run.entered_in() == b.guest().mode()) by {
                reveal(fields_switched);
            }
            reveal(soft_switched);
            reveal(ran);
            reveal(put_back);
            reveal(waits);
        }
        run::lemma_loaded(p.soft, r, at(g.soft, r));
    }
}

/// What a child that ran left in register `r` is due to it next, but for the bits of CR0 and CR4 that hv
/// owns, unless hv undid the entry (`lemma_own`).
proof fn lemma_own_left(on: bool, p: Cpu, b: Block, q: Cpu, c: Block, info: ExitInfo, r: HwReg)
    requires
        on == (p.spec_mitigations().spec_ctrl is Some),
        b.child,
        entry_ran(p, b, q, c, info.exit),
        soft_switched(p, b, q, c, info.exit),
        fields_switched(p, b, q, c, info.interrupted),
        hv_virt::guest::spec::ran(b.guest(), c.guest()),
        q.spec_runs() == p.spec_runs().push(q.spec_runs().last()),
        !undone(c.spec_gave()),
        fields::exact(on, r),
    ensures
        kept(
            (c.guest().cr0_owned.mask, c.guest().cr4_owned.mask),
            r,
            (q.spec_runs().last().left)(r),
            child_due(c.guest(), r),
        ),
{
    let run = q.spec_runs().last();
    assert(q.spec_runs().len() == p.spec_runs().len() + 1);
    lemma_soft_view(c, r);
    if transitions_switch(r) {
        reveal(fields_switched);
    } else if r == SPEC_CTRL {
        reveal(entry_ran);
    } else {
        let h = own(c.vmcs, c.child);
        assert({
            &&& general(r) ==> (run.left)(r) == in_mode(c.guest().mode(), r, gpr(h.gprs, r) as int)
            &&& soft(r) ==> (run.left)(r) == at(h.soft, r)
        }) by {
            assert(run.exited_in == c.guest().mode()) by {
                reveal(fields_switched);
            }
            reveal(soft_switched);
            reveal(ran);
        }
    }
}

/// hv-virt sees in a child's block `b`, in register `r` that hv-vmx's code switches, but for DR6, what
/// its shadow says is due to the child (`run::soft_spec::due`), whatever the processor, and of
/// IA32_SPEC_CTRL, the block's own value. The transitions don't switch such a register.
proof fn lemma_soft_view(b: Block, r: HwReg)
    ensures
        r == SPEC_CTRL ==> !transitions_switch(r) && child_due(b.guest(), r) == b.spec_ctrl,
        code_switches(r, false) && r != HwReg::Dr(6) ==> {
            let own = own(b.vmcs, true);
            &&& !transitions_switch(r)
            &&& general(r) ==> child_due(b.guest(), r) == in_mode(
                b.guest().mode(),
                r,
                gpr(own.gprs, r) as int,
            )
            &&& soft(r) ==> child_due(b.guest(), r) == at(own.soft, r)
        },
        transitions_switch(r) ==> child_due(b.guest(), r) == due(b.guest(), r),
{
    crate::vmcs::proofs::lemma_switches(r, true);
    match r {
        HwReg::Gpr(n) => {
            if n < 16 {
                lemma_regs(Reg::Gpr(n));
            }
        },
        HwReg::Cr2 => {
            lemma_regs(Reg::Cr2);
        },
        HwReg::Dr(n) => {
            if n < 4 {
                lemma_regs(Reg::Dr(n));
            }
        },
        _ => {},
    }
}

/// Unblocking NMIs in guest state `g` where `planned` is an NMI's injection (`spec::unblocked`)
/// keeps it canonical, and leaves NMIs unblocked there.
pub(crate) proof fn lemma_unblocked(g: VmcsGuest, planned: Option<Injection>)
    ensures
        canonical_guest(g) ==> canonical_guest(unblocked(g, planned)),
        planned == Some(Injection::Nmi) ==> unblocked(g, planned).interruptibility & 8 == 0,
{
    reveal(canonical_guest);
    let x = g.interruptibility;
    assert((x & !8u32) & !0xbu32 == x & !0xbu32 && (x & !8u32) & 3 == x & 3 && (x & !8u32) & 1 == x
        & 1 && (x & !8u32) & 8 == 0) by (bit_vector);
}

/// Bit `i` of `v`, for the bits that a mode switch changes or reads, as a mask (`bit`), and the
/// masks of a segment's type and DPL.
proof fn lemma_switch_masks()
    ensures
        1u64 << 8u64 == 0x100 && 1u64 << 10u64 == 0x400 && 1u64 << 13u64 == 0x2000,
        1u64 << 17u64 == 0x2_0000 && 1u64 << 23u64 == 0x80_0000,
        mask(3, 0) == 0xf && mask(6, 5) == 0x60,
{
    assert(1u64 << 8u64 == 0x100 && 1u64 << 10u64 == 0x400 && 1u64 << 13u64 == 0x2000)
        by (bit_vector);
    assert(1u64 << 17u64 == 0x2_0000 && 1u64 << 23u64 == 0x80_0000) by (bit_vector);
    assert(mask(3, 0) == 0xf && mask(6, 5) == 0x60) by (compute);
}

/// The access rights that attributes `a` stand for (`spec::access_rights`) keep their L bit, their
/// type, and their DPL.
proof fn lemma_switch_rights(a: u64)
    ensures
        (access_rights(a) as u64) & 0x2000 == a & 0x2000,
        ((access_rights(a) as u64) & 0xf) >> 0u64 == a & 0xf,
        a & 0x60 == 0 ==> ((access_rights(a) as u64) & 0x60) >> 5u64 == 0,
{
    let r = access_rights(a);
    assert({
        &&& (r as u64) & 0x2000 == a & 0x2000
        &&& ((r as u64) & 0xf) >> 0u64 == a & 0xf
        &&& a & 0x60 == 0 ==> ((r as u64) & 0x60) >> 5u64 == 0
    }) by (bit_vector)
        requires
            r == if a & 0x80 == 0 {
                (a as u32) | 0x1_0000
            } else {
                a as u32
            },
    ;
}

/// A mode switch (`cr0_switch`) takes CR0 from `o` to `p` and IA32_EFER from `f` to `e`, by an
/// LMSW or a MOV to CR0, with CR4 `c4`, CS.L `csl`, and TR's type `tr`. Where the guest-state
/// checks pass with `o` and `f`, on a processor whose CR0 fixed bits are as hv requires
/// (`caps::spec::fixed_ok`) and whose defined IA32_EFER bits are `d`, they pass with `p` and `e`,
/// with IA-32e mode as `e`'s LMA: the switch activates IA-32e mode only with PAE, outside 64-bit
/// code and with a 32-bit TSS, leaves it only outside 64-bit code, and keeps 64-bit mode as it was.
proof fn lemma_switch_bits(
    fixed0: u64,
    fixed1: u64,
    d: u64,
    o: u64,
    p: u64,
    f: u64,
    e: u64,
    c4: u64,
    csl: bool,
    tr: u64,
)
    requires
        fixed0 & !0x8000_0031 == 0 && fixed1 & 0x5_003e == 0x5_003e,
        d == 0x501 || d == 0xd01,
        fixed0 & !o & !0xe000_0001 == 0 && o & !fixed1 & !0xe000_0001 == 0,
        o & 0x8000_0000 != 0 ==> o & 1 != 0,
        c4 & 0x80_0000 != 0 ==> o & 0x1_0000 != 0,
        f & 0x400 != 0 ==> o & 0x8000_0000 != 0 && c4 & 0x20 != 0,
        f & 0x400 == 0 ==> c4 & 0x2_0000 == 0,
        f & !d == 0,
        o & 0x8000_0000 != 0 ==> (f & 0x400 != 0) == (f & 0x100 != 0),
        if f & 0x400 != 0 {
            tr == 11
        } else {
            tr == 3 || tr == 11
        },
        ({
            ||| p & !0xf == o & !0xf && (o & 1 != 0 ==> p & 1 != 0) && e == f
            ||| {
                &&& p & !0xc005_000f == 0x30
                &&& p & 0x8000_0000 != 0 ==> p & 1 != 0
                &&& c4 & 0x80_0000 != 0 ==> p & 0x1_0000 != 0
                &&& e & !0x400 == f & !0x400
                &&& (e & 0x400 != 0) == (f & 0x100 != 0 && p & 0x8000_0000 != 0)
                &&& f & 0x100 != 0 && o & 0x8000_0000 == 0 && p & 0x8000_0000 != 0 ==> {
                    &&& c4 & 0x20 != 0 && !csl
                    &&& tr != 1 && tr != 3
                }
                &&& p & 0x8000_0000 == 0 ==> c4 & 0x2_0000 == 0 && !(f & 0x400 != 0 && csl)
            }
        }),
    ensures
        fixed0 & !p & !0xe000_0001 == 0 && p & !fixed1 & !0xe000_0001 == 0,
        p & 0x8000_0000 != 0 ==> p & 1 != 0,
        c4 & 0x80_0000 != 0 ==> p & 0x1_0000 != 0,
        e & 0x400 != 0 ==> p & 0x8000_0000 != 0 && c4 & 0x20 != 0,
        e & 0x400 == 0 ==> c4 & 0x2_0000 == 0,
        e & !d == 0,
        p & 0x8000_0000 != 0 ==> (e & 0x400 != 0) == (e & 0x100 != 0),
        (e & 0x400 != 0 && csl) == (f & 0x400 != 0 && csl),
        if e & 0x400 != 0 {
            tr == 11
        } else {
            tr == 3 || tr == 11
        },
{
    if p & !0xf == o & !0xf && (o & 1 != 0 ==> p & 1 != 0) && e == f {
        assert({
            &&& fixed0 & !p & !0xe000_0001 == 0 && p & !fixed1 & !0xe000_0001 == 0
            &&& (p & 0x8000_0000 != 0) == (o & 0x8000_0000 != 0)
            &&& (p & 0x1_0000 != 0) == (o & 0x1_0000 != 0)
        }) by (bit_vector)
            requires
                fixed0 & !0x8000_0031 == 0 && fixed1 & 0x5_003e == 0x5_003e,
                fixed0 & !o & !0xe000_0001 == 0 && o & !fixed1 & !0xe000_0001 == 0,
                p & !0xf == o & !0xf,
        ;
    } else {
        assert(fixed0 & !p & !0xe000_0001 == 0 && p & !fixed1 & !0xe000_0001 == 0) by (bit_vector)
            requires
                fixed0 & !0x8000_0031 == 0 && fixed1 & 0x5_003e == 0x5_003e,
                p & !0xc005_000f == 0x30,
        ;
        assert(e & !d == 0 && (e & 0x100 != 0) == (f & 0x100 != 0)) by (bit_vector)
            requires
                e & !0x400 == f & !0x400,
                f & !d == 0,
                d == 0x501 || d == 0xd01,
        ;
    }
}

/// The guest-state checks pass with controls `ct` and guest state `gt`, which are `cs` and `gs`
/// but for the IA-32e mode control, CR0, and IA32_EFER, if they pass with `cs` and `gs` and
/// those three are as a mode switch at CPL 0 leaves them (`lemma_switch_bits`): the checks that
/// read none of the three read the same fields, and the PDPTEs are 0.
#[verifier::spinoff_prover]
proof fn lemma_switch_checks(
    caps: VmxCaps,
    cs: VmcsControls,
    ct: VmcsControls,
    gs: VmcsGuest,
    gt: VmcsGuest,
)
    requires
        guest_state_ok(caps, cs, gs),
        ct == (VmcsControls { entry: ct.entry, ..cs }),
        gt == (VmcsGuest { cr0: gt.cr0, efer: gt.efer, ..gs }),
        cs.unrestricted_guest(),
        cs.ia32e_guest() == (gs.efer & 0x400 != 0) && ct.ia32e_guest() == (gt.efer & 0x400 != 0),
        cs.load_debug_controls() && ct.load_debug_controls(),
        cs.entry_load_pat() && ct.entry_load_pat(),
        cs.entry_load_efer() && ct.entry_load_efer(),
        gs.ss.dpl() == 0 && !bit(gs.rflags, 17),
        gs.pdpte0 == 0 && gs.pdpte1 == 0 && gs.pdpte2 == 0 && gs.pdpte3 == 0,
        ({
            let (p, e, c4, d) = (
                gt.cr0,
                gt.efer,
                gs.cr4,
                0x501u64 | if caps.nx {
                    0x800u64
                } else {
                    0
                },
            );
            &&& caps.cr0_fixed0 & !p & !0xe000_0001 == 0 && p & !caps.cr0_fixed1 & !0xe000_0001 == 0
            &&& p & 0x8000_0000 != 0 ==> p & 1 != 0
            &&& c4 & 0x80_0000 != 0 ==> p & 0x1_0000 != 0
            &&& e & 0x400 != 0 ==> p & 0x8000_0000 != 0 && c4 & 0x20 != 0
            &&& e & 0x400 == 0 ==> c4 & 0x2_0000 == 0
            &&& e & !d == 0
            &&& p & 0x8000_0000 != 0 ==> (e & 0x400 != 0) == (e & 0x100 != 0)
            &&& (e & 0x400 != 0 && gs.cs.l()) == (gs.efer & 0x400 != 0 && gs.cs.l())
            &&& if e & 0x400 != 0 {
                gs.tr.kind() == 11
            } else {
                gs.tr.kind() == 3 || gs.tr.kind() == 11
            }
        }),
    ensures
        guest_state_ok(caps, ct, gt),
{
    lemma_bit_masks();
    lemma_switch_masks();
    assert(0x6000_0000u64 | 0x8000_0001u64 == 0xe000_0001u64 && 0u64 & 1 == 0) by (bit_vector);
    assert(guest_control_registers_ok(caps, ct, gt));
    assert(guest_segments_ok(caps, ct, gt));
    assert(guest_rip_rflags_ok(caps, ct, gt));
    assert(guest_non_register_state_ok(caps, ct, gt));
    assert(pdpte_ok(caps, 0));
}

/// `Processor::lemma_cr0_switch` for capabilities that hv runs on: the entry checks accept the
/// guest state that a mode switch at CPL 0 leaves (`cr0_switch`) if they accepted the one that it
/// left (`lemma_switch_bits`, `lemma_switch_checks`).
pub(crate) proof fn lemma_cr0_switch(caps: VmxCaps, s: GuestState, t: GuestState)
    requires
        requirements_met(caps),
        accepts(caps, s),
        cr0_switch(s, t),
    ensures
        accepts(caps, t),
{
    reveal(accepts);
    lemma_bit_masks();
    lemma_switch_masks();
    let (gs, gt, cs, ct) = (guest(s), guest(t), controls(s), controls(t));
    lemma_switch_rights((s.reg)(Reg::Attributes(Segment::Cs)));
    lemma_switch_rights((s.reg)(Reg::Attributes(Segment::Ss)));
    lemma_switch_rights((s.reg)(Reg::Attributes(Segment::Tr)));
    assert({
        &&& 0x8000_0000u64 & (1u64 << 31u64) != 0 && 0x80u64 & (1u64 << 7u64) != 0
        &&& 0xc004u64 & (1u64 << 2u64) != 0 && 0xc004u64 & (1u64 << 14u64) != 0
        &&& 0xc004u64 & (1u64 << 15u64) != 0 && 0xc004u64 & (1u64 << 9u64) == 0
        &&& 0xc204u64 & (1u64 << 2u64) != 0 && 0xc204u64 & (1u64 << 14u64) != 0
        &&& 0xc204u64 & (1u64 << 15u64) != 0 && 0xc204u64 & (1u64 << 9u64) != 0
        &&& 0x30u64 | 0x5_000eu64 == 0x5_003eu64
        &&& 0x6000_0000u64 | 0x8000_0001u64 == 0xe000_0001u64
    }) by (bit_vector);
    let d = 0x501u64 | if caps.nx {
        0x800u64
    } else {
        0
    };
    assert(d == 0x501 || d == 0xd01) by (bit_vector)
        requires
            d == 0x501u64 | 0x800u64 || d == 0x501u64 | 0u64,
    ;
    lemma_switch_bits(
        caps.cr0_fixed0,
        caps.cr0_fixed1,
        d,
        gs.cr0,
        gt.cr0,
        gs.efer,
        gt.efer,
        gs.cr4,
        gs.cs.l(),
        gs.tr.kind(),
    );
    lemma_switch_checks(caps, cs, ct, gs, gt);
}

} // verus!
