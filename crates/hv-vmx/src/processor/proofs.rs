// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The guest half of the entry split for VMX: a canonical block's guest state and the one that its
//! view stands for (`spec::guest`) pass the VM-entry checks alike (`lemma_guest_view`). The view
//! holds every register that the checks read but the kind of the shadow, the enabled-breakpoint
//! bit of the pending debug exceptions, and the PDPTEs, which the checks don't tell apart where
//! RFLAGS.IF is set, read only with RTM's bit, and read only under PAE paging.

use hv_hwspec::bits::mask;
use hv_hwspec::vmx::caps::VmxCaps;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::{
    VmcsGuest, guest_control_registers_ok, guest_modeled, guest_non_register_state_ok,
    guest_pdptes_ok, guest_rip_rflags_ok, guest_segments_ok, guest_state_ok,
};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

use super::spec::guest;
use crate::block::Block;
use crate::block::spec::{canonical_guest, canonical_rights, lemma_regs};
use crate::view::spec as view;

verus! {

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

} // verus!
