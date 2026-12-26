// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A block whose view is in real mode as RESET, INIT and a SIPI, and `CreateVp` leave a guest
//! (hv-virt's `real_mode`), whose state beyond the view follows from it (`Block::is_canonical`,
//! which `Block::new` ensures and every setter keeps), and which has no enabled breakpoint
//! pending, holds a guest state that VM entry accepts (`vmcs::spec::real_mode`, `vmcs::proofs::
//! lemma_real_mode_passes`). And hv-virt's conditions for a guest's control-register writes to
//! exit are VMX's, with the guest/host masks and read shadows that a block's `Owned` gives
//! (`lemma_cr_exits`). A child's XSAVES and XRSTORS exit wherever they'd touch a state component
//! that IA32_XSS enables (`lemma_xsaves_exits`).

use hv_hwspec::regs::Reg as HwReg;
use hv_hwspec::vmx::caps::{VmxCaps, canonical, pat_ok};
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::exits::{
    CrShadows, Instruction, clts_exits, instruction_exits, lmsw_exits, mov_to_cr_exits,
};
use hv_hwspec::vmx::guest::{guest_modeled, guest_state_ok};
use hv_virt::block::ControlBlock;
use hv_virt::guest::proofs::lemma_regs;
use hv_virt::guest::spec::{child_fixed, real_mode as real_view};
use hv_virt::guest::{Fixed, Owned, Reg};
use vstd::prelude::*;

use super::Block;
use super::spec::*;
use crate::caps::spec::fixed_ok;
use crate::run::soft_spec::{covered, due, general, own};
use crate::run::spec::{entered, writes};
use crate::run::{CpuRegFile, SoftSwitch, lemma_loaded};
use crate::view::spec as view;
use crate::vmcs::field;
use crate::vmcs::proofs::{
    lemma_real_constants, lemma_real_crs, lemma_real_mode_passes, lemma_real_segments,
};
use crate::vmcs::spec::real_mode;

verus! {

/// The bits that VMX operation keeps set in a guest's actual CR0 and CR4, whatever the guest
/// writes (hv-virt's `Fixed`): NE and VMXE.
pub open spec fn vmx_fixed() -> Fixed {
    Fixed { cr0: 0x20, cr4: 0x2000, efer: 0 }
}

/// A register that hv sets in a block is due to its guest next, if hv-vmx's code switches it
/// (`soft_assigned`): the shadow holds its value, and `Vmcs::soft_set` names it if it's a soft one,
/// so that even the root gets it.
pub(crate) proof fn lemma_soft_assigned(old: Block, new: Block, r: Reg, v: u64)
    requires
        r.wf(),
        assigned(old, new, r, v),
    ensures
        soft_assigned(old, new, r, v),
{
    reveal(assigned);
    assert forall|s: SoftSwitch<CpuRegFile>, q: HwReg| covered(q) implies #[trigger] due(
        s,
        own(new.vmcs, new.child),
        q,
    ) == if switched_name(r) == Some(q) {
        s.loaded(q, v) as int
    } else {
        due(s, own(old.vmcs, old.child), q)
    } by {
        lemma_loaded(s, q, v);
        let k = match q {
            HwReg::Gpr(n) => Reg::Gpr(n),
            HwReg::Dr(n) => if n == 6 {
                Reg::Dr6
            } else {
                Reg::Dr(n)
            },
            _ => Reg::Cr2,
        };
        assert(new.reg_view(k) == if k == r {
            v
        } else {
            old.reg_view(k)
        });
        let x = old.vmcs.soft_set;
        assert(forall|a: u8, b: u8|
            #![trigger (x | a) & b]
            (a == 1 || a == 2 || a == 4 || a == 8 || a == 0x10 || a == 0x20) && (b == 1 || b == 2
                || b == 4 || b == 8 || b == 0x10 || b == 0x20) ==> ((x | a) & b != 0) == (a == b
                || x & b != 0)) by (bit_vector);
    }
}

/// A present segment that hv-virt sees with attributes `a`, and whose access rights set no bit
/// above bit 16, has access rights `a`.
proof fn lemma_rights(ar: u32, a: u64)
    requires
        view::attributes(ar) == a,
        a & 0x80 != 0,
        ar < 0x2_0000,
    ensures
        ar as u64 == a,
{
    assert((ar & 0x1_0000 != 0 ==> (ar & 0xff7f) as u64 & 0x80 == 0) && (ar < 0x2_0000 && ar
        & 0x1_0000 == 0 ==> (ar & 0xffff) as u64 == ar as u64)) by (bit_vector);
}

/// Controls `c` with "activate secondary controls" (primary bit 31) and "unrestricted guest"
/// (secondary bit 7) run the guest under unrestricted guest.
proof fn lemma_unrestricted(c: VmcsControls)
    requires
        c.proc1 & 0x8000_0000 != 0 && c.proc2 & 0x80 != 0,
    ensures
        c.unrestricted_guest(),
{
    let (proc1, proc2) = (c.proc1, c.proc2);
    assert((proc1 as u64) & (1u64 << 31u64) != 0 && (proc2 as u64) & (1u64 << 7u64) != 0)
        by (bit_vector)
        requires
            proc1 & 0x8000_0000 != 0 && proc2 & 0x80 != 0,
    ;
}

/// Block `b`'s guest state is in real mode as VM entry checks it (`vmcs::spec::real_mode`) if its
/// view is (hv-virt's `real_mode`, with VMX's fixed bits, or with a child's, `child_fixed`), with
/// IA32_PAT, the SYSENTER MSRs, and IA32_DEBUGCTL valid, if the block is canonical
/// (`spec::canonical_guest`), and if no enabled breakpoint is pending (bit 12 of the pending debug
/// exceptions, which the view doesn't show), as `Block::new` leaves it, and INIT then a SIPI.
pub(crate) proof fn lemma_view_real_mode(caps: VmxCaps, b: Block)
    requires
        fixed_ok(caps),
        b.is_canonical(),
        b.vmcs.checked.guest.pending_debug & 0x1000 == 0,
        real_view(b.guest(), vmx_fixed()) || real_view(b.guest(), child_fixed(vmx_fixed())),
        pat_ok(b.guest().reg(Reg::Pat)),
        canonical(caps, b.guest().reg(Reg::SysenterEsp)),
        canonical(caps, b.guest().reg(Reg::SysenterEip)),
        b.guest().reg(Reg::DebugCtl) & !caps.debugctl_supported == 0,
    ensures
        real_mode(caps, b.vmcs.checked.guest),
{
    let g = b.vmcs.checked.guest;
    reveal(canonical_guest);
    assert forall|r: Reg| r.wf() implies #[trigger] b.guest().reg(r) == b.reg_view(r) by {
        lemma_regs(r);
    }
    let (cr0, cache) = (g.cr0, g.cr0 & 0x6000_0000);
    assert(cr0 == 0x30 | cache && cache & !0x6000_0000u64 == 0) by (bit_vector)
        requires
            cr0 & !0x6000_0000u64 == 0x10u64 | 0x20u64,
            cache == cr0 & 0x6000_0000,
    ;
    lemma_real_crs(caps, cache);
    assert(hv_virt::guest::CHILD_MCE == 0x40) by (compute_only);
    assert(0x2000u64 | 0x40u64 == 0x2040u64) by (bit_vector);
    lemma_real_constants(caps);
    let (rip, cs_base) = (g.rip, g.cs.base);
    assert(rip >> 32 == 0 && cs_base >> 32 == 0) by (bit_vector)
        requires
            rip < 0x1_0000_0000,
            cs_base < 0x1_0000_0000,
    ;
    lemma_real_segments(caps, g.cs.selector, g.cs.base);
    assert(0x93u64 & 0x80 != 0 && 0x9bu64 & 0x80 != 0 && 0x82u64 & 0x80 != 0 && 0x8bu64 & 0x80 != 0)
        by (bit_vector);
    lemma_rights(g.cs.access_rights, view::attributes(g.cs.access_rights));
    lemma_rights(g.ss.access_rights, 0x93);
    lemma_rights(g.ds.access_rights, 0x93);
    lemma_rights(g.es.access_rights, 0x93);
    lemma_rights(g.fs.access_rights, 0x93);
    lemma_rights(g.gs.access_rights, 0x93);
    lemma_rights(g.ldtr.access_rights, 0x82);
    lemma_rights(g.tr.access_rights, 0x8b);
    let (gl, il, intr) = (g.gdtr_limit, g.idtr_limit, g.interruptibility);
    assert(gl == 0xffff && il == 0xffff && intr == 0) by (bit_vector)
        requires
            gl & 0xffff == 0xffff && gl <= 0xffff,
            il & 0xffff == 0xffff && il <= 0xffff,
            intr & 3 == 0 && intr & 8 == 0 && intr & !0xbu32 == 0,
    ;
    let pd = g.pending_debug;
    assert(b.guest().reg(Reg::PendingDebug) == view::pending_debug(pd));
    assert(pd == 0) by (bit_vector)
        requires
            (pd & 0xf) | (pd >> 14u64 & 1) << 4u64 == 0,
            pd & !0x500fu64 == 0,
            pd & 0x1000 == 0,
    ;
}

/// A block whose view plans no injection injects no external interrupt, whatever controls carry
/// its event field.
pub(crate) proof fn lemma_no_interrupt(b: Block, c: VmcsControls)
    requires
        b.guest().injection is None,
        c.event == b.vmcs.checked.controls.event,
    ensures
        !c.injects(0),
{
    let e = c.event;
    assert(((e as u64) & (1u64 << 31u64) != 0 ==> e & 0x8000_0000 != 0) && (((e as u64) & 0x700)
        >> 8u64 == 0 ==> (e >> 8u32) & 7 == 0)) by (bit_vector);
    assert(hv_hwspec::bits::mask(10, 8) == 0x700) by (compute);
}

/// A block that `Block::new` built and that only setters changed since, or that INIT then a SIPI
/// left so (canonical, with no enabled breakpoint pending), with unrestricted guest and a view in
/// real mode, passes VM entry's checks on the guest state outside IA-32e mode
/// (`vmcs::proofs::lemma_real_mode_passes`).
pub(crate) proof fn lemma_view_passes(caps: VmxCaps, b: Block, c: VmcsControls)
    requires
        fixed_ok(caps),
        b.is_canonical(),
        b.vmcs.checked.guest.pending_debug & 0x1000 == 0,
        real_view(b.guest(), vmx_fixed()) || real_view(b.guest(), child_fixed(vmx_fixed())),
        pat_ok(b.guest().reg(Reg::Pat)),
        canonical(caps, b.guest().reg(Reg::SysenterEsp)),
        canonical(caps, b.guest().reg(Reg::SysenterEip)),
        b.guest().reg(Reg::DebugCtl) & !caps.debugctl_supported == 0,
        c.proc1 & 0x8000_0000 != 0 && c.proc2 & 0x80 != 0,
        !c.ia32e_guest(),
        c.event == b.vmcs.checked.controls.event,
    ensures
        guest_state_ok(caps, c, b.vmcs.checked.guest),
        guest_modeled(b.vmcs.checked.guest),
{
    lemma_view_real_mode(caps, b);
    lemma_unrestricted(c);
    lemma_no_interrupt(b, c);
    lemma_real_mode_passes(caps, c, b.vmcs.checked.guest);
}

/// hv-virt's conditions for when a guest's MOV to CR0 or CR4, LMSW, and CLTS exit are VMX's
/// (§28.1.3), with the CR0 and CR4 guest/host masks and read shadows that `cr0` and `cr4` give.
pub proof fn lemma_cr_exits(cr0: Owned, cr4: Owned, value: u64, source: u16)
    ensures
        cr0.write_exits(value) == mov_to_cr_exits(cr0.mask, cr0.shadow, value),
        cr4.write_exits(value) == mov_to_cr_exits(cr4.mask, cr4.shadow, value),
        cr0.lmsw_exits(source) == lmsw_exits(
            CrShadows {
                cr0_mask: cr0.mask,
                cr0_shadow: cr0.shadow,
                cr4_mask: cr4.mask,
                cr4_shadow: cr4.shadow,
            },
            source,
        ),
        cr0.clts_exits() == clts_exits(
            CrShadows {
                cr0_mask: cr0.mask,
                cr0_shadow: cr0.shadow,
                cr4_mask: cr4.mask,
                cr4_shadow: cr4.shadow,
            },
        ),
{
    let (m, s, v) = (cr0.mask, cr0.shadow, source as u64);
    assert((m & 1 != 0) == (m & (1u64 << 0u64) != 0) && (v & 1 != 0) == (v & (1u64 << 0u64) != 0)
        && (s & 1 == 0) == !(s & (1u64 << 0u64) != 0)) by (bit_vector);
    assert((m & 8 != 0) == (m & (1u64 << 3u64) != 0) && (s & 8 != 0) == (s & (1u64 << 3u64) != 0))
        by (bit_vector);
}

/// A child's XSAVES and XRSTORS exit wherever their mask EDX:EAX names a state component that
/// IA32_XSS enables, under a VMCS that `run` wrote from the child's block `b`, whatever the VMCS
/// held before: with "enable XSAVES/XRSTORS", `run` writes the block's XSS-exiting bitmap, and
/// without that control both instructions raise #UD. A child runs with an IA32_XSS of its own, so
/// this is a backstop: it keeps the child from the root's supervisor state, should the MSR ever
/// hold the root's value.
pub(crate) proof fn lemma_xsaves_exits(
    prior: Map<u32, u64>,
    b: Block,
    encls_exiting: u64,
    edx_eax: u64,
    xss: u64,
)
    requires
        b.is_canonical(),
        b.child,
        b.vmcs.checked.controls.proc2 & 0x10_0000 != 0,
        edx_eax & xss != 0,
    ensures
        instruction_exits(
            entered(prior, b.vmcs).controls,
            writes(prior, b.vmcs)[field::XSS_EXIT_BITMAP],
            encls_exiting,
            Instruction::Xsaves { edx_eax, xss },
        ),
{
    let named = edx_eax & xss;
    assert(named & u64::MAX == named) by (bit_vector);
}

} // verus!
