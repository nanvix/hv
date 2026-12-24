// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VM entry accepts the real-mode guest states (`spec::real_mode`) under unrestricted guest. Also
//! what an entry's controls, which it takes from the processor that runs it (`spec::adopted`),
//! show hv-virt of a block (`lemma_adopted_view`), that a root VP's set ENCLS exiting wherever the
//! processor allows it (`lemma_encls`), and that they switch every register that hv leaves to a
//! backend, but for those that hv-vmx's own code does (`lemma_switches`).

use hv_hwspec::bits::{bit, bits, mask};
use hv_hwspec::memtype::pat_memory_type;
use hv_hwspec::regs::Reg;
use hv_hwspec::vmx::caps::{
    VmxCaps, canonical, cr0_fixed_ok, cr3_ok, cr4_fixed_ok, efer_ok, pat_ok,
};
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::*;
use hv_hwspec::vmx::host::CR0_NW_CD;
use hv_virt::block::spec::{backend_switched, backend_untouched, syscall_msr};
use vstd::prelude::*;

use super::spec::*;
use crate::block::Block;
use crate::caps::spec::{fixed_ok, requirements_met};
use crate::cpu::Cpu;
use crate::offer::spec::forced;
use crate::view::spec as view;

verus! {

/// Type 3, an accessed read/write data segment, passes the checks on data segments: bit 0 set, and
/// bit 3 clear.
proof fn lemma_data_kind()
    ensures
        bit(3, 0) && !bit(3, 3),
{
    assert(3u64 & (1u64 << 0u64) != 0 && 3u64 & (1u64 << 3u64) == 0) by (bit_vector);
}

/// The interruptibility states of `real_mode` block neither by STI, MOV SS, SMI, nor NMI, and set
/// no reserved bit: only 10H blocks by enclave interruption.
proof fn lemma_unblocked(intr: u32)
    requires
        intr == 0 || intr == 0x10,
    ensures
        !bit(intr as u64, 0) && !bit(intr as u64, 1) && !bit(intr as u64, 2),
        !bit(intr as u64, 3) && (intr as u64) >> 5 == 0,
        bit(intr as u64, 4) ==> intr == 0x10,
{
    let x = intr as u64;
    assert(x & (1u64 << 0u64) == 0 && x & (1u64 << 1u64) == 0 && x & (1u64 << 2u64) == 0 && x & (
    1u64 << 3u64) == 0 && x >> 5u64 == 0 && (x & (1u64 << 4u64) != 0 ==> x == 0x10)) by (bit_vector)
        requires
            x == 0 || x == 0x10,
    ;
}

/// A guest in real mode (`real_mode`) passes the VM-entry checks on the guest state under
/// unrestricted guest, outside IA-32e mode, and without an external interrupt to inject, which
/// would need RFLAGS.IF: whatever else the controls inject, an active guest with no blocking takes
/// it.
pub proof fn lemma_real_mode_passes(caps: VmxCaps, c: VmcsControls, g: VmcsGuest)
    requires
        real_mode(caps, g),
        c.unrestricted_guest(),
        !c.ia32e_guest(),
        !c.injects(0),
    ensures
        guest_state_ok(caps, c, g),
        guest_modeled(g),
{
    lemma_data_kind();
    lemma_unblocked(g.interruptibility);
    let pending = g.pending_debug;
    let reserved = mask(11, 4) | 0xa000 | mask(63, 17);
    assert(pending & reserved == 0 && !(pending & (1u64 << 16u64) != 0)) by (bit_vector)
        requires
            pending == 0,
    ;
    assert(guest_control_registers_ok(caps, c, g));
    assert(guest_segments_ok(caps, c, g));
    assert(guest_rip_rflags_ok(caps, c, g));
    assert(guest_non_register_state_ok(caps, c, g));
    assert(guest_pdptes_ok(caps, c, g));
}

/// Address 0 is canonical.
pub proof fn lemma_zero_canonical(caps: VmxCaps)
    ensures
        canonical(caps, 0),
{
    let w = (caps.linear_width - 1) as u64;
    assert(0u64 >> w == 0) by (bit_vector);
}

/// The segment registers of real mode, as RESET and INIT leave them (Table 12-1) and
/// `real_mode_guest` builds them, each with limit FFFFH: CS at a `base` below 4 GBytes, with
/// attributes 9BH, an accessed execute/read code segment, or INIT's 93H; a data segment at 0 with
/// attributes 93H, an accessed read/write data segment; TR at 0, a busy 32-bit TSS (8BH); and
/// LDTR at 0, an LDT (82H).
pub proof fn lemma_real_segments(caps: VmxCaps, selector: u16, base: u64)
    ensures
        base >> 32 == 0 ==> real_cs(Segment { selector, base, limit: 0xffff, access_rights: 0x9b }),
        base >> 32 == 0 ==> real_cs(Segment { selector, base, limit: 0xffff, access_rights: 0x93 }),
        real_data(Segment { selector: 0, base: 0, limit: 0xffff, access_rights: 0x93 }),
        (Segment { selector: 0, base: 0, limit: 0xffff, access_rights: 0x93 }).dpl() == 0,
        (Segment { selector: 0, base: 0, limit: 0xffff, access_rights: 0x93 }).usable(),
        real_tr(caps, Segment { selector: 0, base: 0, limit: 0xffff, access_rights: 0x8b }),
        real_ldtr(caps, Segment { selector: 0, base: 0, limit: 0xffff, access_rights: 0x82 }),
        canonical(caps, 0) && 0u64 >> 32u64 == 0 && 0xffffu32 >> 16u32 == 0,
{
    lemma_zero_canonical(caps);
    assert(0u64 >> 32u64 == 0 && 0xffffu32 >> 16u32 == 0) by (bit_vector);
    assert(mask(11, 8) | mask(31, 17) == 0xfffe_0f00u64) by (compute);
    assert(bits(0x9b, 3, 0) == 11 && bits(0x93, 3, 0) == 3 && bits(0x8b, 3, 0) == 11 && bits(
        0x82,
        3,
        0,
    ) == 2) by (compute);
    assert(bits(0x9b, 6, 5) == 0 && bits(0x93, 6, 5) == 0 && bits(0x8b, 6, 5) == 0 && bits(
        0x82,
        6,
        5,
    ) == 0) by (compute);
    assert(bit(0x9b, 4) && bit(0x93, 4) && !bit(0x8b, 4) && !bit(0x82, 4)) by (compute);
    assert(bit(0x9b, 7) && bit(0x93, 7) && bit(0x8b, 7) && bit(0x82, 7)) by (compute);
    assert(!bit(0x93, 16) && !bit(0x8b, 16) && !bit(0x82, 16)) by (compute);
    assert(0x9bu64 & 0xfffe_0f00u64 == 0 && 0x93u64 & 0xfffe_0f00u64 == 0 && 0x8bu64
        & 0xfffe_0f00u64 == 0 && 0x82u64 & 0xfffe_0f00u64 == 0) by (bit_vector);
    assert(0xffffu32 & 0xfff == 0xfff && 0xffffu32 >> 20u32 == 0) by (bit_vector);
    assert(0u16 & 4 == 0) by (bit_vector);
}

/// IA32_PAT's power-up value, 0007_0406_0007_0406H, is one that WRMSR takes: its entries are WB,
/// WT, UC-, and UC, twice.
pub proof fn lemma_reset_pat()
    ensures
        pat_ok(0x0007_0406_0007_0406),
{
    assert forall|i: u64| i < 8 implies #[trigger] pat_memory_type(
        0x0007_0406_0007_0406,
        i,
    ) is Some by {
        if i == 0 {
            assert(pat_memory_type(0x0007_0406_0007_0406, 0) is Some) by (compute);
        } else if i == 1 {
            assert(pat_memory_type(0x0007_0406_0007_0406, 1) is Some) by (compute);
        } else if i == 2 {
            assert(pat_memory_type(0x0007_0406_0007_0406, 2) is Some) by (compute);
        } else if i == 3 {
            assert(pat_memory_type(0x0007_0406_0007_0406, 3) is Some) by (compute);
        } else if i == 4 {
            assert(pat_memory_type(0x0007_0406_0007_0406, 4) is Some) by (compute);
        } else if i == 5 {
            assert(pat_memory_type(0x0007_0406_0007_0406, 5) is Some) by (compute);
        } else if i == 6 {
            assert(pat_memory_type(0x0007_0406_0007_0406, 6) is Some) by (compute);
        } else {
            assert(pat_memory_type(0x0007_0406_0007_0406, 7) is Some) by (compute);
        }
    }
}

/// With the fixed bits that hv requires (`caps::spec::fixed_ok`), the CR0 and CR4 that RESET, INIT,
/// and a new VP give a guest in VMX operation pass the fixed-bit checks of real mode: CR0 with ET
/// and NE, and CD and NW as `cache` has them, and CR4 with VMXE alone.
pub proof fn lemma_real_crs(caps: VmxCaps, cache: u64)
    requires
        fixed_ok(caps),
        cache & !0x6000_0000 == 0,
    ensures
        cr0_fixed_ok(caps, 0x30 | cache, CR0_NW_CD | 0x8000_0001),
        !bit(0x30 | cache, 0) && !bit(0x30 | cache, 31),
        cr4_fixed_ok(caps, 0x2000),
        !bit(0x2000, 17) && !bit(0x2000, 23) && !bit(0x2000, 32),
{
    let (f0, f1, g0, g1) = (caps.cr0_fixed0, caps.cr0_fixed1, caps.cr4_fixed0, caps.cr4_fixed1);
    let cr0 = 0x30 | cache;
    assert(CR0_NW_CD | 0x8000_0001u64 == 0xe000_0001u64) by (compute);
    assert(0x30u64 | 0x5_000eu64 == 0x5_003eu64) by (bit_vector);
    assert(f0 & !cr0 & !0xe000_0001u64 == 0 && cr0 & !f1 & !0xe000_0001u64 == 0 && cr0 & (1u64
        << 0u64) == 0 && cr0 & (1u64 << 31u64) == 0) by (bit_vector)
        requires
            f0 & !0x8000_0031u64 == 0,
            f1 & 0x5_003eu64 == 0x5_003e,
            cache & !0x6000_0000u64 == 0,
            cr0 == 0x30 | cache,
    ;
    assert(g0 & !0x2000u64 == 0 && 0x2000u64 & !g1 == 0) by (bit_vector)
        requires
            g0 & !0x2000u64 == 0,
            g1 & 0x2000u64 == 0x2000,
    ;
    assert(!bit(0x2000, 17) && !bit(0x2000, 23) && !bit(0x2000, 32)) by (compute);
}

/// With the fixed bits that hv requires (`caps::spec::fixed_ok`), `real_mode_guest`'s CR0 and CR4,
/// the bits that VMX operation fixes to 1, PE and PG aside, with ET in CR0, pass the fixed-bit
/// checks of real mode.
pub proof fn lemma_fixed_crs(caps: VmxCaps)
    requires
        fixed_ok(caps),
    ensures
        ({
            let cr0 = ((caps.cr0_fixed0 & !0x8000_0001u64) | 0x10u64) & caps.cr0_fixed1;
            &&& !bit(cr0, 0) && !bit(cr0, 31)
            &&& cr0_fixed_ok(caps, cr0, CR0_NW_CD | 0x8000_0001)
        }),
        ({
            let cr4 = caps.cr4_fixed0 & caps.cr4_fixed1;
            cr4_fixed_ok(caps, cr4) && !bit(cr4, 17) && !bit(cr4, 23) && !bit(cr4, 32)
        }),
{
    let (f0, f1, g0, g1) = (caps.cr0_fixed0, caps.cr0_fixed1, caps.cr4_fixed0, caps.cr4_fixed1);
    let cr0 = ((f0 & !0x8000_0001u64) | 0x10u64) & f1;
    let cr4 = g0 & g1;
    assert(CR0_NW_CD | 0x8000_0001u64 == 0xe000_0001u64) by (compute);
    assert(0x30u64 | 0x5_000eu64 == 0x5_003eu64) by (bit_vector);
    assert(f0 & !cr0 & !0xe000_0001u64 == 0 && cr0 & !f1 & !0xe000_0001u64 == 0 && cr0 & (1u64
        << 0u64) == 0 && cr0 & (1u64 << 31u64) == 0) by (bit_vector)
        requires
            f0 & !0x8000_0031u64 == 0,
            f1 & 0x5_003eu64 == 0x5_003e,
            cr0 == ((f0 & !0x8000_0001u64) | 0x10u64) & f1,
    ;
    assert(g0 & !cr4 == 0 && cr4 & !g1 == 0 && cr4 & (1u64 << 17u64) == 0 && cr4 & (1u64 << 23u64)
        == 0 && cr4 & (1u64 << 32u64) == 0) by (bit_vector)
        requires
            g0 & !0x2000u64 == 0,
            g1 & 0x2000u64 == 0x2000,
            cr4 == g0 & g1,
    ;
}

/// The values that RESET and INIT give the registers of real mode that don't depend on the
/// processor pass the checks of `real_mode`: CR3 0, IA32_EFER 0, DR7 400H, IA32_DEBUGCTL 0, and
/// RFLAGS 2.
pub proof fn lemma_real_constants(caps: VmxCaps)
    ensures
        cr3_ok(caps, 0, caps.maxphyaddr),
        efer_ok(caps, 0) && !bit(0, 10),
        0x400u64 >> 32u64 == 0 && 0u64 & !caps.debugctl_supported == 0,
        2u64 & (mask(63, 22) | 0x8028) == 0 && bit(2, 1) && !bit(2, 17),
{
    assert(forall|x: u64| #[trigger] (0u64 & x) == 0) by (bit_vector);
    assert(forall|w: u64| #[trigger] (0u64 >> w) == 0) by (bit_vector);
    assert(0x400u64 >> 32u64 == 0) by (bit_vector);
    assert(!bit(0, 10) && bit(2, 1) && !bit(2, 17)) by (compute);
    assert(mask(63, 22) | 0x8028 == 0xffff_ffff_ffc0_8028u64) by (compute);
    assert(2u64 & 0xffff_ffff_ffc0_8028u64 == 0) by (bit_vector);
}

/// An entry's controls (`adopted`, with the IA-32e mode control) show hv-virt the exits, windows,
/// and injection that the block's controls `c` do, where those exits include every one that the
/// processor forces on: the processor forces on no window, and the forced exits are on already.
pub proof fn lemma_adopted_view(
    caps: VmxCaps,
    c: VmcsControls,
    root: u64,
    tag: u64,
    root_vp: bool,
    efer: u64,
    exceptions: u32,
)
    requires
        requirements_met(caps),
        forced(caps).within(view::intercepts(c.pin, c.proc1, c.proc2, exceptions)),
    ensures
        ({
            let a = view::in_mode(adopted(caps, c, root, tag, root_vp), efer);
            &&& view::intercepts(a.pin, a.proc1, a.proc2, exceptions) == view::intercepts(
                c.pin,
                c.proc1,
                c.proc2,
                exceptions,
            )
            &&& view::interrupt_window(a.proc1) == view::interrupt_window(c.proc1)
            &&& view::nmi_window(a.proc1) == view::nmi_window(c.proc1)
            &&& view::injection(a.event, a.event_error_code, a.entry_instruction_length)
                == view::injection(c.event, c.event_error_code, c.entry_instruction_length)
        }),
{
    let (fp, f1, f2) = (caps.pinbased, caps.procbased, caps.procbased2);
    let (pin, proc1, proc2) = (c.pin, c.proc1, c.proc2);
    let a = adopted(caps, c, root, tag, root_vp);
    let (ap, a1, a2, n) = (a.pin, a.proc1, a.proc2, optional(root_vp));
    assert({
        &&& (ap & 1 != 0) == (pin & 1 != 0) && (ap & 8 != 0) == (pin & 8 != 0)
        &&& (a1 & 0x80 != 0) == (proc1 & 0x80 != 0) && (a1 & 0x400 != 0) == (proc1 & 0x400 != 0)
        &&& (a1 & 0x800 != 0) == (proc1 & 0x800 != 0)
        &&& (a1 & 0x2000_0000 != 0) == (proc1 & 0x2000_0000 != 0)
        &&& (a1 & 0x4000_0000 != 0) == (proc1 & 0x4000_0000 != 0)
        &&& (a1 & 4 != 0) == (proc1 & 4 != 0) && (a1 & 0x40_0000 != 0) == (proc1 & 0x40_0000 != 0)
        &&& (a1 & 0x18_0000 == 0x18_0000) == (proc1 & 0x18_0000 == 0x18_0000)
        &&& (a2 & 0x40 != 0) == (proc2 & 0x40 != 0)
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
            n == 0x0410_1008u64 | 0x8000u64 || n == 0x0410_1008u64 & !0x0400_0000u64,
            fp & (1u64 << 0u64) != 0 ==> pin & 1 != 0,
            fp & (1u64 << 3u64) != 0 ==> pin & 8 != 0,
            f1 & (1u64 << 7u64) != 0 ==> proc1 & 0x80 != 0,
            f1 & (1u64 << 10u64) != 0 ==> proc1 & 0x400 != 0,
            f1 & (1u64 << 11u64) != 0 ==> proc1 & 0x800 != 0,
            f1 & (1u64 << 29u64) != 0 ==> proc1 & 0x2000_0000 != 0,
            f1 & (1u64 << 30u64) != 0 ==> proc1 & 0x4000_0000 != 0,
            f1 & 0xffff_ffff & !0xf600_65f2u64 == 0,
            f2 & 0xffff_ffff & !0xa2u64 == 0,
    ;
}

/// A root VP's entries set "enable ENCLS exiting", with the secondary controls active, exactly
/// where the processor allows it (IA32_VMX_PROCBASED_CTLS2[47], `Caps::encls_exiting`), and a
/// child's never do, since the processors that hv runs on force no secondary control but its own
/// (`caps::PROC2_USED`). With it, `run` writes the all-ones ENCLS-exiting bitmap, under which every
/// leaf of ENCLS exits (`run::proofs::lemma_encls_exits`).
pub proof fn lemma_encls(
    caps: VmxCaps,
    c: VmcsControls,
    root: u64,
    tag: u64,
    root_vp: bool,
    efer: u64,
)
    requires
        requirements_met(caps),
    ensures
        view::in_mode(adopted(caps, c, root, tag, root_vp), efer).encls_exiting() == (root_vp
            && bit(caps.procbased2, 47)),
{
    let (f1, f2, proc1, proc2) = (caps.procbased, caps.procbased2, c.proc1, c.proc2);
    let a = view::in_mode(adopted(caps, c, root, tag, root_vp), efer);
    let (a1, a2, n) = (a.proc1, a.proc2, optional(root_vp));
    if root_vp {
        assert(n & 0x8000 != 0) by (bit_vector)
            requires
                n == 0x0410_1008u64 | 0x8000u64,
        ;
    } else {
        assert(n & 0x8000 == 0) by (bit_vector)
            requires
                n == 0x0410_1008u64 & !0x0400_0000u64,
        ;
    }
    assert((a1 as u64) & (1u64 << 31u64) != 0 && ((a2 as u64) & (1u64 << 15u64) != 0) == (n & 0x8000
        != 0 && f2 & (1u64 << 47u64) != 0)) by (bit_vector)
        requires
            a1 == ((f1 & 0xffff_ffff) | 0x9200_0008 | (proc1 as u64 & 0x6040_0c84) | (if proc1
                & 0x18_0000 == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            })) as u32,
            a2 == ((f2 & 0xffff_ffff) | 0xa2 | (n & (f2 >> 32)) | (proc2 as u64 & 0x40)) as u32,
            f2 & 0xffff_ffff & !0xa2u64 == 0,
    ;
}

/// The controls with which processor `cpu` enters `block` are among those that `entered` names, so
/// what `lemma_switches` says of VMX's transitions holds of each entry of hv's.
pub proof fn lemma_entry_controls(cpu: &Cpu, block: &Block)
    ensures
        entered(cpu.entry_controls(block)),
{
}

/// The controls that hv enters with load and save the debug controls, IA32_PAT, and IA32_EFER, on
/// VM entry and on VM exit alike.
pub proof fn lemma_entered(e: VmcsControls)
    requires
        entered(e),
    ensures
        e.load_debug_controls() && e.save_debug_controls(),
        e.entry_load_pat() && e.save_pat() && e.exit_load_pat(),
        e.entry_load_efer() && e.save_efer() && e.exit_load_efer(),
{
    let (caps, c, root, tag, root_vp, efer) = choose|
        caps: VmxCaps,
        c: VmcsControls,
        root: u64,
        tag: u64,
        root_vp: bool,
        efer: u64,
    |
        e == #[trigger] view::in_mode(adopted(caps, c, root, tag, root_vp), efer);
    let (fx, fe, x, m) = (caps.exit, caps.entry, e.exit, e.entry);
    assert((x as u64) & (1u64 << 2u64) != 0 && (x as u64) & (1u64 << 18u64) != 0 && (x as u64) & (
    1u64 << 19u64) != 0 && (x as u64) & (1u64 << 20u64) != 0 && (x as u64) & (1u64 << 21u64) != 0)
        by (bit_vector)
        requires
            x == ((fx & 0xffff_ffff) | 0x3c_0204) as u32,
    ;
    assert((m as u64) & (1u64 << 2u64) != 0 && (m as u64) & (1u64 << 14u64) != 0 && (m as u64) & (
    1u64 << 15u64) != 0) by (bit_vector)
        requires
            m == ((fe & 0xffff_ffff) | 0xc004) as u32 | 0x200 || m == ((fe & 0xffff_ffff)
                | 0xc004) as u32 & !0x200,
    ;
}

/// hv-vmx switches every register that hv leaves to a backend, and leaves alone the ones that hv
/// switches around a child's runs, the SYSCALL MSRs and IA32_KERNEL_GS_BASE among them
/// (`ControlBlock::lemma_switches`). Its own code switches only registers that VMX's transitions
/// leave alone, so neither undoes what the other does.
pub proof fn lemma_switches(r: Reg, spec_ctrl: bool)
    ensures
        backend_switched(r, spec_ctrl) ==> transitions_switch(r) || code_switches(r, spec_ctrl),
        backend_untouched(r) || syscall_msr(r) ==> transitions_spare(r) && !code_switches(r, true),
        code_switches(r, spec_ctrl) ==> transitions_spare(r),
        !(transitions_spare(r) && transitions_switch(r)),
{
    assert forall|e: VmcsControls| #[trigger] entered(e) implies e.load_debug_controls()
        && e.save_debug_controls() && e.entry_load_pat() && e.save_pat() && e.exit_load_pat()
        && e.entry_load_efer() && e.save_efer() && e.exit_load_efer() by {
        lemma_entered(e);
    }
    // Some entry has controls, so the transitions can't both switch and spare a register.
    let e = view::in_mode(adopted(arbitrary(), arbitrary(), 0, 0, true), 0);
    assert(entered(e));
}

} // verus!
