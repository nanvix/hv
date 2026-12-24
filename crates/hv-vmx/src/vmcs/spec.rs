// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The guest states that hv enters in real mode: the ones that RESET and a SIPI after INIT leave a
//! processor in (SDM Vol. 3A Table 12-1, §11.4), the reset state of a new VP, and the state that
//! `real_mode_guest` builds. Each passes VM entry's checks on the guest state under unrestricted
//! guest (`proofs::lemma_real_mode_passes`). Also the controls that an entry of a block takes on
//! the processor that runs it (`adopted`).

use hv_hwspec::bits::{bit, mask};
use hv_hwspec::regs::{Reg, entry_loads, exit_overwrites, exit_saves};
use hv_hwspec::vmx::caps::{
    VmxCaps, canonical, cr0_fixed_ok, cr3_ok, cr4_fixed_ok, efer_ok, pat_ok,
};
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use hv_hwspec::vmx::host::CR0_NW_CD;
use hv_virt::block::spec::IA32_SPEC_CTRL;
use vstd::prelude::*;

use super::PROC_CHOSEN;
use crate::caps::{PROC2_ENCLS, PROC2_NATIVE, PROC2_USER_WAIT};
use crate::run::soft_spec::soft;
use crate::view::spec::in_mode;

verus! {

/// Segment register `s` holds a present segment with DPL 0, no reserved access-rights bit, and a
/// limit that agrees with its granularity.
pub open spec fn sound(s: Segment) -> bool {
    s.present() && s.dpl() == 0 && s.reserved_clear() && s.granularity_ok()
}

/// CS of a guest in real mode: an accessed read/write data segment (type 3), as INIT leaves it and
/// unrestricted guest allows, or an accessed execute-only or execute/read code segment (types 9
/// and 11), sound and below 4 GBytes.
pub open spec fn real_cs(cs: Segment) -> bool {
    &&& cs.kind() == 3 || cs.kind() == 9 || cs.kind() == 11
    &&& cs.s() && sound(cs) && cs.base >> 32 == 0
}

/// A data-segment register of a guest in real mode: unusable, or a sound accessed read/write data
/// segment (type 3).
pub open spec fn real_data(s: Segment) -> bool {
    s.usable() ==> s.kind() == 3 && s.s() && sound(s)
}

/// TR of a guest outside IA-32e mode: a sound busy TSS, 16-bit (type 3) or 32-bit (type 11), with a
/// selector in the GDT and a canonical base.
pub open spec fn real_tr(caps: VmxCaps, tr: Segment) -> bool {
    &&& tr.kind() == 3 || tr.kind() == 11
    &&& !tr.s() && tr.usable() && sound(tr) && !tr.ti() && canonical(caps, tr.base)
}

/// LDTR: unusable, or a sound LDT with a selector in the GDT and a canonical base.
pub open spec fn real_ldtr(caps: VmxCaps, ldtr: Segment) -> bool {
    ldtr.usable() ==> {
        &&& ldtr.kind() == 2 && !ldtr.s() && sound(ldtr)
        &&& !ldtr.ti() && canonical(caps, ldtr.base)
    }
}

/// The segment and descriptor-table registers of a guest in real mode: CS, SS, DS, and ES below 4
/// GBytes, FS and GS canonical, and SS with DPL 0, as real mode needs, even if it's unusable.
pub open spec fn real_segments(caps: VmxCaps, g: VmcsGuest) -> bool {
    &&& real_cs(g.cs)
    &&& g.ss.dpl() == 0 && real_data(g.ss) && (g.ss.usable() ==> g.ss.base >> 32 == 0)
    &&& real_data(g.ds) && (g.ds.usable() ==> g.ds.base >> 32 == 0)
    &&& real_data(g.es) && (g.es.usable() ==> g.es.base >> 32 == 0)
    &&& real_data(g.fs) && canonical(caps, g.fs.base)
    &&& real_data(g.gs) && canonical(caps, g.gs.base)
    &&& real_tr(caps, g.tr) && real_ldtr(caps, g.ldtr)
    &&& canonical(caps, g.gdtr_base) && canonical(caps, g.idtr_base)
    &&& g.gdtr_limit >> 16 == 0 && g.idtr_limit >> 16 == 0
}

/// Guest state `g` is a guest in real mode that the VM-entry checks on the guest state accept
/// under unrestricted guest, outside IA-32e mode, on a processor with capabilities `caps`:
/// - CR0 with PE and PG clear, and otherwise as VMX operation fixes it, CD and NW aside; CR4 as
///   VMX operation fixes it, without PCIDE, CET, or FRED; CR3 within MAXPHYADDR; IA32_EFER with
///   no reserved bit and LMA clear;
/// - DR7's bits 63:32 clear, IA32_DEBUGCTL within the supported bits, canonical IA32_SYSENTER_ESP
///   and IA32_SYSENTER_EIP, and a valid IA32_PAT;
/// - RIP below 4 GBytes, and RFLAGS with bit 1 set and no reserved bit or VM;
/// - the segments of `real_segments`;
/// - active, with no blocking but by enclave interruption where SGX allows it, no pending debug
///   exception, and no shadow VMCS linked.
pub open spec fn real_mode(caps: VmxCaps, g: VmcsGuest) -> bool {
    &&& !bit(g.cr0, 0) && !bit(g.cr0, 31) && cr0_fixed_ok(caps, g.cr0, CR0_NW_CD | 0x8000_0001)
    &&& cr4_fixed_ok(caps, g.cr4) && !bit(g.cr4, 17) && !bit(g.cr4, 23) && !bit(g.cr4, 32)
    &&& cr3_ok(caps, g.cr3, caps.maxphyaddr)
    &&& efer_ok(caps, g.efer) && !bit(g.efer, 10)
    &&& g.dr7 >> 32 == 0 && g.debugctl & !caps.debugctl_supported == 0
    &&& canonical(caps, g.sysenter_esp) && canonical(caps, g.sysenter_eip) && pat_ok(g.pat)
    &&& g.rip >> 32 == 0
    &&& g.rflags & (mask(63, 22) | 0x8028) == 0 && bit(g.rflags, 1) && !bit(g.rflags, 17)
    &&& real_segments(caps, g)
    &&& g.activity == 0 && g.pending_debug == 0 && g.link_pointer == u64::MAX
    &&& g.interruptibility == 0 || (g.interruptibility == 0x10 && caps.sgx)
}

/// The secondary controls beyond hv's own that an entry takes where the processor allows them: the
/// native-instruction controls (`PROC2_NATIVE`), and ENCLS exiting (`PROC2_ENCLS`), as a root VP's
/// block (`root_vp`) has them; a child's leaves user wait and pause (`PROC2_USER_WAIT`) and ENCLS
/// exiting off (`Block::child`).
pub open spec fn optional(root_vp: bool) -> u64 {
    if root_vp {
        PROC2_NATIVE | PROC2_ENCLS
    } else {
        PROC2_NATIVE & !PROC2_USER_WAIT
    }
}

/// The EPT pointer with which hv enters under nested root `root`: that root, with write-back memory
/// and a walk of four levels, or 0, which no VM entry takes, where the root isn't a page's address.
pub open spec fn ept_pointer(root: u64) -> u64 {
    if root & 0xfff == 0 {
        root | 0x1e
    } else {
        0
    }
}

/// The controls with which a block whose controls are `c`, with nested root `root` and VP tag
/// `tag`, enters on a processor with capabilities `caps` (`vmcs::adopt`):
/// - what the processor forces on and what hv always sets, with the optional secondary controls
///   that the processor allows, as `vmcs::controls` builds them, but user wait and pause and ENCLS
///   exiting only if `root_vp`, as the root's blocks have them and children's don't (`optional`).
///   That choice is the block's, not its controls': they lack those controls after an entry on a
///   processor that doesn't allow them;
/// - the exits and windows that the block chose: pin-based bits 0, 3, and 5, the primary
///   controls in `PROC_CHOSEN`, CR8-load and CR8-store exiting together, as hv-virt's CR8 exits
///   (`view::spec::intercepts`), and WBINVD exiting;
/// - EPT and VPID for `root` and `tag`, as `Block::set_translation` sets them;
/// - the block's bitmaps and injection, and no CR3-target value, TSC multiplier, or MSR list.
pub open spec fn adopted(
    caps: VmxCaps,
    c: VmcsControls,
    root: u64,
    tag: u64,
    root_vp: bool,
) -> VmcsControls {
    VmcsControls {
        pin: ((caps.pinbased & 0xffff_ffff) | (c.pin as u64 & 0x29)) as u32,
        proc1: ((caps.procbased & 0xffff_ffff) | 0x9200_0008 | (c.proc1 as u64 & PROC_CHOSEN) | (
        if c.proc1 & 0x18_0000 == 0x18_0000 {
            0x18_0000u64
        } else {
            0
        })) as u32,
        proc2: ((caps.procbased2 & 0xffff_ffff) | 0xa2 | (optional(root_vp) & (caps.procbased2
            >> 32)) | (c.proc2 as u64 & 0x40)) as u32,
        exit: ((caps.exit & 0xffff_ffff) | 0x3c_0204) as u32,
        entry: ((caps.entry & 0xffff_ffff) | 0xc004) as u32,
        cr3_target_count: 0,
        vpid: if tag <= 0xffff {
            tag as u16
        } else {
            0
        },
        eptp: ept_pointer(root),
        tsc_multiplier: 0,
        exit_msr_store_count: 0,
        exit_msr_load_count: 0,
        entry_msr_load_count: 0,
        ..c
    }
}

/// Some entry of hv's may take controls `e`: `adopted`'s, with the IA-32e mode control that the
/// guest's IA32_EFER sets. Every entry's are among them (`proofs::lemma_entry_controls`). hv enters
/// only with those that hv-hwspec's models cover (`controls_modeled`): its entry checks refuse the
/// others, such as the ones that load IA32_PERF_GLOBAL_CTRL.
pub open spec fn entered(e: VmcsControls) -> bool {
    exists|caps: VmxCaps, c: VmcsControls, root: u64, tag: u64, root_vp: bool, efer: u64|
        e == #[trigger] in_mode(adopted(caps, c, root, tag, root_vp), efer)
}

/// VMX's transitions switch register `r` by themselves, with any controls that hv enters with: each
/// VM entry loads the guest's value from the guest-state area, and each VM exit saves it there, and
/// then overwrites it with hv's.
pub open spec fn transitions_switch(r: Reg) -> bool {
    forall|e: VmcsControls| #[trigger]
        entered(e) ==> entry_loads(e, r) && exit_saves(e, r) && exit_overwrites(e, r)
}

/// VMX's transitions leave register `r` alone, with any controls that hv enters with.
pub open spec fn transitions_spare(r: Reg) -> bool {
    forall|e: VmcsControls| #[trigger]
        entered(e) ==> !entry_loads(e, r) && !exit_saves(e, r) && !exit_overwrites(e, r)
}

/// The registers that hv-vmx's own code switches around VMX's transitions, where `spec_ctrl` says
/// whether hv switches IA32_SPEC_CTRL: in the entry and exit stubs (`hv_intrinsics::vmx`'s
/// `vm_enter` and `vm_exit`), the general registers but RSP, and IA32_SPEC_CTRL; and in `run`, the
/// soft registers, CR2, DR0 to DR3, and DR6, as its contract says (`soft_spec::switched`).
pub open spec fn code_switches(r: Reg, spec_ctrl: bool) -> bool {
    ||| soft(r)
    ||| match r {
        Reg::Gpr(n) => n < 16 && n != 4,
        Reg::Msr(index) => index == IA32_SPEC_CTRL && spec_ctrl,
        _ => false,
    }
}

} // verus!
