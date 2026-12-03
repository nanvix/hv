// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The guest states that hv enters in real mode: the ones that RESET and a SIPI after INIT leave a
//! processor in (SDM Vol. 3A Table 12-1, §11.4), the reset state of a new VP, and the state that
//! `real_mode_guest` builds. Each passes VM entry's checks on the guest state under unrestricted
//! guest (`proofs::lemma_real_mode_passes`).

use hv_hwspec::bits::{bit, mask};
use hv_hwspec::vmx::caps::{
    VmxCaps, canonical, cr0_fixed_ok, cr3_ok, cr4_fixed_ok, efer_ok, pat_ok,
};
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use hv_hwspec::vmx::host::CR0_NW_CD;
use vstd::prelude::*;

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

} // verus!
