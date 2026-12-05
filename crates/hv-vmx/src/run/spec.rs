// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `run` writes to the current VMCS, and the VMCS that its VM entry then finds there (T8).
//!
//! A VMCS's contents are a map from each field's encoding to its value. `write_fields` makes its
//! writes through the VMCS's model (`hv_intrinsics::vmx::Held`), such a map, which then has them
//! over what it had, and VM entry finds the same writes over whatever the VMCS held before
//! (`writes`). `decode` gives the fields that VM-entry
//! checks read (`hv_hwspec::vmx::entry::Vmcs`) from a VMCS's contents. Also what a run keeps of
//! its shadow (`kept`).

use hv_hwspec::vmx::caps::VmxCaps;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::entry::vm_entry_checks_pass;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use hv_hwspec::vmx::host::VmcsHost;
use vstd::prelude::*;

use super::known::{GuestRegs, GuestSegments, HostKey, Known, Recent, SegKey, Stable};
use super::{Exit, NotRun};
use crate::vmcs::{Checked, Unchecked, Vmcs, field};

verus! {

/// `w` with the writes that `write_segment` makes for guest segment register `s`, at index
/// `index` in `field`'s order.
#[verifier::opaque]
pub open spec fn segment_writes(w: Map<u32, u64>, index: u32, s: Segment) -> Map<u32, u64> {
    let w = w.insert((field::GUEST_ES_SELECTOR + 2 * index) as u32, s.selector as u64);
    let w = w.insert((field::GUEST_ES_BASE + 2 * index) as u32, s.base);
    let w = w.insert((field::GUEST_ES_LIMIT + 2 * index) as u32, s.limit as u64);
    w.insert((field::GUEST_ES_ACCESS_RIGHTS + 2 * index) as u32, s.access_rights as u64)
}

/// `w` with the writes that `write_fields` makes for shadow `v`'s control fields, in its order.
#[verifier::opaque]
pub open spec fn control_writes(w: Map<u32, u64>, v: Vmcs) -> Map<u32, u64> {
    let c = v.checked.controls;
    let u = v.unchecked;
    let w = w.insert(field::PIN_CONTROLS, c.pin as u64);
    let w = w.insert(field::PROC_CONTROLS, c.proc1 as u64);
    let w = w.insert(field::PROC_CONTROLS2, c.proc2 as u64);
    let w = w.insert(field::EXIT_CONTROLS, c.exit as u64);
    let w = w.insert(field::ENTRY_CONTROLS, c.entry as u64);
    let w = w.insert(field::CR3_TARGET_COUNT, c.cr3_target_count as u64);
    let w = w.insert(field::IO_BITMAP_A, c.io_bitmap_a);
    let w = w.insert(field::IO_BITMAP_B, c.io_bitmap_b);
    let w = w.insert(field::MSR_BITMAP, c.msr_bitmap);
    let w = w.insert(field::TSC_OFFSET, u.tsc_offset);
    let w = w.insert(field::VPID, c.vpid as u64);
    let w = w.insert(field::EPT_POINTER, c.eptp);
    let w = w.insert(field::EXIT_MSR_STORE_COUNT, c.exit_msr_store_count as u64);
    let w = w.insert(field::EXIT_MSR_LOAD_COUNT, c.exit_msr_load_count as u64);
    let w = w.insert(field::ENTRY_MSR_LOAD_COUNT, c.entry_msr_load_count as u64);
    let w = w.insert(field::ENTRY_INTERRUPTION_INFO, c.event as u64);
    let w = w.insert(field::ENTRY_EXCEPTION_ERROR_CODE, c.event_error_code as u64);
    let w = w.insert(field::ENTRY_INSTRUCTION_LENGTH, c.entry_instruction_length as u64);
    let w = w.insert(field::EXCEPTION_BITMAP, u.exception_bitmap as u64);
    let w = w.insert(field::PF_ERROR_CODE_MASK, u.pf_error_code_mask as u64);
    let w = w.insert(field::PF_ERROR_CODE_MATCH, u.pf_error_code_match as u64);
    let w = w.insert(field::CR0_GUEST_HOST_MASK, u.cr0_mask);
    let w = w.insert(field::CR0_READ_SHADOW, u.cr0_read_shadow);
    let w = w.insert(field::CR4_GUEST_HOST_MASK, u.cr4_mask);
    let w = w.insert(field::CR4_READ_SHADOW, u.cr4_read_shadow);
    if c.proc2 & 0x200_0000 != 0 {
        w.insert(field::TSC_MULTIPLIER, c.tsc_multiplier)
    } else {
        w
    }
}

/// `w` with the writes that `write_fields` makes for shadow `v`'s host-state fields, in its order.
#[verifier::opaque]
pub open spec fn host_writes(w: Map<u32, u64>, v: Vmcs) -> Map<u32, u64> {
    let h = v.checked.host;
    let u = v.unchecked;
    let w = w.insert(field::HOST_CR0, h.cr0);
    let w = w.insert(field::HOST_CR3, h.cr3);
    let w = w.insert(field::HOST_CR4, h.cr4);
    let w = w.insert(field::HOST_RIP, h.rip);
    let w = w.insert(field::HOST_CS_SELECTOR, h.cs as u64);
    let w = w.insert(field::HOST_SS_SELECTOR, h.ss as u64);
    let w = w.insert(field::HOST_DS_SELECTOR, h.ds as u64);
    let w = w.insert(field::HOST_ES_SELECTOR, h.es as u64);
    let w = w.insert(field::HOST_FS_SELECTOR, h.fs as u64);
    let w = w.insert(field::HOST_GS_SELECTOR, h.gs as u64);
    let w = w.insert(field::HOST_TR_SELECTOR, h.tr as u64);
    let w = w.insert(field::HOST_FS_BASE, h.fs_base);
    let w = w.insert(field::HOST_GS_BASE, h.gs_base);
    let w = w.insert(field::HOST_TR_BASE, h.tr_base);
    let w = w.insert(field::HOST_GDTR_BASE, h.gdtr_base);
    let w = w.insert(field::HOST_IDTR_BASE, h.idtr_base);
    let w = w.insert(field::HOST_SYSENTER_CS, u.host_sysenter_cs as u64);
    let w = w.insert(field::HOST_SYSENTER_ESP, h.sysenter_esp);
    let w = w.insert(field::HOST_SYSENTER_EIP, h.sysenter_eip);
    let w = w.insert(field::HOST_PAT, h.pat);
    w.insert(field::HOST_EFER, h.efer)
}

/// `w` with the writes that `write_fields` makes for shadow `v`'s guest-state fields but its
/// segment registers, in its order.
#[verifier::opaque]
pub open spec fn guest_writes(w: Map<u32, u64>, v: Vmcs) -> Map<u32, u64> {
    let g = v.checked.guest;
    let u = v.unchecked;
    let w = w.insert(field::GUEST_CR0, g.cr0);
    let w = w.insert(field::GUEST_CR3, g.cr3);
    let w = w.insert(field::GUEST_CR4, g.cr4);
    let w = w.insert(field::GUEST_DR7, g.dr7);
    let w = w.insert(field::GUEST_RSP, u.rsp);
    let w = w.insert(field::GUEST_RIP, g.rip);
    let w = w.insert(field::GUEST_RFLAGS, g.rflags);
    let w = w.insert(field::GUEST_GDTR_BASE, g.gdtr_base);
    let w = w.insert(field::GUEST_GDTR_LIMIT, g.gdtr_limit as u64);
    let w = w.insert(field::GUEST_IDTR_BASE, g.idtr_base);
    let w = w.insert(field::GUEST_IDTR_LIMIT, g.idtr_limit as u64);
    let w = w.insert(field::GUEST_DEBUGCTL, g.debugctl);
    let w = w.insert(field::GUEST_SYSENTER_CS, u.guest_sysenter_cs as u64);
    let w = w.insert(field::GUEST_SYSENTER_ESP, g.sysenter_esp);
    let w = w.insert(field::GUEST_SYSENTER_EIP, g.sysenter_eip);
    let w = w.insert(field::GUEST_PAT, g.pat);
    let w = w.insert(field::GUEST_EFER, g.efer);
    let w = w.insert(field::GUEST_ACTIVITY, g.activity as u64);
    let w = w.insert(field::GUEST_INTERRUPTIBILITY, g.interruptibility as u64);
    let w = w.insert(field::GUEST_PENDING_DEBUG, g.pending_debug);
    let w = w.insert(field::LINK_POINTER, g.link_pointer);
    let w = w.insert(field::GUEST_PDPTE0, g.pdpte0);
    let w = w.insert(field::GUEST_PDPTE1, g.pdpte1);
    let w = w.insert(field::GUEST_PDPTE2, g.pdpte2);
    w.insert(field::GUEST_PDPTE3, g.pdpte3)
}

/// `w` with the first part of `guest_writes`, for guest state `g` and `u` (`write_regs_a`): the
/// control registers, RSP, RIP, and RFLAGS.
#[verifier::opaque]
pub open spec fn regs_writes_a(w: Map<u32, u64>, g: VmcsGuest, u: Unchecked) -> Map<u32, u64> {
    let w = w.insert(field::GUEST_CR0, g.cr0);
    let w = w.insert(field::GUEST_CR3, g.cr3);
    let w = w.insert(field::GUEST_CR4, g.cr4);
    let w = w.insert(field::GUEST_DR7, g.dr7);
    let w = w.insert(field::GUEST_RSP, u.rsp);
    let w = w.insert(field::GUEST_RIP, g.rip);
    w.insert(field::GUEST_RFLAGS, g.rflags)
}

/// `w` with the second part of `guest_writes` (`write_regs_b`): the descriptor tables,
/// IA32_DEBUGCTL, and IA32_SYSENTER_CS.
#[verifier::opaque]
pub open spec fn regs_writes_b(w: Map<u32, u64>, g: VmcsGuest, u: Unchecked) -> Map<u32, u64> {
    let w = w.insert(field::GUEST_GDTR_BASE, g.gdtr_base);
    let w = w.insert(field::GUEST_GDTR_LIMIT, g.gdtr_limit as u64);
    let w = w.insert(field::GUEST_IDTR_BASE, g.idtr_base);
    let w = w.insert(field::GUEST_IDTR_LIMIT, g.idtr_limit as u64);
    let w = w.insert(field::GUEST_DEBUGCTL, g.debugctl);
    w.insert(field::GUEST_SYSENTER_CS, u.guest_sysenter_cs as u64)
}

/// `w` with the third part of `guest_writes` (`write_regs_c`): the rest of the MSRs, the activity
/// state, and the interruptibility state.
#[verifier::opaque]
pub open spec fn regs_writes_c(w: Map<u32, u64>, g: VmcsGuest) -> Map<u32, u64> {
    let w = w.insert(field::GUEST_SYSENTER_ESP, g.sysenter_esp);
    let w = w.insert(field::GUEST_SYSENTER_EIP, g.sysenter_eip);
    let w = w.insert(field::GUEST_PAT, g.pat);
    let w = w.insert(field::GUEST_EFER, g.efer);
    let w = w.insert(field::GUEST_ACTIVITY, g.activity as u64);
    w.insert(field::GUEST_INTERRUPTIBILITY, g.interruptibility as u64)
}

/// `w` with the last part of `guest_writes` (`write_regs_d`): the pending debug exceptions, the
/// VMCS link pointer, and the PDPTEs.
#[verifier::opaque]
pub open spec fn regs_writes_d(w: Map<u32, u64>, g: VmcsGuest) -> Map<u32, u64> {
    let w = w.insert(field::GUEST_PENDING_DEBUG, g.pending_debug);
    let w = w.insert(field::LINK_POINTER, g.link_pointer);
    let w = w.insert(field::GUEST_PDPTE0, g.pdpte0);
    let w = w.insert(field::GUEST_PDPTE1, g.pdpte1);
    let w = w.insert(field::GUEST_PDPTE2, g.pdpte2);
    w.insert(field::GUEST_PDPTE3, g.pdpte3)
}

/// `w` with the writes that `write_fields` makes for shadow `v`'s guest segment registers, in its
/// order (`write_segments`).
pub open spec fn segments_writes(w: Map<u32, u64>, v: Vmcs) -> Map<u32, u64> {
    let g = v.checked.guest;
    let w = segment_writes(w, 0, g.es);
    let w = segment_writes(w, 1, g.cs);
    let w = segment_writes(w, 2, g.ss);
    let w = segment_writes(w, 3, g.ds);
    let w = segment_writes(w, 4, g.fs);
    let w = segment_writes(w, 5, g.gs);
    let w = segment_writes(w, 6, g.ldtr);
    segment_writes(w, 7, g.tr)
}

/// `w` with the writes that `write_fields` makes for shadow `v`, in its order: the VMCS's model
/// from the model before, or the current VMCS's contents from what the VMCS held before.
pub open spec fn writes(w: Map<u32, u64>, v: Vmcs) -> Map<u32, u64> {
    let g = v.checked.guest;
    let w = guest_writes(host_writes(control_writes(w, v), v), v);
    let w = segment_writes(w, 0, g.es);
    let w = segment_writes(w, 1, g.cs);
    let w = segment_writes(w, 2, g.ss);
    let w = segment_writes(w, 3, g.ds);
    let w = segment_writes(w, 4, g.fs);
    let w = segment_writes(w, 5, g.gs);
    let w = segment_writes(w, 6, g.ldtr);
    let w = segment_writes(w, 7, g.tr);
    if v.checked.controls.proc2 & 0x10_0000 != 0 {
        w.insert(field::XSS_EXIT_BITMAP, v.unchecked.xss_exiting)
    } else {
        w
    }
}

/// Guest segment register `index`, in `field`'s order, as a VMCS with contents `m` holds it.
pub open spec fn segment(m: Map<u32, u64>, index: u32) -> Segment {
    Segment {
        selector: m[(field::GUEST_ES_SELECTOR + 2 * index) as u32] as u16,
        base: m[(field::GUEST_ES_BASE + 2 * index) as u32],
        limit: m[(field::GUEST_ES_LIMIT + 2 * index) as u32] as u32,
        access_rights: m[(field::GUEST_ES_ACCESS_RIGHTS + 2 * index) as u32] as u32,
    }
}

/// The fields that VM-entry checks read, as a VMCS with contents `m`, by encoding, holds them. A
/// 16-bit or 32-bit field keeps the low bits of the 64-bit operand that VMWRITE wrote to it (SDM
/// Vol. 2B, VMWRITE), and the model's field has that width.
pub open spec fn decode(m: Map<u32, u64>) -> Checked {
    Checked {
        controls: VmcsControls {
            pin: m[field::PIN_CONTROLS] as u32,
            proc1: m[field::PROC_CONTROLS] as u32,
            proc2: m[field::PROC_CONTROLS2] as u32,
            exit: m[field::EXIT_CONTROLS] as u32,
            entry: m[field::ENTRY_CONTROLS] as u32,
            cr3_target_count: m[field::CR3_TARGET_COUNT] as u32,
            io_bitmap_a: m[field::IO_BITMAP_A],
            io_bitmap_b: m[field::IO_BITMAP_B],
            msr_bitmap: m[field::MSR_BITMAP],
            vpid: m[field::VPID] as u16,
            eptp: m[field::EPT_POINTER],
            tsc_multiplier: m[field::TSC_MULTIPLIER],
            exit_msr_store_count: m[field::EXIT_MSR_STORE_COUNT] as u32,
            exit_msr_load_count: m[field::EXIT_MSR_LOAD_COUNT] as u32,
            entry_msr_load_count: m[field::ENTRY_MSR_LOAD_COUNT] as u32,
            event: m[field::ENTRY_INTERRUPTION_INFO] as u32,
            event_error_code: m[field::ENTRY_EXCEPTION_ERROR_CODE] as u32,
            entry_instruction_length: m[field::ENTRY_INSTRUCTION_LENGTH] as u32,
        },
        host: VmcsHost {
            cr0: m[field::HOST_CR0],
            cr3: m[field::HOST_CR3],
            cr4: m[field::HOST_CR4],
            rip: m[field::HOST_RIP],
            cs: m[field::HOST_CS_SELECTOR] as u16,
            ss: m[field::HOST_SS_SELECTOR] as u16,
            ds: m[field::HOST_DS_SELECTOR] as u16,
            es: m[field::HOST_ES_SELECTOR] as u16,
            fs: m[field::HOST_FS_SELECTOR] as u16,
            gs: m[field::HOST_GS_SELECTOR] as u16,
            tr: m[field::HOST_TR_SELECTOR] as u16,
            fs_base: m[field::HOST_FS_BASE],
            gs_base: m[field::HOST_GS_BASE],
            tr_base: m[field::HOST_TR_BASE],
            gdtr_base: m[field::HOST_GDTR_BASE],
            idtr_base: m[field::HOST_IDTR_BASE],
            sysenter_esp: m[field::HOST_SYSENTER_ESP],
            sysenter_eip: m[field::HOST_SYSENTER_EIP],
            pat: m[field::HOST_PAT],
            efer: m[field::HOST_EFER],
        },
        guest: VmcsGuest {
            cr0: m[field::GUEST_CR0],
            cr3: m[field::GUEST_CR3],
            cr4: m[field::GUEST_CR4],
            dr7: m[field::GUEST_DR7],
            rip: m[field::GUEST_RIP],
            rflags: m[field::GUEST_RFLAGS],
            es: segment(m, 0),
            cs: segment(m, 1),
            ss: segment(m, 2),
            ds: segment(m, 3),
            fs: segment(m, 4),
            gs: segment(m, 5),
            ldtr: segment(m, 6),
            tr: segment(m, 7),
            gdtr_base: m[field::GUEST_GDTR_BASE],
            gdtr_limit: m[field::GUEST_GDTR_LIMIT] as u32,
            idtr_base: m[field::GUEST_IDTR_BASE],
            idtr_limit: m[field::GUEST_IDTR_LIMIT] as u32,
            debugctl: m[field::GUEST_DEBUGCTL],
            sysenter_esp: m[field::GUEST_SYSENTER_ESP],
            sysenter_eip: m[field::GUEST_SYSENTER_EIP],
            pat: m[field::GUEST_PAT],
            efer: m[field::GUEST_EFER],
            activity: m[field::GUEST_ACTIVITY] as u32,
            interruptibility: m[field::GUEST_INTERRUPTIBILITY] as u32,
            pending_debug: m[field::GUEST_PENDING_DEBUG],
            link_pointer: m[field::LINK_POINTER],
            pdpte0: m[field::GUEST_PDPTE0],
            pdpte1: m[field::GUEST_PDPTE1],
            pdpte2: m[field::GUEST_PDPTE2],
            pdpte3: m[field::GUEST_PDPTE3],
        },
    }
}

/// The fields that VM-entry checks read, as a VM entry by `run` finds them: `run` wrote shadow
/// `v` to the current VMCS, which held `prior` before, and still does in the fields that `run`
/// doesn't write.
pub open spec fn entered(prior: Map<u32, u64>, v: Vmcs) -> Checked {
    decode(writes(prior, v))
}

/// A VM entry as the VM-entry checks see it (T8): the processor's VMX capabilities, the VMCS
/// fields that the checks read, the VMCS's launch state, and whether the entry is VMRESUME rather
/// than VMLAUNCH.
pub struct Entry {
    pub caps: VmxCaps,
    pub vmcs: Checked,
    pub launched: bool,
    pub resume: bool,
}

/// T8's `passes` for hv: hv-hwspec's VM-entry checks.
pub open spec fn passes(e: Entry) -> bool {
    vm_entry_checks_pass(e.caps, e.vmcs, e.launched, e.resume)
}

/// The VM entry that `run` executes for shadow `v`, on a processor with capabilities `caps`, over
/// a current VMCS that held `prior` before: VMRESUME while the shadow is launched, and VMLAUNCH
/// while it's clear.
pub open spec fn entry(caps: VmxCaps, v: Vmcs, prior: Map<u32, u64>) -> Entry {
    Entry { caps, vmcs: entered(prior, v), launched: v.launched, resume: v.launched }
}

/// What `run` ensures of its VM entries, for shadow `v` on a processor with capabilities `caps`,
/// when it returns `r`: unless it refused the shadow, and so executed no VMLAUNCH or VMRESUME, its
/// entry passes the checks, whatever the VMCS held before in the fields that it doesn't write.
pub open spec fn ran(caps: VmxCaps, v: Vmcs, r: Result<Exit, NotRun>) -> bool {
    !(r matches Err(NotRun::Invalid)) ==> forall|prior: Map<u32, u64>| #[trigger]
        passes(entry(caps, v, prior))
}

/// T8's `entered` for hv: the VM entries that hv executes, which are `run`'s, as its postcondition
/// (`ran`) describes them: those of a call that didn't refuse its shadow, over whatever the VMCS
/// held before.
pub open spec fn made(e: Entry) -> bool {
    exists|caps: VmxCaps, v: Vmcs, r: Result<Exit, NotRun>, prior: Map<u32, u64>|
        #![trigger ran(caps, v, r), entry(caps, v, prior)]
        {
            &&& ran(caps, v, r)
            &&& !(r matches Err(NotRun::Invalid))
            &&& e == entry(caps, v, prior)
        }
}

/// VMCS shadow `new` keeps what an entry and an exit don't change of `old`: its region, its
/// controls, its host state, and the fields beside them but the guest's RSP and
/// IA32_SYSENTER_CS, which the exit saves.
pub open spec fn kept(old: Vmcs, new: Vmcs) -> bool {
    &&& new.region == old.region
    &&& new.checked.controls == old.checked.controls
    &&& new.checked.host == old.checked.host
    &&& new.unchecked.host_sysenter_cs == old.unchecked.host_sysenter_cs
    &&& new.unchecked.exception_bitmap == old.unchecked.exception_bitmap
    &&& new.unchecked.pf_error_code_mask == old.unchecked.pf_error_code_mask
    &&& new.unchecked.pf_error_code_match == old.unchecked.pf_error_code_match
    &&& new.unchecked.cr0_mask == old.unchecked.cr0_mask
    &&& new.unchecked.cr0_read_shadow == old.unchecked.cr0_read_shadow
    &&& new.unchecked.cr4_mask == old.unchecked.cr4_mask
    &&& new.unchecked.cr4_read_shadow == old.unchecked.cr4_read_shadow
    &&& new.unchecked.tsc_offset == old.unchecked.tsc_offset
    &&& new.unchecked.xss_exiting == old.unchecked.xss_exiting
}

/// Shadow `v`'s stable control fields (`known::stable`): the control fields that `write_fields`
/// writes but those of `entry_writes`.
pub open spec fn stable_of(v: Vmcs) -> Stable {
    let (c, u) = (v.checked.controls, v.unchecked);
    Stable {
        pin: c.pin,
        proc2: c.proc2,
        exit: c.exit,
        cr3_target_count: c.cr3_target_count,
        io_bitmap_a: c.io_bitmap_a,
        io_bitmap_b: c.io_bitmap_b,
        msr_bitmap: c.msr_bitmap,
        tsc_offset: u.tsc_offset,
        vpid: c.vpid,
        exit_msr_store_count: c.exit_msr_store_count,
        exit_msr_load_count: c.exit_msr_load_count,
        entry_msr_load_count: c.entry_msr_load_count,
        exception_bitmap: u.exception_bitmap,
        pf_error_code_mask: u.pf_error_code_mask,
        pf_error_code_match: u.pf_error_code_match,
        cr0_mask: u.cr0_mask,
        cr0_read_shadow: u.cr0_read_shadow,
        cr4_mask: u.cr4_mask,
        cr4_read_shadow: u.cr4_read_shadow,
        tsc_multiplier: c.tsc_multiplier,
    }
}

/// Shadow `v`'s host-state fields (`known::host`).
pub open spec fn host_of(v: Vmcs) -> HostKey {
    let h = v.checked.host;
    HostKey {
        cr0: h.cr0,
        cr3: h.cr3,
        cr4: h.cr4,
        rip: h.rip,
        cs: h.cs,
        ss: h.ss,
        ds: h.ds,
        es: h.es,
        fs: h.fs,
        gs: h.gs,
        tr: h.tr,
        fs_base: h.fs_base,
        gs_base: h.gs_base,
        tr_base: h.tr_base,
        gdtr_base: h.gdtr_base,
        idtr_base: h.idtr_base,
        sysenter_cs: v.unchecked.host_sysenter_cs,
        sysenter_esp: h.sysenter_esp,
        sysenter_eip: h.sysenter_eip,
        pat: h.pat,
        efer: h.efer,
    }
}

/// Whether `e` encodes one of the stable control fields.
pub open spec fn stable_key(e: u32) -> bool {
    ||| e == field::PIN_CONTROLS
    ||| e == field::PROC_CONTROLS2
    ||| e == field::EXIT_CONTROLS
    ||| e == field::CR3_TARGET_COUNT
    ||| e == field::IO_BITMAP_A
    ||| e == field::IO_BITMAP_B
    ||| e == field::MSR_BITMAP
    ||| e == field::TSC_OFFSET
    ||| e == field::VPID
    ||| e == field::EXIT_MSR_STORE_COUNT
    ||| e == field::EXIT_MSR_LOAD_COUNT
    ||| e == field::ENTRY_MSR_LOAD_COUNT
    ||| e == field::EXCEPTION_BITMAP
    ||| e == field::PF_ERROR_CODE_MASK
    ||| e == field::PF_ERROR_CODE_MATCH
    ||| e == field::CR0_GUEST_HOST_MASK
    ||| e == field::CR0_READ_SHADOW
    ||| e == field::CR4_GUEST_HOST_MASK
    ||| e == field::CR4_READ_SHADOW
    ||| e == field::TSC_MULTIPLIER
}

/// Whether `e` encodes one of the host-state fields that `write_fields` writes.
pub open spec fn host_key(e: u32) -> bool {
    ||| e == field::HOST_CR0
    ||| e == field::HOST_CR3
    ||| e == field::HOST_CR4
    ||| e == field::HOST_RIP
    ||| e == field::HOST_CS_SELECTOR
    ||| e == field::HOST_SS_SELECTOR
    ||| e == field::HOST_DS_SELECTOR
    ||| e == field::HOST_ES_SELECTOR
    ||| e == field::HOST_FS_SELECTOR
    ||| e == field::HOST_GS_SELECTOR
    ||| e == field::HOST_TR_SELECTOR
    ||| e == field::HOST_FS_BASE
    ||| e == field::HOST_GS_BASE
    ||| e == field::HOST_TR_BASE
    ||| e == field::HOST_GDTR_BASE
    ||| e == field::HOST_IDTR_BASE
    ||| e == field::HOST_SYSENTER_CS
    ||| e == field::HOST_SYSENTER_ESP
    ||| e == field::HOST_SYSENTER_EIP
    ||| e == field::HOST_PAT
    ||| e == field::HOST_EFER
}

/// Whether a VMCS with contents `m` holds stable fields `s`, as `write_fields` writes them.
pub open spec fn stable_known(m: Map<u32, u64>, s: Stable) -> bool {
    &&& m.contains_key(field::PIN_CONTROLS) && m[field::PIN_CONTROLS] == s.pin as u64
    &&& m.contains_key(field::PROC_CONTROLS2) && m[field::PROC_CONTROLS2] == s.proc2 as u64
    &&& m.contains_key(field::EXIT_CONTROLS) && m[field::EXIT_CONTROLS] == s.exit as u64
    &&& m.contains_key(field::CR3_TARGET_COUNT) && m[field::CR3_TARGET_COUNT]
        == s.cr3_target_count as u64
    &&& m.contains_key(field::IO_BITMAP_A) && m[field::IO_BITMAP_A] == s.io_bitmap_a
    &&& m.contains_key(field::IO_BITMAP_B) && m[field::IO_BITMAP_B] == s.io_bitmap_b
    &&& m.contains_key(field::MSR_BITMAP) && m[field::MSR_BITMAP] == s.msr_bitmap
    &&& m.contains_key(field::TSC_OFFSET) && m[field::TSC_OFFSET] == s.tsc_offset
    &&& m.contains_key(field::VPID) && m[field::VPID] == s.vpid as u64
    &&& m.contains_key(field::EXIT_MSR_STORE_COUNT) && m[field::EXIT_MSR_STORE_COUNT]
        == s.exit_msr_store_count as u64
    &&& m.contains_key(field::EXIT_MSR_LOAD_COUNT) && m[field::EXIT_MSR_LOAD_COUNT]
        == s.exit_msr_load_count as u64
    &&& m.contains_key(field::ENTRY_MSR_LOAD_COUNT) && m[field::ENTRY_MSR_LOAD_COUNT]
        == s.entry_msr_load_count as u64
    &&& m.contains_key(field::EXCEPTION_BITMAP) && m[field::EXCEPTION_BITMAP]
        == s.exception_bitmap as u64
    &&& m.contains_key(field::PF_ERROR_CODE_MASK) && m[field::PF_ERROR_CODE_MASK]
        == s.pf_error_code_mask as u64
    &&& m.contains_key(field::PF_ERROR_CODE_MATCH) && m[field::PF_ERROR_CODE_MATCH]
        == s.pf_error_code_match as u64
    &&& m.contains_key(field::CR0_GUEST_HOST_MASK) && m[field::CR0_GUEST_HOST_MASK] == s.cr0_mask
    &&& m.contains_key(field::CR0_READ_SHADOW) && m[field::CR0_READ_SHADOW] == s.cr0_read_shadow
    &&& m.contains_key(field::CR4_GUEST_HOST_MASK) && m[field::CR4_GUEST_HOST_MASK] == s.cr4_mask
    &&& m.contains_key(field::CR4_READ_SHADOW) && m[field::CR4_READ_SHADOW] == s.cr4_read_shadow
    &&& s.proc2 & 0x200_0000 != 0 ==> m.contains_key(field::TSC_MULTIPLIER)
        && m[field::TSC_MULTIPLIER] == s.tsc_multiplier
}

/// Whether a VMCS with contents `m` holds host-state fields `k`, as `write_fields` writes them.
pub open spec fn host_known(m: Map<u32, u64>, k: HostKey) -> bool {
    &&& m.contains_key(field::HOST_CR0) && m[field::HOST_CR0] == k.cr0
    &&& m.contains_key(field::HOST_CR3) && m[field::HOST_CR3] == k.cr3
    &&& m.contains_key(field::HOST_CR4) && m[field::HOST_CR4] == k.cr4
    &&& m.contains_key(field::HOST_RIP) && m[field::HOST_RIP] == k.rip
    &&& m.contains_key(field::HOST_CS_SELECTOR) && m[field::HOST_CS_SELECTOR] == k.cs as u64
    &&& m.contains_key(field::HOST_SS_SELECTOR) && m[field::HOST_SS_SELECTOR] == k.ss as u64
    &&& m.contains_key(field::HOST_DS_SELECTOR) && m[field::HOST_DS_SELECTOR] == k.ds as u64
    &&& m.contains_key(field::HOST_ES_SELECTOR) && m[field::HOST_ES_SELECTOR] == k.es as u64
    &&& m.contains_key(field::HOST_FS_SELECTOR) && m[field::HOST_FS_SELECTOR] == k.fs as u64
    &&& m.contains_key(field::HOST_GS_SELECTOR) && m[field::HOST_GS_SELECTOR] == k.gs as u64
    &&& m.contains_key(field::HOST_TR_SELECTOR) && m[field::HOST_TR_SELECTOR] == k.tr as u64
    &&& m.contains_key(field::HOST_FS_BASE) && m[field::HOST_FS_BASE] == k.fs_base
    &&& m.contains_key(field::HOST_GS_BASE) && m[field::HOST_GS_BASE] == k.gs_base
    &&& m.contains_key(field::HOST_TR_BASE) && m[field::HOST_TR_BASE] == k.tr_base
    &&& m.contains_key(field::HOST_GDTR_BASE) && m[field::HOST_GDTR_BASE] == k.gdtr_base
    &&& m.contains_key(field::HOST_IDTR_BASE) && m[field::HOST_IDTR_BASE] == k.idtr_base
    &&& m.contains_key(field::HOST_SYSENTER_CS) && m[field::HOST_SYSENTER_CS]
        == k.sysenter_cs as u64
    &&& m.contains_key(field::HOST_SYSENTER_ESP) && m[field::HOST_SYSENTER_ESP] == k.sysenter_esp
    &&& m.contains_key(field::HOST_SYSENTER_EIP) && m[field::HOST_SYSENTER_EIP] == k.sysenter_eip
    &&& m.contains_key(field::HOST_PAT) && m[field::HOST_PAT] == k.pat
    &&& m.contains_key(field::HOST_EFER) && m[field::HOST_EFER] == k.efer
}

/// `w` with the control fields that `write_fields` writes for every entry of shadow `v`, in
/// `control_writes`' order: the primary processor-based controls, which the interrupt and NMI
/// windows change, the VM-entry controls, the EPT pointer, and the event that the entry injects.
/// `write_controls` skips those that `Known::recent` says the VMCS holds already.
pub open spec fn entry_writes(w: Map<u32, u64>, v: Vmcs) -> Map<u32, u64> {
    let c = v.checked.controls;
    let w = w.insert(field::PROC_CONTROLS, c.proc1 as u64);
    let w = w.insert(field::ENTRY_CONTROLS, c.entry as u64);
    let w = w.insert(field::EPT_POINTER, c.eptp);
    let w = w.insert(field::ENTRY_INTERRUPTION_INFO, c.event as u64);
    let w = w.insert(field::ENTRY_EXCEPTION_ERROR_CODE, c.event_error_code as u64);
    w.insert(field::ENTRY_INSTRUCTION_LENGTH, c.entry_instruction_length as u64)
}

/// Whether a VMCS with contents `m` holds each field that `r` knows, with `r`'s value.
pub open spec fn recent_known(m: Map<u32, u64>, r: Recent) -> bool {
    &&& r.proc1 matches Some(x) ==> has(m, field::PROC_CONTROLS, x as u64)
    &&& r.error_code matches Some(x) ==> has(m, field::ENTRY_EXCEPTION_ERROR_CODE, x as u64)
    &&& r.length matches Some(x) ==> has(m, field::ENTRY_INSTRUCTION_LENGTH, x as u64)
    &&& r.xss matches Some(x) ==> has(m, field::XSS_EXIT_BITMAP, x)
}

/// Whether a write to the field whose encoding is `e` keeps each field that `r` knows.
pub open spec fn recent_apart(r: Recent, e: u32) -> bool {
    &&& r.proc1 is Some ==> e != field::PROC_CONTROLS
    &&& r.error_code is Some ==> e != field::ENTRY_EXCEPTION_ERROR_CODE
    &&& r.length is Some ==> e != field::ENTRY_INSTRUCTION_LENGTH
    &&& r.xss is Some ==> e != field::XSS_EXIT_BITMAP
}

/// Shadow `v`'s guest-state fields that `GuestRegs` holds (`known::regs`).
pub open spec fn regs_of(v: Vmcs) -> GuestRegs {
    let (g, u) = (v.checked.guest, v.unchecked);
    GuestRegs {
        cr0: g.cr0,
        cr3: g.cr3,
        cr4: g.cr4,
        dr7: g.dr7,
        rsp: u.rsp,
        rip: g.rip,
        rflags: g.rflags,
        gdtr_base: g.gdtr_base,
        gdtr_limit: g.gdtr_limit,
        idtr_base: g.idtr_base,
        idtr_limit: g.idtr_limit,
        debugctl: g.debugctl,
        sysenter_cs: u.guest_sysenter_cs,
        sysenter_esp: g.sysenter_esp,
        sysenter_eip: g.sysenter_eip,
        pat: g.pat,
        efer: g.efer,
        activity: g.activity,
        interruptibility: g.interruptibility,
        pending_debug: g.pending_debug,
        pdpte0: g.pdpte0,
        pdpte1: g.pdpte1,
        pdpte2: g.pdpte2,
        pdpte3: g.pdpte3,
    }
}

/// Segment register `s` (`known::seg`).
pub open spec fn seg_of(s: Segment) -> SegKey {
    SegKey { selector: s.selector, base: s.base, limit: s.limit, access_rights: s.access_rights }
}

/// Shadow `v`'s guest segment registers (`known::segments`).
pub open spec fn segments_of(v: Vmcs) -> GuestSegments {
    let g = v.checked.guest;
    GuestSegments {
        es: seg_of(g.es),
        cs: seg_of(g.cs),
        ss: seg_of(g.ss),
        ds: seg_of(g.ds),
        fs: seg_of(g.fs),
        gs: seg_of(g.gs),
        ldtr: seg_of(g.ldtr),
        tr: seg_of(g.tr),
    }
}

/// Whether `e` encodes one of the guest-state fields that `GuestRegs` holds.
pub open spec fn regs_key(e: u32) -> bool {
    ||| e == field::GUEST_CR0
    ||| e == field::GUEST_CR3
    ||| e == field::GUEST_CR4
    ||| e == field::GUEST_DR7
    ||| e == field::GUEST_RSP
    ||| e == field::GUEST_RIP
    ||| e == field::GUEST_RFLAGS
    ||| e == field::GUEST_GDTR_BASE
    ||| e == field::GUEST_GDTR_LIMIT
    ||| e == field::GUEST_IDTR_BASE
    ||| e == field::GUEST_IDTR_LIMIT
    ||| e == field::GUEST_DEBUGCTL
    ||| e == field::GUEST_SYSENTER_CS
    ||| e == field::GUEST_SYSENTER_ESP
    ||| e == field::GUEST_SYSENTER_EIP
    ||| e == field::GUEST_PAT
    ||| e == field::GUEST_EFER
    ||| e == field::GUEST_ACTIVITY
    ||| e == field::GUEST_INTERRUPTIBILITY
    ||| e == field::GUEST_PENDING_DEBUG
    ||| e == field::GUEST_PDPTE0
    ||| e == field::GUEST_PDPTE1
    ||| e == field::GUEST_PDPTE2
    ||| e == field::GUEST_PDPTE3
}

/// Whether `e` encodes a field of a guest segment register: a selector, base, limit, or access
/// rights, of the eight that `field` lists from ES on.
pub open spec fn segments_key(e: u32) -> bool {
    &&& e % 2 == 0
    &&& {
        ||| field::GUEST_ES_SELECTOR <= e <= field::GUEST_ES_SELECTOR + 14
        ||| field::GUEST_ES_BASE <= e <= field::GUEST_ES_BASE + 14
        ||| field::GUEST_ES_LIMIT <= e <= field::GUEST_ES_LIMIT + 14
        ||| field::GUEST_ES_ACCESS_RIGHTS <= e <= field::GUEST_ES_ACCESS_RIGHTS + 14
    }
}

/// Whether a VMCS with contents `m` holds guest-state fields `r`, in the four parts that
/// `write_regs` writes (`regs_writes_a` to `regs_writes_d`).
pub open spec fn regs_known(m: Map<u32, u64>, r: GuestRegs) -> bool {
    &&& regs_known_a(m, r)
    &&& regs_known_b(m, r)
    &&& regs_known_c(m, r)
    &&& regs_known_d(m, r)
}

/// `regs_known` for the control registers, RSP, RIP, and RFLAGS.
pub open spec fn regs_known_a(m: Map<u32, u64>, r: GuestRegs) -> bool {
    &&& has(m, field::GUEST_CR0, r.cr0)
    &&& has(m, field::GUEST_CR3, r.cr3)
    &&& has(m, field::GUEST_CR4, r.cr4)
    &&& has(m, field::GUEST_DR7, r.dr7)
    &&& has(m, field::GUEST_RSP, r.rsp)
    &&& has(m, field::GUEST_RIP, r.rip)
    &&& has(m, field::GUEST_RFLAGS, r.rflags)
}

/// `regs_known` for the descriptor tables, IA32_DEBUGCTL, and IA32_SYSENTER_CS.
pub open spec fn regs_known_b(m: Map<u32, u64>, r: GuestRegs) -> bool {
    &&& has(m, field::GUEST_GDTR_BASE, r.gdtr_base)
    &&& has(m, field::GUEST_GDTR_LIMIT, r.gdtr_limit as u64)
    &&& has(m, field::GUEST_IDTR_BASE, r.idtr_base)
    &&& has(m, field::GUEST_IDTR_LIMIT, r.idtr_limit as u64)
    &&& has(m, field::GUEST_DEBUGCTL, r.debugctl)
    &&& has(m, field::GUEST_SYSENTER_CS, r.sysenter_cs as u64)
}

/// `regs_known` for the rest of the MSRs, the activity state, and the interruptibility state.
pub open spec fn regs_known_c(m: Map<u32, u64>, r: GuestRegs) -> bool {
    &&& has(m, field::GUEST_SYSENTER_ESP, r.sysenter_esp)
    &&& has(m, field::GUEST_SYSENTER_EIP, r.sysenter_eip)
    &&& has(m, field::GUEST_PAT, r.pat)
    &&& has(m, field::GUEST_EFER, r.efer)
    &&& has(m, field::GUEST_ACTIVITY, r.activity as u64)
    &&& has(m, field::GUEST_INTERRUPTIBILITY, r.interruptibility as u64)
}

/// `regs_known` for the pending debug exceptions and the PDPTEs.
pub open spec fn regs_known_d(m: Map<u32, u64>, r: GuestRegs) -> bool {
    &&& has(m, field::GUEST_PENDING_DEBUG, r.pending_debug)
    &&& has(m, field::GUEST_PDPTE0, r.pdpte0)
    &&& has(m, field::GUEST_PDPTE1, r.pdpte1)
    &&& has(m, field::GUEST_PDPTE2, r.pdpte2)
    &&& has(m, field::GUEST_PDPTE3, r.pdpte3)
}

/// Whether a VMCS with contents `m` holds `x` in the field whose encoding is `e`.
pub open spec fn has(m: Map<u32, u64>, e: u32, x: u64) -> bool {
    m.contains_key(e) && m[e] == x
}

/// Whether a VMCS with contents `m` holds `k` as guest segment register `index`, in `field`'s
/// order.
pub open spec fn segment_known(m: Map<u32, u64>, index: u32, k: SegKey) -> bool {
    let (sel, base) = (
        (field::GUEST_ES_SELECTOR + 2 * index) as u32,
        (field::GUEST_ES_BASE + 2 * index) as u32,
    );
    let (limit, rights) = (
        (field::GUEST_ES_LIMIT + 2 * index) as u32,
        (field::GUEST_ES_ACCESS_RIGHTS + 2 * index) as u32,
    );
    &&& m.contains_key(sel) && m[sel] == k.selector as u64
    &&& m.contains_key(base) && m[base] == k.base
    &&& m.contains_key(limit) && m[limit] == k.limit as u64
    &&& m.contains_key(rights) && m[rights] == k.access_rights as u64
}

/// Whether a VMCS with contents `m` holds guest segment registers `s`.
pub open spec fn segments_known(m: Map<u32, u64>, s: GuestSegments) -> bool {
    &&& segment_known(m, 0, s.es)
    &&& segment_known(m, 1, s.cs)
    &&& segment_known(m, 2, s.ss)
    &&& segment_known(m, 3, s.ds)
    &&& segment_known(m, 4, s.fs)
    &&& segment_known(m, 5, s.gs)
    &&& segment_known(m, 6, s.ldtr)
    &&& segment_known(m, 7, s.tr)
}

impl Known {
    /// Each copy that `run` keeps holds in the VMCS's model.
    #[verifier::type_invariant]
    pub open(super) spec fn inv(&self) -> bool {
        &&& self.stable matches Some(s) ==> stable_known(self.model.fields(), s)
        &&& recent_known(self.model.fields(), self.recent)
        &&& self.host matches Some(k) ==> host_known(self.model.fields(), k)
        &&& self.regs matches Some(r) ==> regs_known(self.model.fields(), r)
        &&& self.segments matches Some(s) ==> segments_known(self.model.fields(), s)
    }
}

} // verus!
