// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Running a guest from a VMCS shadow on the processor that runs this code (SDM Vol. 3C Chapters
//! 27 to 30), through hv-intrinsics' trusted wrappers: making the VMCS current, writing the
//! shadow to it, entering the guest, and reading the exit and the guest state back.
//!
//! T8 holds at the hardware: `run` enters only with a shadow that passes
//! `vm_entry_checks_pass`, and first writes every field that the check reads to the current VMCS.
//! After the exit it reads the guest state back, so the shadow's guest state stays the one that
//! the processor holds, and the next entry checks it again. The shadow's controls stay the
//! caller's: they say how the next entry goes (`run`).

use core::sync::atomic::AtomicU32;

use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::Segment;
use hv_intrinsics::vmx::{self, Entry, Gprs, Switch, VmFail};
use vstd::prelude::*;

use crate::caps::Caps;
use crate::vmcs::{Vmcs, field};

verus! {

/// Why `run` didn't run the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotRun {
    /// The shadow fails the VM-entry checks (T8), or its controls use a VMCS field that `run`
    /// doesn't write (`fields_written`).
    Invalid,
    /// A VMX instruction failed.
    Failed(VmFail),
    /// The CPU's gate kept hv from entering the guest: hv has work for the CPU first.
    Gated,
}

/// What a VM exit reports (§30.2).
#[derive(Clone, Copy, Debug)]
pub struct Exit {
    /// The basic exit reason in bits 15:0, and bit 31 for a failed VM entry.
    pub reason: u32,
    pub qualification: u64,
    pub instruction_length: u32,
    pub interruption_info: u32,
    pub interruption_error_code: u32,
    pub idt_vectoring_info: u32,
    pub idt_vectoring_error_code: u32,
    pub guest_physical: u64,
    /// The guest-linear address, where the exit qualification says that it's valid (§30.2.1).
    pub guest_linear: u64,
}

/// Whether IDT-vectoring information `info` reports that the exit interrupted an NMI's delivery:
/// it's valid (bit 31), with interruption type NMI (2, bits 10:8) (§30.2.4).
pub open spec fn nmi_cut_short(info: u32) -> bool {
    info & 0x8000_0000 != 0 && (info >> 8) & 7 == 2
}

/// Makes `vmcs` this processor's current VMCS, clear: VMCLEAR, then VMPTRLD (§27.11.3).
///
/// # Safety
///
/// The processor is in VMX root operation, and `vmcs.region` is a 4-KByte frame of hv's that
/// starts with the VMCS revision identifier and isn't active on another processor.
pub unsafe fn load(vmcs: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        !final(vmcs).launched,
        final(vmcs).region == old(vmcs).region && final(vmcs).checked == old(vmcs).checked,
{
    vmcs.launched = false;
    // SAFETY: the caller guarantees that the region is a VMCS region of hv's, inactive elsewhere;
    // VMPTRLD then makes the clear VMCS current.
    unsafe {
        vmx::vmclear(vmcs.region)?;
        vmx::vmptrld(vmcs.region)
    }
}

/// The VM-instruction error number of the current VMCS, after a VMfailValid (§33.4).
pub fn instruction_error() -> Result<u64, VmFail> {
    vmx::vmread(field::INSTRUCTION_ERROR)
}

/// Writes `fields`, pairs of an encoding and a value, to the current VMCS.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_all(fields: &[(u32, u64)]) -> Result<(), VmFail> {
    let mut i = 0;
    while i < fields.len()
        invariant
            i <= fields.len(),
        decreases fields.len() - i,
    {
        // SAFETY: the caller guarantees that the values are sound.
        unsafe { vmx::vmwrite(fields[i].0, fields[i].1)? };
        i += 1;
    }
    Ok(())
}

/// Writes guest segment register `s`, at index `index` in `field`'s order, to the current VMCS.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_segment(index: u32, s: &Segment) -> Result<(), VmFail>
    requires
        index < 8,
{
    // SAFETY: the caller guarantees that the values are sound.
    unsafe {
        write_all(
            &[
                (field::GUEST_ES_SELECTOR + 2 * index, s.selector as u64),
                (field::GUEST_ES_BASE + 2 * index, s.base),
                (field::GUEST_ES_LIMIT + 2 * index, s.limit as u64),
                (field::GUEST_ES_ACCESS_RIGHTS + 2 * index, s.access_rights as u64),
            ],
        )
    }
}

/// Whether controls `c` use only VMCS fields that `write_fields` writes. It doesn't write the
/// VMX-preemption timer value (pin-based bit 6), the CR3-target values, or the PAUSE-loop exiting
/// gap and window (secondary bit 10), which no VMCS of hv's uses.
fn fields_written(c: &VmcsControls) -> bool {
    c.pin & 0x40 == 0 && c.cr3_target_count == 0 && c.proc2 & 0x400 == 0
}

/// Writes every field of `v` to the current VMCS.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_fields(v: &Vmcs) -> Result<(), VmFail> {
    let (c, h, g, u) = (&v.checked.controls, &v.checked.host, &v.checked.guest, &v.unchecked);
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        write_all(
            &[
                (field::PIN_CONTROLS, c.pin as u64),
                (field::PROC_CONTROLS, c.proc1 as u64),
                (field::PROC_CONTROLS2, c.proc2 as u64),
                (field::EXIT_CONTROLS, c.exit as u64),
                (field::ENTRY_CONTROLS, c.entry as u64),
                (field::CR3_TARGET_COUNT, c.cr3_target_count as u64),
                (field::IO_BITMAP_A, c.io_bitmap_a),
                (field::IO_BITMAP_B, c.io_bitmap_b),
                (field::MSR_BITMAP, c.msr_bitmap),
                (field::TSC_OFFSET, u.tsc_offset),
                (field::VPID, c.vpid as u64),
                (field::EPT_POINTER, c.eptp),
                (field::EXIT_MSR_STORE_COUNT, c.exit_msr_store_count as u64),
                (field::EXIT_MSR_LOAD_COUNT, c.exit_msr_load_count as u64),
                (field::ENTRY_MSR_LOAD_COUNT, c.entry_msr_load_count as u64),
                (field::ENTRY_INTERRUPTION_INFO, c.event as u64),
                (field::ENTRY_EXCEPTION_ERROR_CODE, c.event_error_code as u64),
                (field::ENTRY_INSTRUCTION_LENGTH, c.entry_instruction_length as u64),
                (field::EXCEPTION_BITMAP, u.exception_bitmap as u64),
                (field::PF_ERROR_CODE_MASK, u.pf_error_code_mask as u64),
                (field::PF_ERROR_CODE_MATCH, u.pf_error_code_match as u64),
                (field::CR0_GUEST_HOST_MASK, u.cr0_mask),
                (field::CR0_READ_SHADOW, u.cr0_read_shadow),
                (field::CR4_GUEST_HOST_MASK, u.cr4_mask),
                (field::CR4_READ_SHADOW, u.cr4_read_shadow),
            ],
        )?;
        // With "use TSC scaling", the guest's TSC reads scale by the multiplier, which the check
        // reads (§27.6.5). The field exists only where that control can be 1.
        if c.proc2 & 0x200_0000 != 0 {
            vmx::vmwrite(field::TSC_MULTIPLIER, c.tsc_multiplier)?;
        }
        write_all(
            &[
                (field::HOST_CR0, h.cr0),
                (field::HOST_CR3, h.cr3),
                (field::HOST_CR4, h.cr4),
                (field::HOST_RIP, h.rip),
                (field::HOST_CS_SELECTOR, h.cs as u64),
                (field::HOST_SS_SELECTOR, h.ss as u64),
                (field::HOST_DS_SELECTOR, h.ds as u64),
                (field::HOST_ES_SELECTOR, h.es as u64),
                (field::HOST_FS_SELECTOR, h.fs as u64),
                (field::HOST_GS_SELECTOR, h.gs as u64),
                (field::HOST_TR_SELECTOR, h.tr as u64),
                (field::HOST_FS_BASE, h.fs_base),
                (field::HOST_GS_BASE, h.gs_base),
                (field::HOST_TR_BASE, h.tr_base),
                (field::HOST_GDTR_BASE, h.gdtr_base),
                (field::HOST_IDTR_BASE, h.idtr_base),
                (field::HOST_SYSENTER_CS, u.host_sysenter_cs as u64),
                (field::HOST_SYSENTER_ESP, h.sysenter_esp),
                (field::HOST_SYSENTER_EIP, h.sysenter_eip),
                (field::HOST_PAT, h.pat),
                (field::HOST_EFER, h.efer),
            ],
        )?;
        write_all(
            &[
                (field::GUEST_CR0, g.cr0),
                (field::GUEST_CR3, g.cr3),
                (field::GUEST_CR4, g.cr4),
                (field::GUEST_DR7, g.dr7),
                (field::GUEST_RSP, u.rsp),
                (field::GUEST_RIP, g.rip),
                (field::GUEST_RFLAGS, g.rflags),
                (field::GUEST_GDTR_BASE, g.gdtr_base),
                (field::GUEST_GDTR_LIMIT, g.gdtr_limit as u64),
                (field::GUEST_IDTR_BASE, g.idtr_base),
                (field::GUEST_IDTR_LIMIT, g.idtr_limit as u64),
                (field::GUEST_DEBUGCTL, g.debugctl),
                (field::GUEST_SYSENTER_CS, u.guest_sysenter_cs as u64),
                (field::GUEST_SYSENTER_ESP, g.sysenter_esp),
                (field::GUEST_SYSENTER_EIP, g.sysenter_eip),
                (field::GUEST_PAT, g.pat),
                (field::GUEST_EFER, g.efer),
                (field::GUEST_ACTIVITY, g.activity as u64),
                (field::GUEST_INTERRUPTIBILITY, g.interruptibility as u64),
                (field::GUEST_PENDING_DEBUG, g.pending_debug),
                (field::LINK_POINTER, g.link_pointer),
                (field::GUEST_PDPTE0, g.pdpte0),
                (field::GUEST_PDPTE1, g.pdpte1),
                (field::GUEST_PDPTE2, g.pdpte2),
                (field::GUEST_PDPTE3, g.pdpte3),
            ],
        )?;
        write_segment(0, &g.es)?;
        write_segment(1, &g.cs)?;
        write_segment(2, &g.ss)?;
        write_segment(3, &g.ds)?;
        write_segment(4, &g.fs)?;
        write_segment(5, &g.gs)?;
        write_segment(6, &g.ldtr)?;
        write_segment(7, &g.tr)?;
        // With "enable XSAVES/XRSTORS", XSAVES and XRSTORS exit only for the components that both
        // IA32_XSS and the XSS-exiting bitmap enable (§27.6.20). The field exists only where that
        // control can be 1.
        if c.proc2 & 0x10_0000 != 0 {
            vmx::vmwrite(field::XSS_EXIT_BITMAP, u.xss_exiting)?;
        }
        Ok(())
    }
}

/// Reads guest segment register `index`, in `field`'s order, from the current VMCS.
fn read_segment(index: u32) -> Result<Segment, VmFail>
    requires
        index < 8,
{
    Ok(
        Segment {
            selector: vmx::vmread(field::GUEST_ES_SELECTOR + 2 * index)? as u16,
            base: vmx::vmread(field::GUEST_ES_BASE + 2 * index)?,
            limit: vmx::vmread(field::GUEST_ES_LIMIT + 2 * index)? as u32,
            access_rights: vmx::vmread(field::GUEST_ES_ACCESS_RIGHTS + 2 * index)? as u32,
        },
    )
}

/// VMCS shadow `new` keeps what an entry and an exit don't change of `old`: its region, its
/// controls, its host state, and the fields beside them but the guest's RSP and
/// IA32_SYSENTER_CS.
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

/// Reads the guest state that a VM exit saved (§30.3) from the current VMCS into `v`.
fn read_guest(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        kept(*old(v), *final(v)),
        final(v).gprs == old(v).gprs && final(v).launched == old(v).launched,
{
    v.checked.guest.cr0 = vmx::vmread(field::GUEST_CR0)?;
    v.checked.guest.cr3 = vmx::vmread(field::GUEST_CR3)?;
    v.checked.guest.cr4 = vmx::vmread(field::GUEST_CR4)?;
    v.checked.guest.dr7 = vmx::vmread(field::GUEST_DR7)?;
    v.unchecked.rsp = vmx::vmread(field::GUEST_RSP)?;
    v.checked.guest.rip = vmx::vmread(field::GUEST_RIP)?;
    v.checked.guest.rflags = vmx::vmread(field::GUEST_RFLAGS)?;
    v.checked.guest.es = read_segment(0)?;
    v.checked.guest.cs = read_segment(1)?;
    v.checked.guest.ss = read_segment(2)?;
    v.checked.guest.ds = read_segment(3)?;
    v.checked.guest.fs = read_segment(4)?;
    v.checked.guest.gs = read_segment(5)?;
    v.checked.guest.ldtr = read_segment(6)?;
    v.checked.guest.tr = read_segment(7)?;
    v.checked.guest.gdtr_base = vmx::vmread(field::GUEST_GDTR_BASE)?;
    v.checked.guest.gdtr_limit = vmx::vmread(field::GUEST_GDTR_LIMIT)? as u32;
    v.checked.guest.idtr_base = vmx::vmread(field::GUEST_IDTR_BASE)?;
    v.checked.guest.idtr_limit = vmx::vmread(field::GUEST_IDTR_LIMIT)? as u32;
    v.checked.guest.debugctl = vmx::vmread(field::GUEST_DEBUGCTL)?;
    v.unchecked.guest_sysenter_cs = vmx::vmread(field::GUEST_SYSENTER_CS)? as u32;
    v.checked.guest.sysenter_esp = vmx::vmread(field::GUEST_SYSENTER_ESP)?;
    v.checked.guest.sysenter_eip = vmx::vmread(field::GUEST_SYSENTER_EIP)?;
    v.checked.guest.pat = vmx::vmread(field::GUEST_PAT)?;
    v.checked.guest.efer = vmx::vmread(field::GUEST_EFER)?;
    v.checked.guest.activity = vmx::vmread(field::GUEST_ACTIVITY)? as u32;
    v.checked.guest.interruptibility = vmx::vmread(field::GUEST_INTERRUPTIBILITY)? as u32;
    v.checked.guest.pending_debug = vmx::vmread(field::GUEST_PENDING_DEBUG)?;
    v.checked.guest.pdpte0 = vmx::vmread(field::GUEST_PDPTE0)?;
    v.checked.guest.pdpte1 = vmx::vmread(field::GUEST_PDPTE1)?;
    v.checked.guest.pdpte2 = vmx::vmread(field::GUEST_PDPTE2)?;
    v.checked.guest.pdpte3 = vmx::vmread(field::GUEST_PDPTE3)?;
    Ok(())
}

/// Reads what the last VM exit reported from the current VMCS.
fn read_exit() -> Result<Exit, VmFail> {
    Ok(
        Exit {
            reason: vmx::vmread(field::EXIT_REASON)? as u32,
            qualification: vmx::vmread(field::EXIT_QUALIFICATION)?,
            instruction_length: vmx::vmread(field::EXIT_INSTRUCTION_LENGTH)? as u32,
            interruption_info: vmx::vmread(field::EXIT_INTERRUPTION_INFO)? as u32,
            interruption_error_code: vmx::vmread(field::EXIT_INTERRUPTION_ERROR_CODE)? as u32,
            idt_vectoring_info: vmx::vmread(field::IDT_VECTORING_INFO)? as u32,
            idt_vectoring_error_code: vmx::vmread(field::IDT_VECTORING_ERROR_CODE)? as u32,
            guest_physical: vmx::vmread(field::GUEST_PHYSICAL_ADDRESS)?,
            guest_linear: vmx::vmread(field::GUEST_LINEAR_ADDRESS)?,
        },
    )
}

/// Writes `vmcs` to the current VMCS and enters its guest, with VMLAUNCH while it's clear and
/// VMRESUME while it's launched, if it passes the VM-entry checks, its controls use only the
/// fields that `run` writes, and `gate` holds 0 at the entry (`None` for no gate,
/// `vmx::vmlaunch`), and with the mitigations that `switch` turns on; then returns the guest's
/// next exit, with the guest's state read back into `vmcs` and, with `switch.spec_ctrl`, its
/// IA32_SPEC_CTRL in `switch.guest_spec_ctrl`. A VM entry that fails after the checks leaves the
/// launch state as it was (§29.8).
///
/// The shadow's controls stay as the caller set them, since `run` writes them all again before
/// the next entry. A VM exit also updates two VM-entry controls in the VMCS (§30.2): it clears the
/// valid bit of the VM-entry interruption information, and it stores IA32_EFER.LMA in "IA-32e
/// mode guest" (IA32_VMX_MISC[5], which discovery requires). So before the next `run`, the caller
/// clears an event that it injected, or the entry injects it again, and sets "IA-32e mode guest"
/// from the guest's IA32_EFER.LMA, which the check holds to it with "load IA32_EFER" (§29.3.1.1).
///
/// An exit that interrupts an NMI's delivery (`nmi_cut_short`) leaves the blocking by NMI that the
/// delivery set, though no handler runs: `run` drops it from the state that it reads back, so that
/// the NMI can be injected again, which VM entry refuses under blocking by NMI (§29.3.1.5).
///
/// # Safety
///
/// `vmcs` is this processor's current VMCS (`load`), its host state is this processor's
/// (`cpu::host_state`), so that the exit resumes hv, and its EPT and bitmaps give the guest only
/// what it may use. The processor supports what `switch` turns on (`vmx::vmlaunch`).
pub unsafe fn run(
    caps: &Caps,
    vmcs: &mut Vmcs,
    gate: Option<&AtomicU32>,
    switch: &mut Switch,
) -> (r: Result<Exit, NotRun>)
    ensures
        kept(*old(vmcs), *final(vmcs)),
        r is Ok ==> hv_hwspec::vmx::entry::vm_entry_checks_pass(
            caps@,
            old(vmcs).checked,
            old(vmcs).launched,
            old(vmcs).launched,
        ),
        r matches Ok(exit) && nmi_cut_short(exit.idt_vectoring_info)
            ==> final(vmcs).checked.guest.interruptibility & 8 == 0,
{
    if !vmcs.check(caps) || !fields_written(&vmcs.checked.controls) {
        return Err(NotRun::Invalid);
    }
    let launched = vmcs.launched;
    let mut gprs = Gprs { regs: vmcs.gprs };
    // SAFETY: the caller guarantees that the VMCS is current, returns its exits to hv, and confines
    // the guest; the check above guarantees that the entry passes the modeled checks.
    let entered = unsafe {
        match write_fields(vmcs) {
            Ok(()) => {},
            Err(failed) => return Err(NotRun::Failed(failed)),
        }
        if launched {
            vmx::vmresume(&mut gprs, gate, switch)
        } else {
            vmx::vmlaunch(&mut gprs, gate, switch)
        }
    };
    match entered {
        Ok(Entry::Exited) => {},
        Ok(Entry::Gated) => return Err(NotRun::Gated),
        Err(failed) => return Err(NotRun::Failed(failed)),
    }
    vmcs.gprs = gprs.regs;
    let exit = match read_exit() {
        Ok(exit) => exit,
        Err(failed) => return Err(NotRun::Failed(failed)),
    };
    if exit.reason & 0x8000_0000 == 0 {
        vmcs.launched = true;
    }
    if let Err(failed) = read_guest(vmcs) {
        return Err(NotRun::Failed(failed));
    }
    if exit.idt_vectoring_info & 0x8000_0000 != 0 && (exit.idt_vectoring_info >> 8) & 7 == 2 {
        let intr = vmcs.checked.guest.interruptibility;
        vmcs.checked.guest.interruptibility = intr & !8;
        proof {
            assert(intr & !8u32 & 8 == 0) by (bit_vector);
        }
    }
    Ok(exit)
}

} // verus!
