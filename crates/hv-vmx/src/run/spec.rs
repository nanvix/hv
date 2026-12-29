// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `run` writes to the current VMCS, the VMCS that its VM entry then finds there, and what an
//! entry asks of both (`Prepared::ok`, T8).
//!
//! A VMCS's contents are a map from each field's encoding to its value. `write_fields` records its
//! writes in such a map, over whatever the VMCS held before, which hv doesn't track (`writes`), and
//! VM entry finds that map. `decode` gives the fields that VM-entry checks read
//! (`hv_hwspec::vmx::entry::Vmcs`) from a VMCS's contents. Also what a run keeps of its shadow
//! (`kept`), and where what it reads back after an exit comes from: the VMREAD of each field
//! (`read`, `read_back`).

use hv_hwspec::vmx::caps::VmxCaps;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::entry::vm_entry_checks_pass;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use hv_hwspec::vmx::host::VmcsHost;
use hv_intrinsics::vmx;
use hv_spec::exit as model;
use hv_virt::exit::{self as virt, GivenUp};
use vstd::prelude::*;

use super::{Exit, Prepared, nmi_cut_short};
use crate::vmcs::spec::ept_pointer;
use crate::vmcs::{Checked, ENCLS_EXITING, Vmcs, field};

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
    let w = if c.proc2 & 0x200_0000 != 0 {
        w.insert(field::TSC_MULTIPLIER, c.tsc_multiplier)
    } else {
        w
    };
    if c.proc2 & 0x8000 != 0 {
        w.insert(field::ENCLS_EXIT_BITMAP, ENCLS_EXITING)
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

/// `w` with the writes that `write_fields` makes for shadow `v`, in its order: what the current VMCS
/// holds after them, where it held `w` before.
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
/// Vol. 3C §33.3, VMWRITE), and the model's field has that width.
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

/// Controls `c` make a guest's NMIs exit, and its physical interrupts too if it's a child's
/// (`child`), as each entry requires (T5, `hardware::machine::interrupts_ready`). It's opaque, so
/// that the run path hands it on without reasoning about those pin-based controls, which the entry
/// checks read too: only `run::run`, which uses it, and those that make it
/// (`processor::proofs::exits::lemma_interrupts_exit`, `Cpu::run_shadow`) reveal it.
#[verifier::opaque]
pub open spec fn interrupts_exit(c: VmcsControls, child: bool) -> bool {
    &&& c.nmi_exiting()
    &&& child ==> c.external_interrupt_exiting()
}

/// A current VMCS that holds `w` holds shadow `v`: hv wrote every field of it (`writes`), over
/// whatever the VMCS held before.
pub open spec fn holds(w: Map<u32, u64>, v: Vmcs) -> bool {
    exists|prior: Map<u32, u64>| w == #[trigger] writes(prior, v)
}

/// A current VMCS that holds `w` has shadow `v`'s values in the fields that hv writes and no VM-entry
/// check reads (`Unchecked`): hv's bits of CR0 and CR4 and what the guest reads there, and the
/// exceptions that exit, among them (T3, T6).
pub open spec fn unchecked_held(w: Map<u32, u64>, v: Vmcs) -> bool {
    let u = v.unchecked;
    &&& w[field::GUEST_RSP] == u.rsp
    &&& w[field::GUEST_SYSENTER_CS] == u.guest_sysenter_cs as u64
    &&& w[field::HOST_SYSENTER_CS] == u.host_sysenter_cs as u64
    &&& w[field::EXCEPTION_BITMAP] == u.exception_bitmap as u64
    &&& w[field::PF_ERROR_CODE_MASK] == u.pf_error_code_mask as u64
    &&& w[field::PF_ERROR_CODE_MATCH] == u.pf_error_code_match as u64
    &&& w[field::CR0_GUEST_HOST_MASK] == u.cr0_mask
    &&& w[field::CR0_READ_SHADOW] == u.cr0_read_shadow
    &&& w[field::CR4_GUEST_HOST_MASK] == u.cr4_mask
    &&& w[field::CR4_READ_SHADOW] == u.cr4_read_shadow
    &&& w[field::TSC_OFFSET] == u.tsc_offset
    &&& v.checked.controls.proc2 & 0x10_0000 != 0 ==> w[field::XSS_EXIT_BITMAP] == u.xss_exiting
}

/// Controls `c` use only VMCS fields that `write_fields` writes. It doesn't write the VMX-preemption
/// timer value (pin-based bit 6), the CR3-target values, or the PAUSE-loop exiting gap and window
/// (secondary bit 10), which no VMCS of hv's uses.
pub open spec fn fields_written(c: VmcsControls) -> bool {
    c.pin & 0x40 == 0 && c.cr3_target_count == 0 && c.proc2 & 0x400 == 0
}

impl Prepared<'_> {
    /// What an entry asks of what hv prepared for it, with VMRESUME if `launched` and VMLAUNCH
    /// otherwise (T4, T8):
    /// - the current VMCS holds the shadow (`holds`), whose controls use no field that hv doesn't
    ///   write (`fields_written`);
    /// - the shadow passes the VM-entry checks;
    /// - the entry is VMRESUME if the shadow is launched, and VMLAUNCH if it's clear;
    /// - the CPU's check, which the entry uses up, is of the root that the shadow's EPT pointer names.
    ///
    /// It's opaque, so that the switch of the soft registers hands it on without the terms of the
    /// writes and the checks.
    #[verifier::opaque]
    pub open spec fn ok(self, launched: bool) -> bool {
        &&& holds(self.writes.fields(), self.vmcs)
        &&& fields_written(self.vmcs.checked.controls)
        &&& vm_entry_checks_pass(self.caps, self.vmcs.checked, launched, launched)
        &&& launched == self.vmcs.launched
        &&& self.vmcs.checked.controls.eptp == ept_pointer(self.writes.check().root())
    }

    /// The VM entry that hv makes with this, VMRESUME if `launched` and VMLAUNCH otherwise: the
    /// checks read what the current VMCS holds.
    pub open spec fn entry(self, launched: bool) -> Entry {
        Entry {
            caps: self.caps,
            vmcs: decode(self.writes.fields()),
            launched: self.vmcs.launched,
            resume: launched,
        }
    }
}

/// T8's `entered` for hv: the VM entries that hv makes, which are those with what the step that
/// enters requires (`RegFile::enter_checked`, `Prepared::ok`).
pub open spec fn made(e: Entry) -> bool {
    exists|p: Prepared, launched: bool| #[trigger] p.ok(launched) && e == p.entry(launched)
}

/// VMCS shadow `new` keeps what an entry and an exit don't change of `old`: its controls, its host
/// state, and the fields beside them but the guest's RSP and IA32_SYSENTER_CS, which the exit saves.
pub open spec fn kept(old: Vmcs, new: Vmcs) -> bool {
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

/// The length of the instruction that exit `raw` reports, which hv takes only up to 15 bytes, an
/// instruction's longest (§30.2.5): 0 for a longer one.
pub open spec fn length(raw: Exit) -> u8 {
    if raw.instruction_length <= 15 {
        raw.instruction_length as u8
    } else {
        0
    }
}

/// hv-spec's exit report `m` (`exit::ExitInfo`) is one that exit `raw` reports: its basic exit
/// reason, the exit's information fields, and its instruction length up to 15 bytes (`length`).
/// `run` doesn't read the VM-exit instruction information, so `m` has any.
pub open spec fn reported(raw: Exit, m: model::ExitInfo) -> bool {
    &&& m.reason == (raw.reason & 0xffff) as nat
    &&& m.qualification == raw.qualification as nat
    &&& m.instruction_length == length(raw) as nat
    &&& m.interruption_info == raw.interruption_info as nat
    &&& m.interruption_error_code == raw.interruption_error_code as nat
    &&& m.idt_vectoring_info == raw.idt_vectoring_info as nat
    &&& m.idt_vectoring_error_code == raw.idt_vectoring_error_code as nat
    &&& m.guest_physical_address == raw.guest_physical as nat
    &&& m.guest_linear_address == raw.guest_linear as nat
}

/// hv-spec's exit report of exit `raw` (`reported`), with no VM-exit instruction information,
/// which `run` doesn't read.
pub open spec fn report(raw: Exit) -> model::ExitInfo {
    model::ExitInfo {
        reason: (raw.reason & 0xffff) as nat,
        qualification: raw.qualification as nat,
        instruction_length: length(raw) as nat,
        instruction_info: 0,
        interruption_info: raw.interruption_info as nat,
        interruption_error_code: raw.interruption_error_code as nat,
        idt_vectoring_info: raw.idt_vectoring_info as nat,
        idt_vectoring_error_code: raw.idt_vectoring_error_code as nat,
        guest_physical_address: raw.guest_physical as nat,
        guest_linear_address: raw.guest_linear as nat,
    }
}

/// What exit `raw` is, of the exits on which hv acts even where it gives them up: an NMI's, or a
/// machine check's, by its report (`Exit::described`).
pub open spec fn acted_on(raw: Exit) -> Option<GivenUp> {
    if virt::Exit::Nmi.described(report(raw)) {
        Some(GivenUp::Nmi)
    } else if (virt::Exit::MachineCheck { entry: false }).described(report(raw)) {
        Some(GivenUp::MachineCheck)
    } else {
        None
    }
}

/// A VMREAD of the field with encoding `f` gave a value whose low 32 bits are `x`: what hv keeps
/// of a field of 32 bits, whose value VMREAD zero-extends (SDM Vol. 3C §33.3).
pub open spec fn gave32(f: u32, x: u32) -> bool {
    exists|v: u64| #[trigger] vmx::gave(f, v) && v as u32 == x
}

/// A VMREAD of the field with encoding `f` gave a value whose low 16 bits are `x`, for a field of
/// 16 bits.
pub open spec fn gave16(f: u32, x: u16) -> bool {
    exists|v: u64| #[trigger] vmx::gave(f, v) && v as u16 == x
}

/// What a VMCS that holds `m`, by encoding, reports of its last VM exit (§30.2), as `run` reads it.
pub open spec fn exit_in(m: Map<u32, u64>) -> Exit {
    Exit {
        reason: m[field::EXIT_REASON] as u32,
        qualification: m[field::EXIT_QUALIFICATION],
        instruction_length: m[field::EXIT_INSTRUCTION_LENGTH] as u32,
        interruption_info: m[field::EXIT_INTERRUPTION_INFO] as u32,
        interruption_error_code: m[field::EXIT_INTERRUPTION_ERROR_CODE] as u32,
        idt_vectoring_info: m[field::IDT_VECTORING_INFO] as u32,
        idt_vectoring_error_code: m[field::IDT_VECTORING_ERROR_CODE] as u32,
        guest_physical: m[field::GUEST_PHYSICAL_ADDRESS],
        guest_linear: m[field::GUEST_LINEAR_ADDRESS],
    }
}

/// Exit `e` is what VMREADs of the VM-exit information fields gave (§30.2), each from its own.
pub open spec fn read(e: Exit) -> bool {
    &&& gave32(field::EXIT_REASON, e.reason)
    &&& vmx::gave(field::EXIT_QUALIFICATION, e.qualification)
    &&& gave32(field::EXIT_INSTRUCTION_LENGTH, e.instruction_length)
    &&& gave32(field::EXIT_INTERRUPTION_INFO, e.interruption_info)
    &&& gave32(field::EXIT_INTERRUPTION_ERROR_CODE, e.interruption_error_code)
    &&& gave32(field::IDT_VECTORING_INFO, e.idt_vectoring_info)
    &&& gave32(field::IDT_VECTORING_ERROR_CODE, e.idt_vectoring_error_code)
    &&& vmx::gave(field::GUEST_PHYSICAL_ADDRESS, e.guest_physical)
    &&& vmx::gave(field::GUEST_LINEAR_ADDRESS, e.guest_linear)
}

/// Guest segment register `s`, at index `index` in `field`'s order, is what VMREADs of its fields
/// gave.
pub open spec fn segment_read(index: u32, s: Segment) -> bool {
    &&& gave16((field::GUEST_ES_SELECTOR + 2 * index) as u32, s.selector)
    &&& vmx::gave((field::GUEST_ES_BASE + 2 * index) as u32, s.base)
    &&& gave32((field::GUEST_ES_LIMIT + 2 * index) as u32, s.limit)
    &&& gave32((field::GUEST_ES_ACCESS_RIGHTS + 2 * index) as u32, s.access_rights)
}

/// Shadow `v`'s guest state, but CR0, CR4, and interruptibility, is what VMREADs of the
/// guest-state fields that an exit saves (§30.3) gave, each from its own.
#[verifier::opaque]
pub open spec fn guest_read(v: Vmcs) -> bool {
    let g = v.checked.guest;
    let u = v.unchecked;
    &&& vmx::gave(field::GUEST_CR3, g.cr3)
    &&& vmx::gave(field::GUEST_DR7, g.dr7)
    &&& vmx::gave(field::GUEST_RSP, u.rsp)
    &&& vmx::gave(field::GUEST_RIP, g.rip)
    &&& vmx::gave(field::GUEST_RFLAGS, g.rflags)
    &&& segment_read(0, g.es)
    &&& segment_read(1, g.cs)
    &&& segment_read(2, g.ss)
    &&& segment_read(3, g.ds)
    &&& segment_read(4, g.fs)
    &&& segment_read(5, g.gs)
    &&& segment_read(6, g.ldtr)
    &&& segment_read(7, g.tr)
    &&& vmx::gave(field::GUEST_GDTR_BASE, g.gdtr_base)
    &&& gave32(field::GUEST_GDTR_LIMIT, g.gdtr_limit)
    &&& vmx::gave(field::GUEST_IDTR_BASE, g.idtr_base)
    &&& gave32(field::GUEST_IDTR_LIMIT, g.idtr_limit)
    &&& vmx::gave(field::GUEST_DEBUGCTL, g.debugctl)
    &&& gave32(field::GUEST_SYSENTER_CS, u.guest_sysenter_cs)
    &&& vmx::gave(field::GUEST_SYSENTER_ESP, g.sysenter_esp)
    &&& vmx::gave(field::GUEST_SYSENTER_EIP, g.sysenter_eip)
    &&& vmx::gave(field::GUEST_PAT, g.pat)
    &&& vmx::gave(field::GUEST_EFER, g.efer)
    &&& gave32(field::GUEST_ACTIVITY, g.activity)
    &&& vmx::gave(field::GUEST_PENDING_DEBUG, g.pending_debug)
    &&& vmx::gave(field::GUEST_PDPTE0, g.pdpte0)
    &&& vmx::gave(field::GUEST_PDPTE1, g.pdpte1)
    &&& vmx::gave(field::GUEST_PDPTE2, g.pdpte2)
    &&& vmx::gave(field::GUEST_PDPTE3, g.pdpte3)
}

/// Shadow `v`'s guest state is what `read_guest` read (`guest_read`), with CR0, CR4, and
/// interruptibility as VMREAD gave them.
pub open spec fn read_guest(v: Vmcs) -> bool {
    &&& guest_read(v)
    &&& vmx::gave(field::GUEST_CR0, v.checked.guest.cr0)
    &&& vmx::gave(field::GUEST_CR4, v.checked.guest.cr4)
    &&& gave32(field::GUEST_INTERRUPTIBILITY, v.checked.guest.interruptibility)
}

/// Shadow `v`'s guest state is what `run` reads back after exit `e`: what VMREAD gave
/// (`guest_read`), but for the bits of CR0 and CR4 that hv owns (`cr0_mask`, `cr4_mask`), which
/// `run` puts back, and blocking by NMI (interruptibility bit 3), which it drops exactly where the
/// exit cut an NMI's delivery short (`nmi_cut_short`).
#[verifier::opaque]
pub open spec fn read_back(v: Vmcs, e: Exit) -> bool {
    let g = v.checked.guest;
    let (m0, m4) = (v.unchecked.cr0_mask, v.unchecked.cr4_mask);
    &&& guest_read(v)
    &&& exists|x: u64| #[trigger] vmx::gave(field::GUEST_CR0, x) && g.cr0 & !m0 == x & !m0
    &&& exists|x: u64| #[trigger] vmx::gave(field::GUEST_CR4, x) && g.cr4 & !m4 == x & !m4
    &&& exists|x: u64| #[trigger]
        vmx::gave(field::GUEST_INTERRUPTIBILITY, x) && g.interruptibility == if nmi_cut_short(
            e.idt_vectoring_info,
        ) {
            x as u32 & !8u32
        } else {
            x as u32
        }
}

} // verus!
