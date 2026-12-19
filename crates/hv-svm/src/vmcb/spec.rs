// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a VMCB page holds, as hv-hwspec's model of the VMCB states it (`hv_hwspec::svm::vmcb`):
//! each field that the page names, under the model's name, and whether the bytes that it doesn't
//! name are 0, as the models that read a VMCB assume (docs/architecture/svm-control-blocks.md,
//! "Control blocks").

use hv_hwspec::svm::vmcb as model;
use vstd::prelude::*;

use super::*;

verus! {

impl View for Segment {
    type V = model::Segment;

    open spec fn view(&self) -> model::Segment {
        model::Segment {
            selector: self.selector,
            attributes: self.attributes,
            limit: self.limit,
            base: self.base,
        }
    }
}

impl View for Control {
    type V = model::Control;

    open spec fn view(&self) -> model::Control {
        model::Control {
            intercept_cr: self.intercept_cr,
            intercept_dr: self.intercept_dr,
            intercept_exceptions: self.intercept_exceptions,
            intercept_misc1: self.intercept_misc1,
            intercept_misc2: self.intercept_misc2,
            intercept_misc3: self.intercept_misc3,
            pause_filter_threshold: self.pause_filter_threshold,
            pause_filter_count: self.pause_filter_count,
            iopm_base_pa: self.iopm_base_pa,
            msrpm_base_pa: self.msrpm_base_pa,
            tsc_offset: self.tsc_offset,
            guest_asid: self.guest_asid,
            tlb_control: self.tlb_control,
            virtual_interrupt: self.virtual_interrupt,
            interrupt_state: self.interrupt_state,
            exit_code: self.exit_code,
            exit_info1: self.exit_info1,
            exit_info2: self.exit_info2,
            exit_int_info: self.exit_int_info,
            nested_control: self.nested_control,
            avic_apic_bar: self.avic_apic_bar,
            ghcb_gpa: self.ghcb_gpa,
            event_injection: self.event_injection,
            nested_cr3: self.nested_cr3,
            virtualization_extensions: self.virtualization_extensions,
            vmcb_clean: self.vmcb_clean,
            next_rip: self.next_rip,
            bytes_fetched: self.bytes_fetched,
            guest_instruction_bytes: self.guest_instruction_bytes@,
        }
    }
}

impl View for Save {
    type V = model::Save;

    open spec fn view(&self) -> model::Save {
        model::Save {
            es: self.es@,
            cs: self.cs@,
            ss: self.ss@,
            ds: self.ds@,
            fs: self.fs@,
            gs: self.gs@,
            gdtr: self.gdtr@,
            ldtr: self.ldtr@,
            idtr: self.idtr@,
            tr: self.tr@,
            cpl: self.cpl,
            efer: self.efer,
            cr4: self.cr4,
            cr3: self.cr3,
            cr0: self.cr0,
            dr7: self.dr7,
            dr6: self.dr6,
            rflags: self.rflags,
            rip: self.rip,
            rsp: self.rsp,
            s_cet: self.s_cet,
            ssp: self.ssp,
            isst_addr: self.isst_addr,
            rax: self.rax,
            star: self.star,
            lstar: self.lstar,
            cstar: self.cstar,
            sfmask: self.sfmask,
            kernel_gs_base: self.kernel_gs_base,
            sysenter_cs: self.sysenter_cs,
            sysenter_esp: self.sysenter_esp,
            sysenter_eip: self.sysenter_eip,
            cr2: self.cr2,
            g_pat: self.g_pat,
            dbgctl: self.dbgctl,
            br_from: self.br_from,
            br_to: self.br_to,
            last_excp_from: self.last_excp_from,
            last_excp_to: self.last_excp_to,
            spec_ctrl: self.spec_ctrl,
        }
    }
}

impl View for Vmcb {
    type V = model::Vmcb;

    open spec fn view(&self) -> model::Vmcb {
        model::Vmcb { control: self.control@, save: self.save@ }
    }
}

/// Every byte of `bytes` is 0.
pub open spec fn zero(bytes: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < bytes.len() ==> bytes[i] == 0
}

/// The bytes of VMCB `v` that it doesn't name are 0: the reserved areas of the control area and
/// of the state-save area, and the rest of the page after the state-save area. hv keeps them 0,
/// which leaves the features whose fields they hold off.
pub open spec fn reserved_clear(v: &Vmcb) -> bool {
    &&& zero(v.control.reserved_018@)
    &&& zero(v.control.reserved_05d@)
    &&& zero(v.control.reserved_0c4@)
    &&& zero(v.control.reserved_0e0@)
    &&& zero(v.save.reserved_0a0@)
    &&& zero(v.save.reserved_0cc@)
    &&& zero(v.save.reserved_0d8@)
    &&& zero(v.save.reserved_180@)
    &&& zero(v.save.reserved_248@)
    &&& zero(v.save.reserved_298@)
    &&& zero(v.reserved_6e8@)
}

} // verus!
