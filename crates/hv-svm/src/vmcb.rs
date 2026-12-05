// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The virtual machine control block (VMCB; §15.5 and Appendix B): the 4 KiB page that VMRUN takes,
//! with the control area at offset 000h (Table B-1) and the guest's state save area at offset 400h
//! (Table B-2).
//!
//! The layout is the hardware's, field for field: `tests/vmcb_offsets.rs` checks each field's
//! offset and width against Appendix B. hv-hwspec's `svm::vmcb` states what the fields mean, and
//! `spec` views a page as that model's VMCB, under the same names. The areas that hv doesn't use
//! are reserved here, AVIC's, SEV's, and the performance counters' among them: hv keeps them 0
//! (`spec::reserved_clear`), which leaves those features off. Each reserved area is named after
//! its offset in its table.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// A VMCB: one page, 4 KiB-aligned, as VMRUN requires (§15.5.1).
#[repr(C, align(4096))]
pub struct Vmcb {
    pub control: Control,
    pub save: Save,
    pub reserved_6e8: [u8; 0x918],
}

/// The control area (Table B-1): what the guest's run intercepts and enables, what VMRUN injects,
/// and what #VMEXIT reports. It's `Copy`, as the state-save area is, so that the entry checks can
/// check a copy with what each entry writes (`block::entry`).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Control {
    /// The intercepts of reads (bits 15:0) and writes (bits 31:16) of CR0 to CR15.
    pub intercept_cr: u32,
    /// The intercepts of reads (bits 15:0) and writes (bits 31:16) of DR0 to DR15.
    pub intercept_dr: u32,
    /// The intercepts of exceptions, by vector.
    pub intercept_exceptions: u32,
    /// The intercepts at 00Ch (INTR to shutdown), 010h (VMRUN to the CR write traps), and 014h
    /// (INVLPGB to TLBSYNC).
    pub intercept_misc1: u32,
    pub intercept_misc2: u32,
    pub intercept_misc3: u32,
    pub reserved_018: [u8; 0x24],
    /// PAUSE filtering's threshold and count.
    pub pause_filter_threshold: u16,
    pub pause_filter_count: u16,
    /// The physical addresses of the I/O permission map and the MSR permission map.
    pub iopm_base_pa: u64,
    pub msrpm_base_pa: u64,
    /// What the guest's reads of the TSC add to it.
    pub tsc_offset: u64,
    /// The guest's ASID, and what VMRUN flushes from the TLB (TLB_CONTROL, Table 15-9).
    pub guest_asid: u32,
    pub tlb_control: u8,
    pub reserved_05d: [u8; 3],
    /// The virtual interrupt controls: V_TPR, V_IRQ, V_INTR_PRIO, V_IGN_TPR, V_INTR_MASKING, and
    /// V_INTR_VECTOR among them.
    pub virtual_interrupt: u64,
    /// The guest's interrupt shadow (bit 0), and, for SEV-ES guests alone, a copy of its RFLAGS.IF
    /// (GUEST_INTERRUPT_MASK, bit 1). hv runs no SEV-ES guest, so its guests' IF is the save area's
    /// RFLAGS.IF.
    pub interrupt_state: u64,
    /// What #VMEXIT reports: the exit code, EXITINFO1, EXITINFO2, and the event whose delivery the
    /// exit interrupted (EXITINTINFO).
    pub exit_code: u64,
    pub exit_info1: u64,
    pub exit_info2: u64,
    pub exit_int_info: u64,
    /// Nested paging's enable (bit 0), and the SEV enables.
    pub nested_control: u64,
    pub avic_apic_bar: u64,
    pub ghcb_gpa: u64,
    /// The event that VMRUN injects (EVENTINJ).
    pub event_injection: u64,
    /// The nested page tables' root (nCR3).
    pub nested_cr3: u64,
    /// LBR virtualization (bit 0), and VMSAVE and VMLOAD virtualization (bit 1).
    pub virtualization_extensions: u64,
    /// The VMCB clean bits: which fields VMRUN may take from its cache.
    pub vmcb_clean: u32,
    pub reserved_0c4: [u8; 4],
    /// The next instruction's RIP, which #VMEXIT saves with NRIPS.
    pub next_rip: u64,
    /// The number of the guest's instruction bytes that #VMEXIT saves with decode assists, and
    /// the bytes.
    pub bytes_fetched: u8,
    pub guest_instruction_bytes: [u8; 15],
    pub reserved_0e0: [u8; 0x320],
}

/// A segment register in the state save area: its selector, its attributes, which pack the
/// descriptor's bits 47:40 and 55:52 into bits 7:0 and 11:8, its limit, and its base.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Segment {
    pub selector: u16,
    pub attributes: u16,
    pub limit: u32,
    pub base: u64,
}

/// The state save area (Table B-2): the guest state that VMRUN loads and #VMEXIT saves, including
/// what only VMLOAD and VMSAVE switch (FS, GS, TR, and LDTR's hidden state, KernelGSBase, the
/// STAR family, and the SYSENTER MSRs). Offsets in its table are from the area's start, 400h.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Save {
    pub es: Segment,
    pub cs: Segment,
    pub ss: Segment,
    pub ds: Segment,
    pub fs: Segment,
    pub gs: Segment,
    pub gdtr: Segment,
    pub ldtr: Segment,
    pub idtr: Segment,
    pub tr: Segment,
    pub reserved_0a0: [u8; 0x2b],
    pub cpl: u8,
    pub reserved_0cc: [u8; 4],
    pub efer: u64,
    pub reserved_0d8: [u8; 0x70],
    pub cr4: u64,
    pub cr3: u64,
    pub cr0: u64,
    pub dr7: u64,
    pub dr6: u64,
    pub rflags: u64,
    pub rip: u64,
    pub reserved_180: [u8; 0x58],
    pub rsp: u64,
    /// The supervisor shadow stack's controls (S_CET), its pointer (SSP), and the interrupt SSP
    /// table's address (ISST_ADDR).
    pub s_cet: u64,
    pub ssp: u64,
    pub isst_addr: u64,
    pub rax: u64,
    pub star: u64,
    pub lstar: u64,
    pub cstar: u64,
    pub sfmask: u64,
    pub kernel_gs_base: u64,
    pub sysenter_cs: u64,
    pub sysenter_esp: u64,
    pub sysenter_eip: u64,
    pub cr2: u64,
    pub reserved_248: [u8; 0x20],
    /// The guest's PAT under nested paging (G_PAT), and its debug control and last-branch records,
    /// which LBR virtualization switches.
    pub g_pat: u64,
    pub dbgctl: u64,
    pub br_from: u64,
    pub br_to: u64,
    pub last_excp_from: u64,
    pub last_excp_to: u64,
    pub reserved_298: [u8; 0x48],
    /// The guest's IA32_SPEC_CTRL, which VMRUN and #VMEXIT switch where the processor
    /// virtualizes it.
    pub spec_ctrl: u64,
}

} // verus!
