// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The virtual machine control block (VMCB, APM Vol. 2 Appendix B): its control area, which holds
//! the intercept vectors and the controls that VMRUN reads and #VMEXIT writes (Table B-1), and its
//! state-save area (Table B-2), for guests without SEV-ES, whose state lives in a separate VMSA
//! instead. The state-save area holds both the guest state that VMRUN loads and #VMEXIT saves
//! (§15.5.1, §15.6) and the state that only VMLOAD loads and VMSAVE saves: FS, GS, TR, and LDTR
//! with their hidden state, KernelGsBase, STAR, LSTAR, CSTAR, SFMASK, and the SYSENTER MSRs
//! (§15.5.2).
//!
//! Each field has the width and meaning that the tables give it. A word that the tables divide
//! into bit fields stays whole here, and the models that read its bits name them. `Control` and
//! `Save` leave out the reserved bytes and the fields of features that the models leave out: the
//! AVIC's tables, SEV-ES's VMSA, page-modification logging, and the save area's
//! performance-counter, LBR-stack, IBS, and FRED state; in the control area, 058h's bits 40
//! (ALLOW_LARGER_RAP) and 41 (CLEAR_RAP), which `guest_asid` and `tlb_control` don't hold,
//! UPDATE_IRR (134h), ESMTP_TIMEOUT_CTL (148h), REQUESTED_IRR (150h), EXITINTDATA (170h),
//! EVENTINJDATA (178h), ALLOWED_PERF_CTL0 to 5 (180h to 1A8h), and ALLOWED_PERF_CTL_MASK (1C0h).
//! The models that use the VMCB require those features' enables to be 0, and `svm::vmrun` the
//! bytes that the structs leave out to be zero.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

verus! {

/// The control area, at offset 0 of the VMCB (Table B-1).
pub struct Control {
    /// 000h, intercept vector 0: bits 15:0 intercept reads of CR0 to CR15, and bits 31:16
    /// writes of them.
    pub intercept_cr: u32,
    /// 004h, vector 1: bits 15:0 intercept reads of DR0 to DR15, and bits 31:16 writes of them.
    pub intercept_dr: u32,
    /// 008h, vector 2: bit n intercepts exception vector n.
    pub intercept_exceptions: u32,
    /// 00Ch, vector 3: the intercepts of INTR, NMI, SMI, INIT, and VINTR, of CR0 writes that
    /// change bits other than TS and MP, of reads and writes of IDTR, GDTR, LDTR, and TR, of RDTSC
    /// to INVLPGA, of IN and OUT through the IOPM (bit 27), of RDMSR and WRMSR through the MSRPM
    /// (bit 28), of task switches, FERR freezes, and shutdown events.
    pub intercept_misc1: u32,
    /// 010h, vector 4: the intercepts of VMRUN (bit 0), VMMCALL, VMLOAD, VMSAVE, STGI, CLGI,
    /// SKINIT, RDTSCP, ICEBP, WBINVD and WBNOINVD, MONITOR, MWAIT, XSETBV, and RDPRU, and the
    /// traps of EFER, CR0, CR3, and CR4 writes.
    pub intercept_misc2: u32,
    /// 014h, vector 5: the intercepts of INVLPGB, INVPCID, MCOMMIT, TLBSYNC, bus locks, and HLT
    /// without a pending virtual interrupt.
    pub intercept_misc3: u32,
    /// 03Ch: the PAUSE filter threshold.
    pub pause_filter_threshold: u16,
    /// 03Eh: the PAUSE filter count.
    pub pause_filter_count: u16,
    /// 040h, IOPM_BASE_PA: the physical base address of the I/O permission map.
    pub iopm_base_pa: u64,
    /// 048h, MSRPM_BASE_PA: the physical base address of the MSR permission map.
    pub msrpm_base_pa: u64,
    /// 050h, TSC_OFFSET: what RDTSC and RDTSCP add to the TSC in the guest.
    pub tsc_offset: u64,
    /// 058h, bits 31:0: the guest's ASID.
    pub guest_asid: u32,
    /// 058h, bits 39:32, TLB_CONTROL: the TLB flush that VMRUN performs (§15.16.1).
    pub tlb_control: u8,
    /// 060h: the virtual interrupt's controls: V_TPR (bits 7:0, of which 7:4 are SBZ), V_IRQ (8),
    /// VGIF (9), V_NMI (11), V_NMI_MASK (12), V_INTR_PRIO (19:16), V_IGN_TPR (20),
    /// V_INTR_MASKING (24), VGIF_EN (25), V_NMI_ENABLE (26), the x2AVIC (30) and AVIC (31) enables,
    /// and V_INTR_VECTOR (39:32).
    pub virtual_interrupt: u64,
    /// 068h: INTERRUPT_SHADOW (bit 0), whether the guest is in an interrupt shadow, and
    /// GUEST_INTERRUPT_MASK (bit 1), RFLAGS.IF of an SEV-ES guest.
    pub interrupt_state: u64,
    /// 070h: EXITCODE, why the guest exited.
    pub exit_code: u64,
    /// 078h: EXITINFO1, information about the exit that depends on its code.
    pub exit_info1: u64,
    /// 080h: EXITINFO2, more such information.
    pub exit_info2: u64,
    /// 088h: EXITINTINFO, the event that the exit interrupted the delivery of, in EVENTINJ's
    /// format (§15.20).
    pub exit_int_info: u64,
    /// 090h: NP_ENABLE (bit 0), and the enables of SEV (1), SEV-ES (2), guest-mode execute traps
    /// (3), supervisor shadow-stack checks in nested page tables (4), virtual transparent
    /// encryption (5), read-only guest page tables (6), INVLPGB and TLBSYNC in the guest (7),
    /// guest alternate address translation (8), paging-write (9), verify paging-write (10), and
    /// page-modification logging (11).
    pub nested_control: u64,
    /// 098h, bits 51:0: the AVIC's APIC_BAR.
    pub avic_apic_bar: u64,
    /// 0A0h: the guest physical address of the GHCB.
    pub ghcb_gpa: u64,
    /// 0A8h, EVENTINJ: the event that VMRUN injects into the guest (§15.20).
    pub event_injection: u64,
    /// 0B0h, N_CR3: the nested page table's CR3, for nested paging.
    pub nested_cr3: u64,
    /// 0B8h: the enables of LBR virtualization (bit 0), VMSAVE and VMLOAD virtualization (1), IBS
    /// virtualization (2), and PMC virtualization (3).
    pub virtualization_extensions: u64,
    /// 0C0h, bits 31:0: the VMCB clean bits (§15.15.1).
    pub vmcb_clean: u32,
    /// 0C8h, nRIP: the next sequential instruction pointer, which #VMEXIT saves with NRIP save
    /// (§15.7.1).
    pub next_rip: u64,
    /// 0D0h, bits 7:0: the number of the guest's instruction bytes that the exit fetched, with
    /// decode assists (§15.8).
    pub bytes_fetched: u8,
    /// 0D0h, bits 127:8: those instruction bytes, 15 of them.
    pub guest_instruction_bytes: Seq<u8>,
}

/// A segment or descriptor-table register in the state-save area (§15.5.1, "Segment State in
/// the VMCB"): its selector; its attributes, the 12 bits that concatenate bits 55:52 and 47:40
/// of its descriptor as bits 11:8 and 7:0, with P = 0 for a null segment; and its limit and base,
/// both fully expanded.
pub struct Segment {
    pub selector: u16,
    pub attributes: u16,
    pub limit: u32,
    pub base: u64,
}

/// The state-save area, at offset 400h of the VMCB (Table B-2, with offsets relative to it).
pub struct Save {
    /// 000h to 090h: ES, CS, SS, DS, FS, GS, GDTR, LDTR, IDTR, and TR. The selectors and
    /// attributes of GDTR and IDTR are reserved, and only bits 15:0 of their limits are
    /// implemented, as only bits 31:0 of the bases of ES, CS, SS, and DS are.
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
    /// 0CBh: the CPL, which VMRUN forces to 0 for a guest in real mode and to 3 for one in
    /// virtual-8086 mode.
    pub cpl: u8,
    /// 0D0h: EFER.
    pub efer: u64,
    /// 148h: CR4.
    pub cr4: u64,
    /// 150h: CR3.
    pub cr3: u64,
    /// 158h: CR0.
    pub cr0: u64,
    /// 160h: DR7.
    pub dr7: u64,
    /// 168h: DR6.
    pub dr6: u64,
    /// 170h: RFLAGS.
    pub rflags: u64,
    /// 178h: RIP.
    pub rip: u64,
    /// 1D8h: RSP.
    pub rsp: u64,
    /// 1E0h: S_CET, the supervisor CET MSR.
    pub s_cet: u64,
    /// 1E8h: SSP, the shadow-stack pointer.
    pub ssp: u64,
    /// 1F0h: ISST_ADDR, the interrupt SSP table's address.
    pub isst_addr: u64,
    /// 1F8h: RAX.
    pub rax: u64,
    /// 200h: STAR.
    pub star: u64,
    /// 208h: LSTAR.
    pub lstar: u64,
    /// 210h: CSTAR.
    pub cstar: u64,
    /// 218h: SFMASK.
    pub sfmask: u64,
    /// 220h: KernelGsBase.
    pub kernel_gs_base: u64,
    /// 228h: SYSENTER_CS.
    pub sysenter_cs: u64,
    /// 230h: SYSENTER_ESP.
    pub sysenter_esp: u64,
    /// 238h: SYSENTER_EIP.
    pub sysenter_eip: u64,
    /// 240h: CR2.
    pub cr2: u64,
    /// 268h, G_PAT: the guest's PAT, which only nested paging uses.
    pub g_pat: u64,
    /// 270h, DBGCTL: the guest's DebugCtl, which only LBR virtualization uses.
    pub dbgctl: u64,
    /// 278h, BR_FROM: the guest's LastBranchFromIP, which only LBR virtualization uses.
    pub br_from: u64,
    /// 280h, BR_TO: the guest's LastBranchToIP, which only LBR virtualization uses.
    pub br_to: u64,
    /// 288h, LASTEXCPFROM: the guest's LastIntFromIP, which only LBR virtualization uses.
    pub last_excp_from: u64,
    /// 290h, LASTEXCPTO: the guest's LastIntToIP, which only LBR virtualization uses.
    pub last_excp_to: u64,
    /// 2E0h: the guest's SPEC_CTRL, with SPEC_CTRL virtualization (Fn8000_000A_EDX[20]).
    pub spec_ctrl: u64,
}

/// A VMCB: its control area and its state-save area.
pub struct Vmcb {
    pub control: Control,
    pub save: Save,
}

/// The attributes that the VMCB holds for a segment whose descriptor is `desc`: its bits 55:52
/// and 47:40, concatenated (§15.5.1).
pub open spec fn attributes_of(desc: u64) -> u16 {
    (bits(desc, 55, 52) << 8 | bits(desc, 47, 40)) as u16
}

/// The type of the segment with attributes `a`: bits 3:0, the descriptor's bits 43:40.
pub open spec fn attr_type(a: u16) -> u64 {
    bits(a as u64, 3, 0)
}

/// S, bit 4: a code or data segment, rather than a system segment.
pub open spec fn attr_s(a: u16) -> bool {
    bit(a as u64, 4)
}

/// DPL, bits 6:5.
pub open spec fn attr_dpl(a: u16) -> u64 {
    bits(a as u64, 6, 5)
}

/// P, bit 7: present; 0 for a null segment, where the segment register can be null: CS and TR are
/// never null, so the processor ignores their P after #VMEXIT (§15.5.1).
pub open spec fn attr_p(a: u16) -> bool {
    bit(a as u64, 7)
}

/// AVL, bit 8.
pub open spec fn attr_avl(a: u16) -> bool {
    bit(a as u64, 8)
}

/// L, bit 9: a 64-bit code segment.
pub open spec fn attr_l(a: u16) -> bool {
    bit(a as u64, 9)
}

/// D/B, bit 10: the default operand size, or the stack's size.
pub open spec fn attr_db(a: u16) -> bool {
    bit(a as u64, 10)
}

/// G, bit 11: granularity.
pub open spec fn attr_g(a: u16) -> bool {
    bit(a as u64, 11)
}

} // verus!
