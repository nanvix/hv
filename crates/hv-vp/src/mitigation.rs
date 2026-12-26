// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The speculation mitigations that hv applies on every partition change, chosen from what each
//! CPU enumerates (docs/architecture/partitions-and-world-switch.md, "Speculation mitigations").
//! Hybrid CPUs enumerate differently by core type (RFDS affects only the Alder Lake E-cores), so
//! each CPU chooses its own from its own CPUID and IA32_ARCH_CAPABILITIES. Intel enumerates IBPB
//! and IA32_SPEC_CTRL's controls in CPUID leaf 7, and AMD in leaf 80000008H, so hv reads both.
//! AMD's vulnerabilities go by the CPU's family, as AMD's bulletins list them, and leaves
//! 80000008H and 80000021H enumerate the CPUs that one doesn't affect.
//!
//! When each applies:
//! - IBPB, on every partition change: before hv enters a child after the root, and before it
//!   enters the root after a child, since the root runs as a guest too, and enhanced IBRS doesn't
//!   separate one guest from another.
//! - The L1D flush, right before every entry into a child, on Intel CPUs that L1TF affects.
//! - VERW, as the last instruction before every entry into a child, on Intel CPUs whose buffers
//!   or register files can leak to it (MDS, TAA, MMIO stale data, RFDS), when VERW clears them,
//!   and on AMD CPUs that TSA affects, where it clears what TSA reads if the microcode has the fix.
//! - The RSB fill, after every exit from a child, before hv's first return.
//! - BHI, which affects only Intel CPUs: with BHI_DIS_S in hv's IA32_SPEC_CTRL where every CPU
//!   has it, or else a clear of the branch history after every exit from a child.
//! - IBRS, in hv's IA32_SPEC_CTRL where every CPU can hold it: Intel's enhanced IBRS, or AMD's
//!   IBRS, which hv's write of the value after every exit arms. A guest's branch training then
//!   can't steer hv's indirect branches. On AMD's CPUs, it stays where Automatic IBRS protects hv
//!   too, so that a CPU without Automatic IBRS that comes online later is protected as well.
//! - Automatic IBRS, in EFER on the AMD CPUs that have it, for the same reason.
//! - IBPB after every exit from a child, before hv's first return, on AMD CPUs that Branch Type
//!   Confusion (AMD's Retbleed) affects, or SRSO where BP_CFG can't reduce speculation instead,
//!   since the CPU lacks the control or the bit didn't read back set: hv can't use the return
//!   thunks that Linux's safe RET is built on.
//! - BP_CFG's BpSpecReduce, set once on the AMD CPUs that SRSO affects and that have it.
//! - On AMD's CPUs, as each starts: DE_CFG's LFENCE_SERIALIZE where LFENCE isn't always
//!   dispatch-serializing, since every fence of hv's relies on it; on Zen 1, FP_CFG's fix against
//!   FPDSS; on Zen 2, DE_CFG's fix against Zenbleed, DE_CFG2's SUPPRESS_NOBR_PRED, and BP_CFG's fix
//!   that keeps the op cache's resources apart; and on Zen 4, BP_CFG's workaround for erratum 1485,
//!   which the root can't set under hv's MSR policy. Under a hypervisor, which CPUID.1:ECX says,
//!   Zen 2's and Zen 4's bits are the outer hypervisor's, as Linux leaves them.
//! - An innocuous division right before every entry into a child, on Zen 1, against DIV0.
//!
//! hv's IA32_SPEC_CTRL is one value on every CPU (`SpecCtrl`), so that its NMI handler, which
//! runs with it, can restore it on any CPU. A guest's value moves with its VP, which a child's
//! does between CPUs, so only the CPUs that enumerate the boot CPU's controls of the MSR run
//! children (`Enumerated::same_controls`), and the boot CPU's other facts about speculation that a
//! child's CPUID offers (`Enumerated::offered_facts`). Nor do the AMD CPUs below
//! v0's floor, Zen 2, whose only control of speculative store bypass is outside the MSR
//! (`Enumerated::below_floor`): the root still runs there (`Enumerated::runs_children`).
//!
//! Some mitigations need what only the CPU's microcode gives, such as IBPB, or VERW that clears
//! the buffers. `Enumerated::gaps` finds what each CPU lacks. hv refuses to start where one is known
//! to lack a fix that it needs, unless hv.toml's development-only override lets it, and warns of
//! each other gap (`refusal`): where a CPU doesn't say whether it has the fix, hv's isolation
//! against these side channels assumes current microcode.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod refusal;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
pub(crate) mod tests;

verus! {

/// CPUID.(EAX=7,ECX=0):EDX's MD_CLEAR: VERW clears the CPU's buffers.
pub const MD_CLEAR: u32 = 1 << 10;

/// CPUID.(EAX=7,ECX=0):EDX's IBRS_IBPB: IA32_PRED_CMD has IBPB, and IA32_SPEC_CTRL has IBRS.
pub const IBRS_IBPB: u32 = 1 << 26;

/// CPUID.(EAX=7,ECX=0):EDX's STIBP: IA32_SPEC_CTRL has STIBP.
pub const STIBP: u32 = 1 << 27;

/// CPUID.(EAX=7,ECX=0):EDX's SSBD: IA32_SPEC_CTRL has SSBD.
pub const SSBD: u32 = 1 << 31;

/// CPUID.(EAX=7,ECX=0):EDX's bits of which any one enumerates IA32_SPEC_CTRL: IBRS_IBPB, STIBP, and
/// SSBD.
pub const SPEC_CTRL_MSR: u32 = IBRS_IBPB | STIBP | SSBD;

/// CPUID.(EAX=7,ECX=0):EDX's L1D_FLUSH: IA32_FLUSH_CMD has L1D_FLUSH.
pub const L1D_FLUSH: u32 = 1 << 28;

/// CPUID.(EAX=7,ECX=0):EDX's ARCH_CAPABILITIES: IA32_ARCH_CAPABILITIES exists.
pub const ARCH_CAPABILITIES: u32 = 1 << 29;

/// CPUID.(EAX=7,ECX=2):EDX's BHI_CTRL: IA32_SPEC_CTRL has BHI_DIS_S.
pub const BHI_CTRL: u32 = 1 << 4;

/// CPUID.(EAX=7,ECX=2):EDX's bits that enumerate controls of IA32_SPEC_CTRL: PSFD, IPRED_CTRL,
/// RRSBA_CTRL, DDPD_U, and BHI_CTRL.
pub const SPEC_CTRL_CONTROLS: u32 = 0x1f;

/// CPUID.(EAX=7,ECX=2):EDX's MCDT_NO: MXCSR Configuration Dependent Timing doesn't affect the CPU,
/// so no instruction's timing depends on MXCSR's configuration.
pub const MCDT_NO: u32 = 1 << 5;

/// CPUID.1:ECX's AVX.
pub const AVX: u32 = 1 << 28;

/// CPUID.1:ECX's bit 31, which processors leave clear and hypervisors set: the CPU runs under a
/// hypervisor.
pub const HYPERVISOR: u32 = 1 << 31;

/// AMD's CPUID.80000008H:EBX IBPB: IA32_PRED_CMD has IBPB.
pub const AMD_IBPB: u32 = 1 << 12;

/// AMD's CPUID.80000008H:EBX IBRS: IA32_SPEC_CTRL has IBRS.
pub const AMD_IBRS: u32 = 1 << 14;

/// AMD's CPUID.80000008H:EBX STIBP: IA32_SPEC_CTRL has STIBP.
pub const AMD_STIBP: u32 = 1 << 15;

/// AMD's CPUID.80000008H:EBX SSBD: IA32_SPEC_CTRL has SSBD.
pub const AMD_SSBD: u32 = 1 << 24;

/// AMD's CPUID.80000008H:EBX PSFD: IA32_SPEC_CTRL has PSFD.
pub const AMD_PSFD: u32 = 1 << 28;

/// AMD's CPUID.80000008H:EBX bits of which any one enumerates IA32_SPEC_CTRL: IBRS, STIBP, and
/// SSBD.
pub const AMD_SPEC_CTRL_MSR: u32 = AMD_IBRS | AMD_STIBP | AMD_SSBD;

/// AMD's CPUID.80000008H:EBX bits that enumerate controls of IA32_SPEC_CTRL: IBRS, STIBP, SSBD, and
/// PSFD.
pub const AMD_SPEC_CTRL_CONTROLS: u32 = AMD_SPEC_CTRL_MSR | AMD_PSFD;

/// AMD's CPUID.80000008H:EBX BTC_NO: Branch Type Confusion, AMD's Retbleed, doesn't affect the
/// CPU.
pub const AMD_BTC_NO: u32 = 1 << 29;

/// AMD's CPUID.80000008H:EBX IBPB_RET: IBPB clears the return address predictor too.
pub const AMD_IBPB_RET: u32 = 1 << 30;

/// AMD's CPUID.80000008H:EBX bits that a child's CPUID offers about speculation beside the
/// controls of IA32_SPEC_CTRL (hv-abi's `LEAF_8000_0008_OFFERED`): IBPB (bit 12), which hv runs for
/// a child's IA32_PRED_CMD; the hints of IBRS's and STIBP's always-on modes, of IBRS's preference,
/// and of its same-mode protection (bits 16 to 19); and SSB_NO (26), BTC_NO (29), and IBPB_RET
/// (30), which the child relies on to skip mitigations. A child's VP moves between CPUs, so only the
/// CPUs that enumerate the boot CPU's run children (`Enumerated::runs_children`).
pub const AMD_OFFERED_SPECULATION: u32 = 0x640f_1000;

/// AMD's CPUID.80000021H:EAX AutomaticIBRS: with EFER.AIBRSE set, a guest's branch training can't
/// steer hv, without IBRS in IA32_SPEC_CTRL.
pub const AMD_AUTO_IBRS: u32 = 1 << 8;

/// AMD's CPUID.80000021H:EAX LFenceAlwaysSerializing: LFENCE is dispatch-serializing without
/// DE_CFG's LFENCE_SERIALIZE.
pub const AMD_LFENCE_SERIALIZING: u32 = 1 << 2;

/// AMD's CPUID.80000021H:EAX VERW_CLEAR: VERW clears what TSA reads. Family 19h never sets it, even
/// where the microcode has AMD's fix.
pub const AMD_VERW_CLEAR: u32 = 1 << 5;

/// AMD's CPUID.80000021H:EAX ERAPS: return addresses that CALLs push in host mode aren't used in
/// guest mode, and the other way round. hv-hwspec's model of the predictor (`svm::predict`)
/// credits the RSB fill with no clear there, since the predictor may hold more than the 32 return
/// addresses that the fill pushes.
pub const AMD_ERAPS: u32 = 1 << 24;

/// AMD's CPUID.80000021H:EAX IBPB_BRTYPE: IBPB drops the predicted types of branches too, which
/// IBPB needs against SRSO, after a child's exits and across partitions.
pub const AMD_IBPB_BRTYPE: u32 = 1 << 28;

/// AMD's CPUID.80000021H:EAX SRSO_NO: SRSO doesn't affect the CPU.
pub const AMD_SRSO_NO: u32 = 1 << 29;

/// AMD's CPUID.80000021H:EAX SRSO_MSR_FIX: BP_CFG's BpSpecReduce mitigates SRSO between guests
/// and hv.
pub const AMD_SRSO_MSR_FIX: u32 = 1 << 31;

/// AMD's CPUID.80000021H:ECX TSA_SQ_NO and TSA_L1_NO: neither of TSA's first two variants, which
/// are the only ones that affect family 19h, affects the CPU.
pub const AMD_TSA_SQ_L1_NO: u32 = (1 << 1) | (1 << 2);

/// AMD's CPUID.80000021H:ECX TSA_SQ_NO, TSA_L1_NO, and TSA_FILL_NO: no variant of TSA affects the
/// CPU. Family 19h, which TSA_FILL doesn't affect, never sets TSA_FILL_NO.
pub const AMD_TSA_NO: u32 = AMD_TSA_SQ_L1_NO | (1 << 7);

/// IA32_ARCH_CAPABILITIES's RDCL_NO: L1TF doesn't affect the CPU.
pub const RDCL_NO: u64 = 1 << 0;

/// IA32_ARCH_CAPABILITIES's IBRS_ALL: the CPU has enhanced IBRS.
pub const IBRS_ALL: u64 = 1 << 1;

/// IA32_ARCH_CAPABILITIES's SKIP_L1DFL_VMENTRY: a VMM needn't flush L1D before VM entries.
pub const SKIP_L1DFL_VMENTRY: u64 = 1 << 3;

/// IA32_ARCH_CAPABILITIES's MDS_NO.
pub const MDS_NO: u64 = 1 << 5;

/// IA32_ARCH_CAPABILITIES's TAA_NO.
pub const TAA_NO: u64 = 1 << 8;

/// IA32_ARCH_CAPABILITIES's SBDR_SSDP_NO, FBSDP_NO, and PSDP_NO: MMIO stale data doesn't affect
/// the CPU when all three are set.
pub const MMIO_NO: u64 = (1 << 13) | (1 << 14) | (1 << 15);

/// IA32_ARCH_CAPABILITIES's FB_CLEAR: VERW clears the fill buffers too.
pub const FB_CLEAR: u64 = 1 << 17;

/// IA32_ARCH_CAPABILITIES's BHI_NO.
pub const BHI_NO: u64 = 1 << 20;

/// IA32_ARCH_CAPABILITIES's GDS_CTRL: the microcode has the fix against Gather Data Sampling.
pub const GDS_CTRL: u64 = 1 << 25;

/// IA32_ARCH_CAPABILITIES's GDS_NO.
pub const GDS_NO: u64 = 1 << 26;

/// IA32_ARCH_CAPABILITIES's RFDS_NO.
pub const RFDS_NO: u64 = 1 << 27;

/// IA32_ARCH_CAPABILITIES's RFDS_CLEAR: VERW clears the register files too.
pub const RFDS_CLEAR: u64 = 1 << 28;

/// IA32_SPEC_CTRL's IBRS: with Intel's enhanced IBRS, or AMD's IBRS written after a guest ran, a
/// guest's branch training can't steer hv.
pub const SPEC_CTRL_IBRS: u64 = 1 << 0;

/// IA32_SPEC_CTRL's BHI_DIS_S: hv's branches ignore the branch history that a guest left.
pub const SPEC_CTRL_BHI_DIS_S: u64 = 1 << 10;

/// CPUID.(EAX=7,ECX=2):EDX's PSFD: IA32_SPEC_CTRL has PSFD.
pub const PSFD: u32 = 1 << 0;

/// CPUID.(EAX=7,ECX=2):EDX's IPRED_CTRL: IA32_SPEC_CTRL has IPRED_DIS_U and IPRED_DIS_S.
pub const IPRED_CTRL: u32 = 1 << 1;

/// CPUID.(EAX=7,ECX=2):EDX's RRSBA_CTRL: IA32_SPEC_CTRL has RRSBA_DIS_U and RRSBA_DIS_S.
pub const RRSBA_CTRL: u32 = 1 << 2;

/// CPUID.(EAX=7,ECX=2):EDX's DDPD_U: IA32_SPEC_CTRL has DDPD_U.
pub const DDPD_U: u32 = 1 << 3;

/// IA32_SPEC_CTRL's STIBP (bit 1).
pub const SPEC_CTRL_STIBP: u64 = 1 << 1;

/// IA32_SPEC_CTRL's SSBD (bit 2).
pub const SPEC_CTRL_SSBD: u64 = 1 << 2;

/// IA32_SPEC_CTRL's IPRED_DIS_U and IPRED_DIS_S (bits 3 and 4).
pub const SPEC_CTRL_IPRED: u64 = 0x18;

/// IA32_SPEC_CTRL's RRSBA_DIS_U and RRSBA_DIS_S (bits 5 and 6).
pub const SPEC_CTRL_RRSBA: u64 = 0x60;

/// IA32_SPEC_CTRL's PSFD (bit 7).
pub const SPEC_CTRL_PSFD: u64 = 1 << 7;

/// IA32_SPEC_CTRL's DDPD_U (bit 8).
pub const SPEC_CTRL_DDPD_U: u64 = 1 << 8;

/// What a CPU enumerates for its mitigations: CPUID.0's vendor, in EBX, EDX, and ECX;
/// CPUID.1:EAX, whose family AMD's vulnerabilities go by, and whose model Intel's Gather Data
/// Sampling does, and CPUID.1:ECX, which says whether the CPU has AVX, and whether it runs under a
/// hypervisor; CPUID.(EAX=7,ECX=0):EDX, CPUID.(EAX=7,ECX=2):EDX, and IA32_ARCH_CAPABILITIES, which
/// reads as 0 where it doesn't exist, as Intel does; and CPUID.80000008H:EBX, where AMD enumerates
/// IBPB and IA32_SPEC_CTRL's controls instead, and CPUID.80000021H's EAX and ECX, which read as 0
/// where the leaves don't exist. `sbpb` is what a probe found instead: whether IA32_PRED_CMD took
/// SBPB, where hv probes it (`probes_sbpb`).
/// `bp_spec_reduce_set` is another: whether BP_CFG's BpSpecReduce reads back set where hv set it,
/// since an outer hypervisor may drop the write; `auto_ibrs_set` whether EFER's AIBRSE does; and
/// `lfence_set` whether DE_CFG's LFENCE_SERIALIZE does.
/// hv's glue sets every field from the CPU, and the tools that predict hv's decisions, such as the
/// bare-metal probe, name every field too. There's no `Default`, so that a field added here stops
/// their builds until they read it, where a prediction would otherwise take it for 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Enumerated {
    pub vendor: [u32; 3],
    pub leaf1_eax: u32,
    pub leaf1_ecx: u32,
    pub leaf7_edx: u32,
    pub leaf7_2_edx: u32,
    pub arch_capabilities: u64,
    pub leaf8000_0008_ebx: u32,
    pub leaf8000_0021_eax: u32,
    pub leaf8000_0021_ecx: u32,
    pub sbpb: bool,
    pub bp_spec_reduce_set: bool,
    pub auto_ibrs_set: bool,
    pub lfence_set: bool,
}

/// What a CPU lacks against the vulnerabilities that affect it, which hv can't make up for, since
/// the CPU, or its microcode, doesn't have what the mitigation needs. hv refuses to start on a CPU
/// that's known to have one of these gaps, or warns of each (`refusal`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gaps {
    /// Nothing keeps a guest's branch training from steering hv's indirect branches: hv's
    /// IA32_SPEC_CTRL holds no IBRS, and on AMD's CPUs, the CPU lacks Automatic IBRS too, or its
    /// enable, EFER's AIBRSE, didn't read back set (`Enumerated::auto_ibrs_set`).
    pub branch_target: bool,
    /// The CPU lacks IBPB, which every partition change takes. On AMD's CPUs, that's the IBPB that
    /// leaf 80000008H enumerates, the one that hv-hwspec's model credits: where only Intel's leaf 7
    /// announces one, as a nested hypervisor's CPUID may, hv issues none (`choose`).
    pub ibpb: bool,
    /// SRSO affects the CPU, and its IBPB doesn't drop the predicted types of branches
    /// (`Enumerated::ibpb_brtype`): it enumerates no IBPB_BRTYPE, isn't one of the family 17h
    /// models whose IBPB AMD lists as doing so, and isn't of family 19h with SBPB, whose microcode
    /// makes IBPB do it too. A child's branch training may then outlive the IBPB of a partition
    /// change, into the next partition, which BpSpecReduce doesn't guard, since it keeps only hv
    /// apart; and, without BpSpecReduce, the IBPB after the child's exits, into hv.
    pub ibpb_brtype: bool,
    /// The AMD CPU has ERAPS, under which the RSB fill doesn't clear the return address predictor,
    /// and its IBPB doesn't clear it either: it doesn't enumerate IBPB_RET. A child's return
    /// addresses may then outlive the IBPB of a partition change, into the next partition; and
    /// where SRSO affects the CPU and hv takes IBPB after the child's exits against it, those that
    /// the child's training made the CPU push before that IBPB may reach hv's returns.
    pub ibpb_ret: bool,
    /// TSA affects the CPU, whose VERW doesn't clear what TSA reads: it doesn't enumerate
    /// VERW_CLEAR, outside family 19h, which never does.
    pub tsa: bool,
    /// TSA affects the CPU, of family 19h, which never says whether its microcode has AMD's fix.
    pub tsa_unknown: bool,
    /// LFENCE isn't dispatch-serializing on the AMD CPU: it doesn't say that LFENCE always is
    /// (CPUID Fn8000_0021_EAX[2]), and DE_CFG's LFENCE_SERIALIZE didn't read back set
    /// (`Enumerated::lfence_set`), as an outer hypervisor may drop the write. hv's fences then
    /// don't stop speculation past the trampoline's conditional steps.
    pub lfence: bool,
    /// L1TF affects the Intel CPU, which lacks L1D_FLUSH.
    pub l1tf: bool,
    /// MDS or TAA affects the Intel CPU, whose VERW doesn't clear its buffers: it lacks MD_CLEAR.
    pub mds: bool,
    /// MMIO stale data affects the Intel CPU, whose VERW doesn't clear its fill buffers: it lacks
    /// FB_CLEAR, and isn't one where MD_CLEAR with L1D_FLUSH implies it, which MDS affects.
    pub mmio: bool,
    /// The Intel CPU doesn't say that RFDS spares it (RFDS_NO), and its VERW doesn't clear the
    /// register files (RFDS_CLEAR). RFDS affects only some Atom cores, which hv can't tell apart.
    pub rfds: bool,
    /// Gather Data Sampling affects the Intel CPU, whose microcode doesn't have the fix (GDS_CTRL),
    /// which is on unless software turns it off. A child may then infer what another partition left
    /// in the core's vector registers, which no VERW clears.
    pub gds: bool,
}

/// How hv mitigates Branch History Injection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bhi {
    /// The CPU isn't affected (BHI_NO, or an AMD CPU).
    None,
    /// hv runs with IA32_SPEC_CTRL.BHI_DIS_S set.
    DisableS,
    /// hv clears the branch history after every exit from a child.
    Clear,
}

/// The mitigations that a CPU applies on its partition changes, and, on AMD's CPUs, as it starts
/// (`auto_ibrs`, `bp_spec_reduce`, `lfence_serialize`, and the fixes for Zen 1, Zen 2, and Zen 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mitigations {
    pub ibpb: bool,
    pub l1d_flush: bool,
    pub verw: bool,
    pub rsb_fill: bool,
    pub bhi: Bhi,
    /// EFER.AIBRSE, AMD's Automatic IBRS, which hv sets; where it doesn't read back set, IBRS in
    /// hv's IA32_SPEC_CTRL takes its place (`Enumerated::auto_ibrs_set`).
    pub auto_ibrs: bool,
    /// IBPB after every exit from a child, before hv's first return.
    pub ibpb_on_exit: bool,
    /// BP_CFG's BpSpecReduce, which hv sets; where it doesn't read back set, IBPB after exits takes
    /// its place (`Enumerated::bp_spec_reduce_set`).
    pub bp_spec_reduce: bool,
    /// DE_CFG's LFENCE_SERIALIZE: LFENCE is dispatch-serializing, as hv's fences need; where it
    /// doesn't read back set, hv names the gap (`Enumerated::lfence_set`, `Gaps::lfence`).
    pub lfence_serialize: bool,
    /// DE_CFG's FP_BACKUP_FIX, against Zenbleed (Zen 2, without a hypervisor).
    pub zenbleed: bool,
    /// DE_CFG2's SUPPRESS_NOBR_PRED: no predictions from the middle of a basic block (Zen 2,
    /// without a hypervisor).
    pub suppress_nobr_pred: bool,
    /// BP_CFG's fix that keeps the op cache's resources apart (Zen 2, without a hypervisor).
    pub op_cache_fix: bool,
    /// BP_CFG's SHARED_BTB_FIX, the workaround for erratum 1485 (Zen 4, without a hypervisor):
    /// hv's own code needs it, and the root's MSR policy refuses the root's write of it.
    pub shared_btb_fix: bool,
    /// FP_CFG's ZEN1_DENORM_FIX, against FPDSS (Zen 1).
    pub fp_denorm_fix: bool,
    /// An innocuous division right before every entry into a child, against DIV0 (Zen 1).
    pub clear_divider: bool,
}

/// What hv's IA32_SPEC_CTRL can hold, given the CPUs seen so far: it's one value on every CPU, so
/// that hv's NMI handler can restore it anywhere. It exists if every CPU has the MSR, sets IBRS if
/// every CPU can hold it (`Enumerated::ibrs_holds`), and BHI_DIS_S if every CPU has BHI_CTRL. hv's
/// value is what the CPUs that have the MSR can hold (`shared`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecCtrl {
    pub msr: bool,
    pub ibrs: bool,
    pub bhi_dis_s: bool,
}

impl Enumerated {
    /// The CPU is AMD's, or Hygon's, whose family 18h is AMD's Zen: CPUID.0's vendor is
    /// "AuthenticAMD" or "HygonGenuine".
    pub open spec fn spec_amd(self) -> bool {
        ||| self.vendor[0] == 0x6874_7541 && self.vendor[1] == 0x6974_6e65 && self.vendor[2]
            == 0x444d_4163
        ||| self.vendor[0] == 0x6f67_7948 && self.vendor[1] == 0x6e65_476e && self.vendor[2]
            == 0x656e_6975
    }

    /// Whether the CPU is AMD's, as `spec_amd` says.
    #[verifier::when_used_as_spec(spec_amd)]
    pub fn amd(self) -> (r: bool)
        ensures
            r == self.amd(),
    {
        (self.vendor[0] == 0x6874_7541 && self.vendor[1] == 0x6974_6e65 && self.vendor[2]
            == 0x444d_4163) || (self.vendor[0] == 0x6f67_7948 && self.vendor[1] == 0x6e65_476e
            && self.vendor[2] == 0x656e_6975)
    }

    /// The CPU's family, from CPUID.1:EAX: the base family, plus the extended family where the
    /// base is 0Fh.
    pub open spec fn spec_family(self) -> u32 {
        let base = (self.leaf1_eax >> 8u32) & 0xfu32;
        if base == 0xfu32 {
            (base + ((self.leaf1_eax >> 20u32) & 0xffu32)) as u32
        } else {
            base
        }
    }

    /// The CPU's family, as `spec_family` says.
    #[verifier::when_used_as_spec(spec_family)]
    pub fn family(self) -> (f: u32)
        ensures
            f == self.family(),
    {
        let eax = self.leaf1_eax;
        let base = (eax >> 8u32) & 0xfu32;
        if base == 0xfu32 {
            let extended = (eax >> 20u32) & 0xffu32;
            assert(extended <= 0xffu32) by (bit_vector)
                requires
                    extended == (eax >> 20u32) & 0xffu32,
            ;
            base + extended
        } else {
            base
        }
    }

    /// The CPU's model, from CPUID.1:EAX, as its vendor encodes it: the base model, with the
    /// extended model above it where the base family is 0Fh, and on Intel's CPUs also where it's 6.
    pub open spec fn spec_model(self) -> u32 {
        let base = (self.leaf1_eax >> 4u32) & 0xfu32;
        let family = (self.leaf1_eax >> 8u32) & 0xfu32;
        if family == 0xfu32 || family == 6u32 && !self.amd() {
            (((self.leaf1_eax >> 16u32) & 0xfu32) << 4u32) | base
        } else {
            base
        }
    }

    /// The CPU's model, as `spec_model` says.
    #[verifier::when_used_as_spec(spec_model)]
    pub fn model(self) -> (m: u32)
        ensures
            m == self.model(),
    {
        let eax = self.leaf1_eax;
        let base = (eax >> 4u32) & 0xfu32;
        let family = (eax >> 8u32) & 0xfu32;
        if family == 0xfu32 || family == 6u32 && !self.amd() {
            (((eax >> 16u32) & 0xfu32) << 4u32) | base
        } else {
            base
        }
    }

    /// The CPU is an AMD Zen 1: family 17h, models 00h to 2Fh and 50h to 5Fh, as Linux lists them.
    pub open spec fn zen1(self) -> bool {
        &&& self.amd()
        &&& self.family() == 0x17
        &&& (self.model() <= 0x2f || 0x50 <= self.model() <= 0x5f)
    }

    /// The CPU is an AMD Zen 2: family 17h, models 30h to 4Fh, 60h to 7Fh, 90h and 91h, and A0h
    /// to AFh, as Linux lists them.
    pub open spec fn zen2(self) -> bool {
        &&& self.amd()
        &&& self.family() == 0x17
        &&& {
            ||| 0x30 <= self.model() <= 0x4f
            ||| 0x60 <= self.model() <= 0x7f
            ||| 0x90 <= self.model() <= 0x91
            ||| 0xa0 <= self.model() <= 0xaf
        }
    }

    /// The CPU is an AMD Zen 4: family 19h, models 10h to 1Fh and 60h to AFh, as Linux lists them.
    pub open spec fn zen4(self) -> bool {
        &&& self.amd()
        &&& self.family() == 0x19
        &&& (0x10 <= self.model() <= 0x1f || 0x60 <= self.model() <= 0xaf)
    }

    /// The CPU is an AMD Zen 5: family 1Ah, models 00h to 2Fh, 40h to 4Fh, 60h to 7Fh, and D0h to
    /// D7h, as Linux lists them.
    pub open spec fn zen5(self) -> bool {
        &&& self.amd()
        &&& self.family() == 0x1a
        &&& {
            ||| self.model() <= 0x2f
            ||| 0x40 <= self.model() <= 0x4f
            ||| 0x60 <= self.model() <= 0x7f
            ||| 0xd0 <= self.model() <= 0xd7
        }
    }

    /// The CPU is below v0's floor for AMD's CPUs, Zen 2: it's AMD's and of a family before 17h,
    /// a Zen 1, or Hygon's family 18h, which is Zen 1's design, on bare metal. Their only control
    /// of speculative store bypass is the family-specific LS_CFG's, not IA32_SPEC_CTRL's SSBD,
    /// which moves with a VP, so they run no children. A family 17h model on neither of Linux's
    /// lists, Zen 1's or Zen 2's, counts as above the floor. The floor goes by family and model,
    /// not by what CPUID enumerates, since a hypervisor may hide IA32_SPEC_CTRL's controls on any
    /// CPU. Under a hypervisor, which may report any family, as QEMU's TCG reports AMD's family 6,
    /// the outer hypervisor's offer decides instead, under the rule for missing microcode.
    pub open spec fn spec_below_floor(self) -> bool {
        &&& self.amd()
        &&& !self.hypervisor()
        &&& (self.family() < 0x17 || self.family() == 0x18 || self.zen1())
    }

    /// Whether the CPU is below v0's floor for AMD's CPUs, as `spec_below_floor` says.
    #[verifier::when_used_as_spec(spec_below_floor)]
    pub fn below_floor(self) -> (r: bool)
        ensures
            r == self.below_floor(),
    {
        let family = self.family();
        let model = self.model();
        let outer = self.leaf1_ecx & HYPERVISOR != 0;
        let zen1 = family == 0x17 && (model <= 0x2f || (0x50..=0x5f).contains(&model));
        self.amd() && !outer && (family < 0x17 || family == 0x18 || zen1)
    }

    /// Whether XSAVES may fail to save the XMM registers on the CPU, AMD's erratum 1386: on Zen 1
    /// and Zen 2, by Linux's lists. Linux hides XSAVES there unless the microcode fixes it; hv has
    /// no tables of microcode revisions, so it goes by the model alone. Those CPUs have no
    /// supervisor state in XSAVE, so XSAVEC does XSAVES's work, and the children's CPUID offer can
    /// hide XSAVES there. Hygon's family 18h isn't on the lists, as in Linux.
    pub fn xsaves_broken(self) -> (r: bool)
        ensures
            r == (self.zen1() || self.zen2()),
    {
        let model = self.model();
        let zen1 = model <= 0x2f || (0x50..=0x5f).contains(&model);
        let zen2_low = (0x30..=0x4f).contains(&model) || (0x60..=0x7f).contains(&model);
        let zen2_high = (0x90..=0x91).contains(&model) || (0xa0..=0xaf).contains(&model);
        self.amd() && self.family() == 0x17 && (zen1 || zen2_low || zen2_high)
    }

    /// Whether RDSEED may report success on the CPU for a number that isn't random: on Zen 5, whose
    /// 16-bit and 32-bit forms return 0 too often unless the microcode has AMD's fix (AMD-SB-7055),
    /// and on Zen 2's model 47h, whose RDSEED always returns FFFF_FFFFh, by Linux's lists. Linux
    /// hides RDSEED on Zen 5 only without the fix, and on model 47h only at stepping 0; hv has no
    /// tables of microcode revisions or steppings, so it goes by the model alone. RDRAND works on
    /// both, so the root's CPUID and the children's offer can hide RDSEED.
    pub fn rdseed_broken(self) -> (r: bool)
        ensures
            r == (self.zen5() || self.zen2() && self.model() == 0x47),
    {
        let family = self.family();
        let model = self.model();
        let zen5_low = model <= 0x2f || (0x40..=0x4f).contains(&model);
        let zen5_high = (0x60..=0x7f).contains(&model) || (0xd0..=0xd7).contains(&model);
        let zen5 = family == 0x1a && (zen5_low || zen5_high);
        self.amd() && (zen5 || family == 0x17 && model == 0x47)
    }

    /// The CPU runs under a hypervisor: CPUID.1:ECX's bit 31 is set.
    pub open spec fn hypervisor(self) -> bool {
        self.leaf1_ecx & HYPERVISOR != 0
    }

    /// Whether hv probes the CPU for SBPB, as Linux does to find whether its IBPB drops the
    /// predicted types of branches: on AMD's families 19h and up.
    pub fn probes_sbpb(self) -> (r: bool)
        ensures
            r == (self.amd() && self.family() >= 0x19),
    {
        self.amd() && self.family() >= 0x19
    }

    /// The CPU's IBPB drops the predicted types of branches too, on the strict side of AMD's SRSO
    /// paper, as hv-hwspec's model of it (`svm::predict`) reads it: the CPU enumerates IBPB_BRTYPE;
    /// or it has IBPB and is one of the family 17h models whose IBPB the paper lists as doing so,
    /// Zen 1's and Zen 2's, models 00h to 7Fh and A0h to AFh; or it's of family 19h, Zen 3 or Zen 4,
    /// and took SBPB where hv probed it (`probes_sbpb`), whose microcode makes IBPB do it too.
    /// Linux also credits family 17h's other models, such as Zen 2's 90h and 91h, and SBPB on the
    /// families after 19h, which the paper doesn't.
    pub open spec fn ibpb_brtype(self) -> bool {
        ||| self.leaf8000_0021_eax & AMD_IBPB_BRTYPE != 0
        ||| self.family() == 0x17 && (self.model() <= 0x7f || 0xa0 <= self.model() <= 0xaf)
            && self.leaf8000_0008_ebx & AMD_IBPB != 0
        ||| self.amd() && self.family() == 0x19 && self.sbpb
    }

    /// The gate's residual for Branch Type Confusion: on a CPU that it affects (`retbleed`) and
    /// that runs children, a child's branch training may still redirect the steps that hv's
    /// trampoline runs between the child's #VMEXIT and the IBPB after it, none of them a return or
    /// an indirect branch. AMD's BTC paper bounds each such redirect's speculation by the early
    /// redirect, which no model of hv-hwspec's states, so the gate names those steps as a residual,
    /// and hv warns of it on each such CPU (svm-backend.md, the gate). A CPU below v0's floor runs
    /// no children.
    pub fn btc_window(self) -> (r: bool)
        ensures
            r == (self.retbleed() && !self.below_floor()),
    {
        self.amd() && self.family() != 0x19 && self.leaf8000_0008_ebx & AMD_BTC_NO == 0
            && !self.below_floor()
    }

    /// The gate's residual for SRSO: on a CPU with ERAPS that SRSO affects, that runs children, and
    /// that takes IBPB after a child's exits against SRSO, since BpSpecReduce isn't there or didn't
    /// read back, a child's branch training may make the CPU push a return address at the IBPB's
    /// own WRMSR. hv-hwspec's model doesn't credit that IBPB's clear of the return address
    /// predictor for such a push, nor the fill under ERAPS (`proofs::lemma_srso`), so the gate
    /// names it as a residual, and hv warns of it on each such CPU (svm-backend.md, the gate). A
    /// CPU below v0's floor runs no children.
    pub fn srso_window(self) -> (r: bool)
        ensures
            r == (self.srso() && self.leaf8000_0021_eax & AMD_ERAPS != 0 && self.leaf8000_0008_ebx
                & AMD_IBPB != 0 && !(self.leaf8000_0021_eax & AMD_SRSO_MSR_FIX != 0
                && self.bp_spec_reduce_set) && !self.below_floor()),
    {
        self.amd() && self.leaf8000_0021_eax & AMD_SRSO_NO == 0 && self.leaf8000_0021_eax
            & AMD_ERAPS != 0 && self.leaf8000_0008_ebx & AMD_IBPB != 0 && !(self.leaf8000_0021_eax
            & AMD_SRSO_MSR_FIX != 0 && self.bp_spec_reduce_set) && !self.below_floor()
    }

    /// Branch Type Confusion, AMD's Retbleed, affects the CPU, on the strict side of AMD's BTC
    /// paper, as hv-hwspec's model of it (`svm::predict`) reads it: AMD's and Hygon's CPUs without
    /// BTC_NO, but those of family 19h, which the paper says it doesn't affect. The paper and Linux
    /// name families 15h to 17h and Hygon's 18h; the paper predates family 1Ah, so a CPU of a later
    /// family that doesn't enumerate BTC_NO counts as affected, as do the families before 15h,
    /// which the paper doesn't clear. Those run no children on bare metal (`below_floor`).
    pub open spec fn retbleed(self) -> bool {
        &&& self.amd()
        &&& self.family() != 0x19
        &&& self.leaf8000_0008_ebx & AMD_BTC_NO == 0
    }

    /// SRSO affects the CPU, on the strict side of AMD's SRSO paper, as hv-hwspec's model of it
    /// (`svm::predict`) reads it: every AMD or Hygon CPU without SRSO_NO. The paper names no
    /// families, and says that the processors through Zen 4 set none of its bits; AMD's bulletin
    /// names Zen 1 to Zen 4, and Linux also families 15h, 16h, and 1Ah, so a CPU of another family
    /// that doesn't enumerate SRSO_NO counts as affected.
    pub open spec fn srso(self) -> bool {
        &&& self.amd()
        &&& self.leaf8000_0021_eax & AMD_SRSO_NO == 0
    }

    /// TSA affects the CPU, on the strict side of AMD's TSA paper, as hv-hwspec's model of it
    /// (`svm::predict`) reads it: AMD's families from 19h on, unless it enumerates the bits that say
    /// that no variant of TSA affects it: TSA_SQ_NO and TSA_L1_NO on family 19h, which TSA_FILL
    /// doesn't affect and which never sets TSA_FILL_NO, and all three on the later families. The
    /// paper and Linux name families 19h and 1Ah; a later family that doesn't enumerate the bits
    /// counts as affected, since the paper says that AMD's future CPUs will set them where they
    /// apply.
    pub open spec fn tsa(self) -> bool {
        let no = if self.family() == 0x19 {
            AMD_TSA_SQ_L1_NO
        } else {
            AMD_TSA_NO
        };
        &&& self.amd()
        &&& self.family() >= 0x19
        &&& self.leaf8000_0021_ecx & no != no
    }

    /// IA32_SPEC_CTRL can hold IBRS where hv's value sets it: on Intel's CPUs, with enhanced IBRS,
    /// under which hv runs with IBRS set, and on AMD's, with AMD's IBRS, which hv's write of the
    /// value after every exit arms.
    pub open spec fn spec_ibrs_holds(self) -> bool {
        if self.amd() {
            self.leaf8000_0008_ebx & AMD_IBRS != 0
        } else {
            self.caps() & IBRS_ALL != 0
        }
    }

    /// Whether IA32_SPEC_CTRL can hold IBRS, as `spec_ibrs_holds` says.
    #[verifier::when_used_as_spec(spec_ibrs_holds)]
    pub fn ibrs_holds(self) -> (r: bool)
        ensures
            r == self.ibrs_holds(),
    {
        if self.amd() {
            self.leaf8000_0008_ebx & AMD_IBRS != 0
        } else {
            let caps = if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
                self.arch_capabilities
            } else {
                0
            };
            caps & IBRS_ALL != 0
        }
    }

    /// IA32_ARCH_CAPABILITIES as hv reads it: 0 where CPUID says it doesn't exist.
    pub open spec fn caps(self) -> u64 {
        if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
            self.arch_capabilities
        } else {
            0
        }
    }

    /// Gather Data Sampling affects the CPU (CVE-2022-40982): a program that runs gather
    /// instructions may infer what the core's vector registers held before. The CPU is Intel's, of
    /// one of family 6's models that Linux lists: Skylake to Comet Lake (4EH, 55H, 5EH, 8EH, 9EH,
    /// A5H, and A6H), Ice Lake (6AH, 6CH, and 7EH), Tiger Lake (8CH and 8DH), and Rocket Lake
    /// (A7H). Those are Intel's own list and the older 4EH. The CPU has AVX, which gathers need, and
    /// doesn't say that GDS spares it (GDS_NO).
    pub open spec fn spec_gds(self) -> bool {
        let model = self.model();
        &&& !self.amd()
        &&& self.family() == 6
        &&& {
            ||| model == 0x4e || model == 0x55 || model == 0x5e || model == 0x8e || model == 0x9e
            ||| model == 0xa5 || model == 0xa6
            ||| model == 0x6a || model == 0x6c || model == 0x7e
            ||| model == 0x8c || model == 0x8d
            ||| model == 0xa7
        }
        &&& self.leaf1_ecx & AVX != 0
        &&& self.caps() & GDS_NO == 0
    }

    /// Whether Gather Data Sampling affects the CPU, as `spec_gds` says.
    #[verifier::when_used_as_spec(spec_gds)]
    pub fn gds(self) -> (r: bool)
        ensures
            r == self.gds(),
    {
        let model = self.model();
        let skylake = model == 0x4e || model == 0x55 || model == 0x5e || model == 0x8e || model
            == 0x9e || model == 0xa5 || model == 0xa6;
        let ice_lake = model == 0x6a || model == 0x6c || model == 0x7e;
        let later = model == 0x8c || model == 0x8d || model == 0xa7;
        let caps = if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
            self.arch_capabilities
        } else {
            0
        };
        !self.amd() && self.family() == 6 && (skylake || ice_lake || later) && self.leaf1_ecx & AVX
            != 0 && caps & GDS_NO == 0
    }

    /// The CPU's buffers or register files can leak to a guest, and VERW clears them.
    pub open spec fn verw_clears(self) -> bool {
        let caps = self.caps();
        let mmio = caps & MMIO_NO != MMIO_NO;
        let buffers = caps & MDS_NO == 0 || caps & TAA_NO == 0 || mmio;
        ||| self.leaf7_edx & MD_CLEAR != 0 && buffers
        ||| caps & FB_CLEAR != 0 && mmio
        ||| caps & RFDS_CLEAR != 0 && caps & RFDS_NO == 0
    }

    /// The controls of IA32_SPEC_CTRL that the CPU enumerates, which decide the values that the
    /// MSR takes: CPUID.(EAX=7,ECX=0):EDX's IBRS_IBPB, STIBP, and SSBD, CPUID.(EAX=7,ECX=2):EDX's
    /// PSFD, IPRED_CTRL, RRSBA_CTRL, DDPD_U, and BHI_CTRL, and AMD's CPUID.80000008H:EBX IBRS,
    /// STIBP, SSBD, and PSFD.
    pub open spec fn controls(self) -> (u32, u32, u32) {
        (
            self.leaf7_edx & SPEC_CTRL_MSR,
            self.leaf7_2_edx & SPEC_CTRL_CONTROLS,
            self.leaf8000_0008_ebx & AMD_SPEC_CTRL_CONTROLS,
        )
    }

    /// The CPU has IA32_SPEC_CTRL: CPUID enumerates one of the controls that come with it, Intel's
    /// in leaf 7 (`SPEC_CTRL_MSR`) or AMD's in leaf 80000008H (`AMD_SPEC_CTRL_MSR`).
    pub open spec fn spec_has_spec_ctrl(self) -> bool {
        self.leaf7_edx & SPEC_CTRL_MSR != 0 || self.leaf8000_0008_ebx & AMD_SPEC_CTRL_MSR != 0
    }

    /// Whether the CPU has IA32_SPEC_CTRL, as `spec_has_spec_ctrl` says.
    #[verifier::when_used_as_spec(spec_has_spec_ctrl)]
    pub fn has_spec_ctrl(self) -> (r: bool)
        ensures
            r == self.has_spec_ctrl(),
    {
        self.leaf7_edx & SPEC_CTRL_MSR != 0 || self.leaf8000_0008_ebx & AMD_SPEC_CTRL_MSR != 0
    }

    /// The bits of IA32_SPEC_CTRL that the CPU's controls (`controls`) let a value set, Intel's in
    /// leaves 7 and 7.2 or AMD's in leaf 80000008H: IBRS, STIBP, SSBD, IPRED_DIS_U and IPRED_DIS_S,
    /// RRSBA_DIS_U and RRSBA_DIS_S, PSFD, DDPD_U, and BHI_DIS_S, each where the CPU enumerates its
    /// control. STIBP counts too wherever Intel's CPU has the MSR, and IBRS and STIBP both wherever
    /// AMD's has either: a WRMSR there doesn't fault on the bit, as Intel's guidance on STIBP and
    /// AMD's on indirect branch control say, so a guest may set it. A WRMSR that sets another bit
    /// raises #GP, so a guest's value, which only the guest and VP reset write, sets none, and a
    /// backend that loads the value itself can bound it by these (`same_controls`: the same bits).
    pub open spec fn spec_spec_ctrl_bits(self) -> u64 {
        let (intel, intel_2, amd) = self.controls();
        (if intel & IBRS_IBPB != 0 || amd & (AMD_IBRS | AMD_STIBP) != 0 {
            SPEC_CTRL_IBRS
        } else {
            0
        }) | (if intel != 0 || amd & (AMD_IBRS | AMD_STIBP) != 0 {
            SPEC_CTRL_STIBP
        } else {
            0
        }) | (if intel & SSBD != 0 || amd & AMD_SSBD != 0 {
            SPEC_CTRL_SSBD
        } else {
            0
        }) | (if intel_2 & IPRED_CTRL != 0 {
            SPEC_CTRL_IPRED
        } else {
            0
        }) | (if intel_2 & RRSBA_CTRL != 0 {
            SPEC_CTRL_RRSBA
        } else {
            0
        }) | (if intel_2 & PSFD != 0 || amd & AMD_PSFD != 0 {
            SPEC_CTRL_PSFD
        } else {
            0
        }) | (if intel_2 & DDPD_U != 0 {
            SPEC_CTRL_DDPD_U
        } else {
            0
        }) | (if intel_2 & BHI_CTRL != 0 {
            SPEC_CTRL_BHI_DIS_S
        } else {
            0
        })
    }

    /// The bits of IA32_SPEC_CTRL that the CPU lets a value set, as `spec_spec_ctrl_bits` says.
    #[verifier::when_used_as_spec(spec_spec_ctrl_bits)]
    pub fn spec_ctrl_bits(self) -> (b: u64)
        ensures
            b == self.spec_ctrl_bits(),
    {
        let intel = self.leaf7_edx & SPEC_CTRL_MSR;
        let intel_2 = self.leaf7_2_edx & SPEC_CTRL_CONTROLS;
        let amd = self.leaf8000_0008_ebx & AMD_SPEC_CTRL_CONTROLS;
        (if intel & IBRS_IBPB != 0 || amd & (AMD_IBRS | AMD_STIBP) != 0 {
            SPEC_CTRL_IBRS
        } else {
            0
        }) | (if intel != 0 || amd & (AMD_IBRS | AMD_STIBP) != 0 {
            SPEC_CTRL_STIBP
        } else {
            0
        }) | (if intel & SSBD != 0 || amd & AMD_SSBD != 0 {
            SPEC_CTRL_SSBD
        } else {
            0
        }) | (if intel_2 & IPRED_CTRL != 0 {
            SPEC_CTRL_IPRED
        } else {
            0
        }) | (if intel_2 & RRSBA_CTRL != 0 {
            SPEC_CTRL_RRSBA
        } else {
            0
        }) | (if intel_2 & PSFD != 0 || amd & AMD_PSFD != 0 {
            SPEC_CTRL_PSFD
        } else {
            0
        }) | (if intel_2 & DDPD_U != 0 {
            SPEC_CTRL_DDPD_U
        } else {
            0
        }) | (if intel_2 & BHI_CTRL != 0 {
            SPEC_CTRL_BHI_DIS_S
        } else {
            0
        })
    }

    /// Whether CPU `e` enumerates the same controls of IA32_SPEC_CTRL as this one, so that the MSR
    /// takes the same values on both. A guest writes the MSR natively, and a child's VP moves
    /// between CPUs with the value that its guest wrote, which hv's entries load. So only the CPUs
    /// with the boot CPU's controls run children: on one that lacked a control that the value
    /// sets, the load would fault in hv.
    pub fn same_controls(self, e: Enumerated) -> (r: bool)
        ensures
            r == (self.controls() == e.controls()),
    {
        self.leaf7_edx & SPEC_CTRL_MSR == e.leaf7_edx & SPEC_CTRL_MSR && self.leaf7_2_edx
            & SPEC_CTRL_CONTROLS == e.leaf7_2_edx & SPEC_CTRL_CONTROLS && self.leaf8000_0008_ebx
            & AMD_SPEC_CTRL_CONTROLS == e.leaf8000_0008_ebx & AMD_SPEC_CTRL_CONTROLS
    }

    /// The facts about speculation, beside the controls of IA32_SPEC_CTRL, that a child's CPUID
    /// offers from the CPU, which the child relies on wherever its VP runs: Intel's MD_CLEAR in leaf
    /// 7 and MCDT_NO in leaf 7.2, and AMD's in leaf 80000008H (`AMD_OFFERED_SPECULATION`).
    pub open spec fn offered_facts(self) -> (u32, u32, u32) {
        (
            self.leaf7_edx & MD_CLEAR,
            self.leaf7_2_edx & MCDT_NO,
            self.leaf8000_0008_ebx & AMD_OFFERED_SPECULATION,
        )
    }

    /// This CPU may run children, where `boot` is the bootstrap processor's record: it enumerates
    /// the boot CPU's controls of IA32_SPEC_CTRL (`same_controls`), and the other facts about
    /// speculation that a child's CPUID offers (`offered_facts`), so that what the child's CPUID
    /// promises holds on every CPU that its VP moves to, and it isn't below v0's floor for AMD's
    /// CPUs (`below_floor`).
    pub open spec fn spec_runs_children(self, boot: Enumerated) -> bool {
        &&& self.controls() == boot.controls()
        &&& self.offered_facts() == boot.offered_facts()
        &&& !self.below_floor()
    }

    /// Whether this CPU may run children, as `spec_runs_children` says.
    #[verifier::when_used_as_spec(spec_runs_children)]
    pub fn runs_children(self, boot: Enumerated) -> (r: bool)
        ensures
            r == self.runs_children(boot),
    {
        boot.same_controls(self) && self.leaf7_edx & MD_CLEAR == boot.leaf7_edx & MD_CLEAR
            && self.leaf7_2_edx & MCDT_NO == boot.leaf7_2_edx & MCDT_NO && self.leaf8000_0008_ebx
            & AMD_OFFERED_SPECULATION == boot.leaf8000_0008_ebx & AMD_OFFERED_SPECULATION
            && !self.below_floor()
    }

    /// The mitigations for this CPU: IBPB where the CPU has it; on Intel's CPUs, the L1D flush where
    /// the CPU has it and L1TF affects it, VERW where it clears something that can leak, and
    /// BHI_DIS_S, else a branch-history clear, unless BHI doesn't affect the CPU; the RSB fill
    /// always; and on AMD's CPUs, VERW where TSA affects it, Automatic IBRS where it has it, and
    /// for SRSO, BP_CFG's BpSpecReduce where it has it, and IBPB after every exit from a child
    /// where it doesn't, or where the bit didn't read back set (`bp_spec_reduce_set`), which Branch
    /// Type Confusion needs too; DE_CFG's LFENCE_SERIALIZE where LFENCE isn't always serializing;
    /// Zen 1's and Zen 2's fixes; and Zen 4's workaround for erratum 1485. Under a hypervisor, Zen
    /// 2's fixes and Zen 4's workaround are the hypervisor's, as Linux leaves them. Intel enumerates
    /// IBPB in leaf 7 and AMD in leaf 80000008H. On AMD's CPUs, only leaf 80000008H's counts: hv
    /// writes IA32_PRED_CMD only where AMD's enumeration says that it exists, since the write would
    /// fault otherwise, as hv-hwspec's model has it (`svm::predict::pred_cmd_faults`), and fatally
    /// with GIF clear in the trampoline (virt-arch-5, 2026-12-06).
    pub fn choose(self) -> (m: Mitigations)
        ensures
            m.ibpb == if self.amd() {
                self.leaf8000_0008_ebx & AMD_IBPB != 0
            } else {
                self.leaf7_edx & IBRS_IBPB != 0 || self.leaf8000_0008_ebx & AMD_IBPB != 0
            },
            m.l1d_flush == (!self.amd() && self.leaf7_edx & L1D_FLUSH != 0 && self.caps() & RDCL_NO
                == 0 && self.caps() & SKIP_L1DFL_VMENTRY == 0),
            m.verw == if self.amd() {
                self.tsa()
            } else {
                self.verw_clears()
            },
            m.rsb_fill,
            m.bhi == if self.amd() || self.caps() & BHI_NO != 0 {
                Bhi::None
            } else if self.leaf7_2_edx & BHI_CTRL != 0 {
                Bhi::DisableS
            } else {
                Bhi::Clear
            },
            m.auto_ibrs == (self.amd() && self.leaf8000_0021_eax & AMD_AUTO_IBRS != 0),
            m.bp_spec_reduce == (self.srso() && self.leaf8000_0021_eax & AMD_SRSO_MSR_FIX != 0),
            m.ibpb_on_exit == (m.ibpb && (self.retbleed() || self.srso() && !(self.leaf8000_0021_eax
                & AMD_SRSO_MSR_FIX != 0 && self.bp_spec_reduce_set))),
            m.lfence_serialize == (self.amd() && self.leaf8000_0021_eax & AMD_LFENCE_SERIALIZING
                == 0),
            m.zenbleed == (self.zen2() && !self.hypervisor()),
            m.suppress_nobr_pred == (self.zen2() && !self.hypervisor()),
            m.op_cache_fix == (self.zen2() && !self.hypervisor()),
            m.shared_btb_fix == (self.zen4() && !self.hypervisor()),
            m.fp_denorm_fix == self.zen1(),
            m.clear_divider == self.zen1(),
    {
        let amd = self.amd();
        let family = self.family();
        let model = self.model();
        let outer = self.leaf1_ecx & HYPERVISOR != 0;
        let zen1 = amd && family == 0x17 && (model <= 0x2f || (0x50..=0x5f).contains(&model));
        let zen2_low = (0x30..=0x4f).contains(&model) || (0x60..=0x7f).contains(&model);
        let zen2_high = (0x90..=0x91).contains(&model) || (0xa0..=0xaf).contains(&model);
        let zen2 = amd && family == 0x17 && (zen2_low || zen2_high);
        let zen4_low = (0x10..=0x1f).contains(&model);
        let zen4_high = (0x60..=0xaf).contains(&model);
        let zen4 = amd && family == 0x19 && (zen4_low || zen4_high);
        let caps = if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
            self.arch_capabilities
        } else {
            0
        };
        let mmio = caps & MMIO_NO != MMIO_NO;
        let buffers = caps & MDS_NO == 0 || caps & TAA_NO == 0 || mmio;
        let verw = if amd {
            let no = if family == 0x19 {
                AMD_TSA_SQ_L1_NO
            } else {
                AMD_TSA_NO
            };
            family >= 0x19 && self.leaf8000_0021_ecx & no != no
        } else {
            (self.leaf7_edx & MD_CLEAR != 0 && buffers) || (caps & FB_CLEAR != 0 && mmio) || (caps
                & RFDS_CLEAR != 0 && caps & RFDS_NO == 0)
        };
        let bhi = if amd || caps & BHI_NO != 0 {
            Bhi::None
        } else if self.leaf7_2_edx & BHI_CTRL != 0 {
            Bhi::DisableS
        } else {
            Bhi::Clear
        };
        let ibpb = if amd {
            self.leaf8000_0008_ebx & AMD_IBPB != 0
        } else {
            self.leaf7_edx & IBRS_IBPB != 0 || self.leaf8000_0008_ebx & AMD_IBPB != 0
        };
        let retbleed = amd && family != 0x19 && self.leaf8000_0008_ebx & AMD_BTC_NO == 0;
        let srso = amd && self.leaf8000_0021_eax & AMD_SRSO_NO == 0;
        let reduce = srso && self.leaf8000_0021_eax & AMD_SRSO_MSR_FIX != 0;
        Mitigations {
            ibpb,
            l1d_flush: !amd && self.leaf7_edx & L1D_FLUSH != 0 && caps & RDCL_NO == 0 && caps
                & SKIP_L1DFL_VMENTRY == 0,
            verw,
            rsb_fill: true,
            bhi,
            auto_ibrs: amd && self.leaf8000_0021_eax & AMD_AUTO_IBRS != 0,
            ibpb_on_exit: ibpb && (retbleed || srso && !(reduce && self.bp_spec_reduce_set)),
            bp_spec_reduce: reduce,
            lfence_serialize: amd && self.leaf8000_0021_eax & AMD_LFENCE_SERIALIZING == 0,
            zenbleed: zen2 && !outer,
            suppress_nobr_pred: zen2 && !outer,
            op_cache_fix: zen2 && !outer,
            shared_btb_fix: zen4 && !outer,
            fp_denorm_fix: zen1,
            clear_divider: zen1,
        }
    }

    /// What this CPU lacks against the vulnerabilities that affect it, with `value` as hv's
    /// IA32_SPEC_CTRL, as `gaps` finds it.
    pub open spec fn gaps_of(self, value: SpecCtrl) -> Gaps {
        Gaps {
            branch_target: !(value.msr && value.ibrs) && !(self.amd() && self.leaf8000_0021_eax
                & AMD_AUTO_IBRS != 0 && self.auto_ibrs_set),
            ibpb: if self.amd() {
                self.leaf8000_0008_ebx & AMD_IBPB == 0
            } else {
                self.leaf7_edx & IBRS_IBPB == 0 && self.leaf8000_0008_ebx & AMD_IBPB == 0
            },
            ibpb_brtype: self.srso() && self.leaf8000_0008_ebx & AMD_IBPB != 0
                && !self.ibpb_brtype(),
            ibpb_ret: self.amd() && self.leaf8000_0021_eax & AMD_ERAPS != 0
                && self.leaf8000_0008_ebx & AMD_IBPB != 0 && self.leaf8000_0008_ebx & AMD_IBPB_RET
                == 0,
            tsa: self.tsa() && self.family() != 0x19 && self.leaf8000_0021_eax & AMD_VERW_CLEAR
                == 0,
            tsa_unknown: self.tsa() && self.family() == 0x19,
            lfence: self.amd() && self.leaf8000_0021_eax & AMD_LFENCE_SERIALIZING == 0
                && !self.lfence_set,
            l1tf: !self.amd() && self.leaf7_edx & L1D_FLUSH == 0 && self.caps() & RDCL_NO == 0
                && self.caps() & SKIP_L1DFL_VMENTRY == 0,
            mds: !self.amd() && self.leaf7_edx & MD_CLEAR == 0 && (self.caps() & MDS_NO == 0
                || self.caps() & TAA_NO == 0),
            mmio: !self.amd() && self.caps() & MMIO_NO != MMIO_NO && self.caps() & FB_CLEAR == 0
                && !(self.leaf7_edx & MD_CLEAR != 0 && self.leaf7_edx & L1D_FLUSH != 0
                && self.caps() & MDS_NO == 0),
            rfds: !self.amd() && self.caps() & RFDS_NO == 0 && self.caps() & RFDS_CLEAR == 0,
            gds: self.gds() && self.caps() & GDS_CTRL == 0,
        }
    }

    /// What this CPU lacks against the vulnerabilities that affect it (`Gaps`), with `value` as
    /// hv's IA32_SPEC_CTRL: protection of hv's indirect branches, which neither IBRS in `value` nor
    /// Automatic IBRS, where its enable read back set, gives; IBPB, on AMD's CPUs as leaf 80000008H
    /// enumerates it, which hv-hwspec's model credits (`proofs::lemma_btc`); IBPB that drops the
    /// predicted types of branches, where SRSO affects the CPU; on AMD's CPUs with ERAPS, IBPB that
    /// clears the return address predictor; on AMD's CPUs that TSA affects, VERW that clears what
    /// TSA reads, which family 19h doesn't say; on AMD's CPUs whose LFENCE isn't always
    /// dispatch-serializing, DE_CFG's LFENCE_SERIALIZE, where it didn't read back set; and on
    /// Intel's, the L1D flush where L1TF affects the CPU, and VERW that clears the buffers against
    /// MDS and TAA, the fill buffers against MMIO stale data, where MD_CLEAR with L1D_FLUSH implies
    /// it on CPUs that MDS affects, as Linux decides, and the register files against RFDS, unless
    /// the CPU says that RFDS spares it; and the microcode against Gather Data Sampling, where it
    /// affects the CPU.
    pub fn gaps(self, value: SpecCtrl) -> (g: Gaps)
        ensures
            g == self.gaps_of(value),
    {
        let amd = self.amd();
        let family = self.family();
        let caps = if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
            self.arch_capabilities
        } else {
            0
        };
        let amd_ibpb = self.leaf8000_0008_ebx & AMD_IBPB != 0;
        let ibpb = self.leaf7_edx & IBRS_IBPB != 0 || amd_ibpb;
        let srso = amd && self.leaf8000_0021_eax & AMD_SRSO_NO == 0;
        let model = self.model();
        let listed = model <= 0x7f || (0xa0..=0xaf).contains(&model);
        let brtype = self.leaf8000_0021_eax & AMD_IBPB_BRTYPE != 0 || family == 0x17 && listed
            && amd_ibpb || amd && family == 0x19 && self.sbpb;
        let no = if family == 0x19 {
            AMD_TSA_SQ_L1_NO
        } else {
            AMD_TSA_NO
        };
        let tsa = amd && family >= 0x19 && self.leaf8000_0021_ecx & no != no;
        let md_clear = self.leaf7_edx & MD_CLEAR != 0;
        let fb_clear = caps & FB_CLEAR != 0 || md_clear && self.leaf7_edx & L1D_FLUSH != 0 && caps
            & MDS_NO == 0;
        Gaps {
            branch_target: !(value.msr && value.ibrs) && !(amd && self.leaf8000_0021_eax
                & AMD_AUTO_IBRS != 0 && self.auto_ibrs_set),
            ibpb: if amd {
                !amd_ibpb
            } else {
                !ibpb
            },
            ibpb_brtype: srso && amd_ibpb && !brtype,
            ibpb_ret: amd && self.leaf8000_0021_eax & AMD_ERAPS != 0 && amd_ibpb
                && self.leaf8000_0008_ebx & AMD_IBPB_RET == 0,
            tsa: tsa && family != 0x19 && self.leaf8000_0021_eax & AMD_VERW_CLEAR == 0,
            tsa_unknown: tsa && family == 0x19,
            lfence: amd && self.leaf8000_0021_eax & AMD_LFENCE_SERIALIZING == 0 && !self.lfence_set,
            l1tf: !amd && self.leaf7_edx & L1D_FLUSH == 0 && caps & RDCL_NO == 0 && caps
                & SKIP_L1DFL_VMENTRY == 0,
            mds: !amd && !md_clear && (caps & MDS_NO == 0 || caps & TAA_NO == 0),
            mmio: !amd && caps & MMIO_NO != MMIO_NO && !fb_clear,
            rfds: !amd && caps & RFDS_NO == 0 && caps & RFDS_CLEAR == 0,
            gds: self.gds() && caps & GDS_CTRL == 0,
        }
    }
}

impl Gaps {
    /// The CPU lacks something.
    pub open spec fn spec_any(self) -> bool {
        self.branch_target || self.ibpb || self.ibpb_brtype || self.ibpb_ret || self.tsa
            || self.tsa_unknown || self.lfence || self.l1tf || self.mds || self.mmio || self.rfds
            || self.gds
    }

    /// Whether the CPU lacks anything, as `spec_any` says.
    #[verifier::when_used_as_spec(spec_any)]
    pub fn any(self) -> (r: bool)
        ensures
            r == self.any(),
    {
        self.branch_target || self.ibpb || self.ibpb_brtype || self.ibpb_ret || self.tsa
            || self.tsa_unknown || self.lfence || self.l1tf || self.mds || self.mmio || self.rfds
            || self.gds
    }
}

impl SpecCtrl {
    /// Before any CPU is seen: every feature, as far as anything says.
    pub const ANY: SpecCtrl = SpecCtrl { msr: true, ibrs: true, bhi_dis_s: true };

    /// CPU `e` has every control that the value sets: the MSR, IBRS where it can hold it
    /// (`Enumerated::ibrs_holds`), and BHI_CTRL for BHI_DIS_S. Only such a CPU can hold hv's value.
    pub open spec fn admits(self, e: Enumerated) -> bool {
        &&& self.msr ==> e.has_spec_ctrl()
        &&& self.ibrs ==> e.ibrs_holds()
        &&& self.bhi_dis_s ==> e.leaf7_2_edx & BHI_CTRL != 0
    }

    /// CPU `e` can run guests with hv's value: it holds the value (`admits`), and it has the MSR
    /// only where hv switches it. Where hv leaves the MSR alone, a guest's native writes of it
    /// would stay in hv, and reach the next partition.
    pub open spec fn fits(self, e: Enumerated) -> bool {
        &&& self.admits(e)
        &&& !self.msr ==> !e.has_spec_ctrl()
    }

    /// What the value can hold once CPU `e` is seen too: `e` can hold it, and so can every CPU
    /// that could hold it before.
    pub fn with(self, e: Enumerated) -> (r: SpecCtrl)
        ensures
            r.msr == (self.msr && e.has_spec_ctrl()),
            r.ibrs == (self.ibrs && e.ibrs_holds()),
            r.bhi_dis_s == (self.bhi_dis_s && e.leaf7_2_edx & BHI_CTRL != 0),
            r.admits(e),
            forall|f: Enumerated| self.admits(f) ==> #[trigger] r.admits(f),
    {
        SpecCtrl {
            msr: self.msr && e.has_spec_ctrl(),
            ibrs: self.ibrs && e.ibrs_holds(),
            bhi_dis_s: self.bhi_dis_s && e.leaf7_2_edx & BHI_CTRL != 0,
        }
    }

    /// hv's IA32_SPEC_CTRL for the CPUs that enumerate `cpus`: what every one of them that has the
    /// MSR can hold, so that hv switches the MSR wherever a CPU has it. A CPU that lacks it where
    /// another has it can't take the value (`covers`), so it runs no guest: were the value left
    /// off on every CPU instead, a guest's native writes of the MSR would stay in hv and reach the
    /// next partition. For the same reason, where none of `cpus` has the MSR, a CPU that comes
    /// online later with it can't take the value either.
    pub fn shared(cpus: &[Enumerated]) -> (s: SpecCtrl)
        ensures
            forall|i: int|
                0 <= i < cpus.len() && (#[trigger] cpus@[i]).has_spec_ctrl() ==> s.fits(cpus@[i]),
            (exists|i: int| 0 <= i < cpus.len() && (#[trigger] cpus@[i]).has_spec_ctrl()) ==> s.msr,
            (forall|i: int| 0 <= i < cpus.len() ==> !(#[trigger] cpus@[i]).has_spec_ctrl())
                ==> forall|i: int| 0 <= i < cpus.len() ==> s.fits(#[trigger] cpus@[i]),
            // The value sets IBRS exactly where every CPU that has the MSR can hold it, and
            // BHI_DIS_S exactly where each of them has BHI_CTRL.
            s.msr ==> s.ibrs == forall|i: int|
                0 <= i < cpus.len() && (#[trigger] cpus@[i]).has_spec_ctrl()
                    ==> cpus@[i].ibrs_holds(),
            s.msr ==> s.bhi_dis_s == forall|i: int|
                0 <= i < cpus.len() && (#[trigger] cpus@[i]).has_spec_ctrl()
                    ==> cpus@[i].leaf7_2_edx & BHI_CTRL != 0,
    {
        let mut any = false;
        let mut i: usize = 0;
        while i < cpus.len()
            invariant
                i <= cpus.len(),
                any == exists|j: int| 0 <= j < i && (#[trigger] cpus@[j]).has_spec_ctrl(),
            decreases cpus.len() - i,
        {
            if cpus[i].has_spec_ctrl() {
                any = true;
            }
            i += 1;
        }
        let mut s = SpecCtrl::ANY;
        let mut k: usize = 0;
        while k < cpus.len()
            invariant
                k <= cpus.len(),
                any == exists|j: int| 0 <= j < cpus.len() && (#[trigger] cpus@[j]).has_spec_ctrl(),
                any ==> s.msr,
                forall|j: int|
                    0 <= j < k && (!any || (#[trigger] cpus@[j]).has_spec_ctrl()) ==> s.admits(
                        cpus@[j],
                    ),
                s.ibrs == forall|j: int|
                    0 <= j < k && (!any || (#[trigger] cpus@[j]).has_spec_ctrl())
                        ==> cpus@[j].ibrs_holds(),
                s.bhi_dis_s == forall|j: int|
                    0 <= j < k && (!any || (#[trigger] cpus@[j]).has_spec_ctrl())
                        ==> cpus@[j].leaf7_2_edx & BHI_CTRL != 0,
            decreases cpus.len() - k,
        {
            let e = cpus[k];
            if !any || e.has_spec_ctrl() {
                s = s.with(e);
            }
            k += 1;
        }
        s
    }

    /// Whether CPU `e` can run guests with hv's value (`fits`). A CPU that wasn't seen may lack one
    /// of its controls, where hv's entry and exit would load the value, or have the MSR where hv
    /// leaves it alone, which would keep its guests' writes of the MSR in hv. Either way, it must
    /// not run guests.
    pub fn covers(self, e: Enumerated) -> (r: bool)
        ensures
            r == self.fits(e),
    {
        let msr = e.has_spec_ctrl();
        (!self.msr || msr) && (!self.ibrs || e.ibrs_holds()) && (!self.bhi_dis_s || e.leaf7_2_edx
            & BHI_CTRL != 0) && (self.msr || !msr)
    }

    /// hv's IA32_SPEC_CTRL, or `None` where the CPUs lack the MSR (`shared`: where none has it), so
    /// that hv leaves it alone.
    pub fn value(self) -> (v: Option<u64>)
        ensures
            v == if self.msr {
                Some(
                    (if self.ibrs {
                        SPEC_CTRL_IBRS
                    } else {
                        0
                    }) | (if self.bhi_dis_s {
                        SPEC_CTRL_BHI_DIS_S
                    } else {
                        0
                    }),
                )
            } else {
                None
            },
    {
        if !self.msr {
            return None;
        }
        let ibrs = if self.ibrs {
            SPEC_CTRL_IBRS
        } else {
            0
        };
        let bhi = if self.bhi_dis_s {
            SPEC_CTRL_BHI_DIS_S
        } else {
            0
        };
        Some(ibrs | bhi)
    }
}

impl Mitigations {
    /// Whether the CPU clears the branch history after every exit from a child, when hv runs with
    /// IA32_SPEC_CTRL `spec_ctrl`: where BHI affects it and `spec_ctrl` doesn't set BHI_DIS_S.
    pub fn clears_bhb(self, spec_ctrl: Option<u64>) -> (c: bool)
        ensures
            c == match self.bhi {
                Bhi::None => false,
                _ => !(spec_ctrl matches Some(v) && v & SPEC_CTRL_BHI_DIS_S != 0),
            },
    {
        match self.bhi {
            Bhi::None => false,
            _ => match spec_ctrl {
                Some(v) => v & SPEC_CTRL_BHI_DIS_S == 0,
                None => true,
            },
        }
    }
}

} // verus!

// What a child's CPUID offers in leaf 80000008H's EBX: WBNOINVD (bit 9), the controls of
// IA32_SPEC_CTRL, and the other facts about speculation, which Enumerated::runs_children compares
// across CPUs, so that a change to the offer meets this check.
const _: () = assert!(
    hv_abi_verus::policy::LEAF_8000_0008_OFFERED[1]
        == 1 << 9 | AMD_SPEC_CTRL_CONTROLS | AMD_OFFERED_SPECULATION
);

// Intel's likewise: of the bits about speculation that hv reads in leaf 7's EDX, a child's CPUID
// offers the controls of IA32_SPEC_CTRL and MD_CLEAR, and in leaf 7.2's EDX the controls and
// MCDT_NO, all of which Enumerated::runs_children compares. These checks can't see a fact about
// speculation that hv doesn't read: one that a later offer adds, in leaf 7's EDX or another leaf,
// joins offered_facts and the checks here, and Enumerated too for another leaf.
const _: () = assert!(
    hv_abi_verus::policy::LEAF_7_0_OFFERED[3]
        & (SPEC_CTRL_MSR | MD_CLEAR | L1D_FLUSH | ARCH_CAPABILITIES)
        == SPEC_CTRL_MSR | MD_CLEAR
);
const _: () = assert!(hv_abi_verus::policy::LEAF_7_2_OFFERED[3] == SPEC_CTRL_CONTROLS | MCDT_NO);
