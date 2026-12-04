// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The speculation mitigations that hv applies on every partition change, chosen from what each
//! CPU enumerates (docs/architecture/partitions-and-world-switch.md, "Speculation mitigations").
//! Hybrid CPUs enumerate differently by core type (RFDS affects only the Alder Lake E-cores), so
//! each CPU chooses its own from its own CPUID and IA32_ARCH_CAPABILITIES. Intel enumerates IBPB
//! and IA32_SPEC_CTRL's controls in CPUID leaf 7, and AMD in leaf 80000008H, so hv reads both.
//!
//! When each applies:
//! - IBPB, on every partition change: before hv enters a child after the root, and before it
//!   enters the root after a child, since the root runs as a guest too, and enhanced IBRS doesn't
//!   separate one guest from another.
//! - The L1D flush, right before every entry into a child, on CPUs that L1TF affects.
//! - VERW, as the last instruction before every entry into a child, on CPUs whose buffers or
//!   register files can leak to it (MDS, TAA, MMIO stale data, RFDS), when VERW clears them.
//! - The RSB fill, after every exit from a child, before hv's first return.
//! - BHI: with BHI_DIS_S in hv's IA32_SPEC_CTRL where every CPU has it, or else a clear of the
//!   branch history after every exit from a child, on CPUs that BHI affects.
//! - IBRS, in hv's IA32_SPEC_CTRL where every CPU has enhanced IBRS: a guest's branch training
//!   then can't steer hv's indirect branches.
//!
//! hv's IA32_SPEC_CTRL is one value on every CPU (`SpecCtrl`), so that its NMI handler, which
//! runs with it, can restore it on any CPU. A guest's value moves with its VP, which a child's
//! does between CPUs, so only the CPUs that enumerate the boot CPU's controls of the MSR run
//! children (`Enumerated::same_controls`).

use vstd::prelude::*;

#[cfg(test)]
mod tests;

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

/// IA32_ARCH_CAPABILITIES's RFDS_NO.
pub const RFDS_NO: u64 = 1 << 27;

/// IA32_ARCH_CAPABILITIES's RFDS_CLEAR: VERW clears the register files too.
pub const RFDS_CLEAR: u64 = 1 << 28;

/// IA32_SPEC_CTRL's IBRS: with enhanced IBRS, a guest's branch training can't steer hv.
pub const SPEC_CTRL_IBRS: u64 = 1 << 0;

/// IA32_SPEC_CTRL's BHI_DIS_S: hv's branches ignore the branch history that a guest left.
pub const SPEC_CTRL_BHI_DIS_S: u64 = 1 << 10;

/// What a CPU enumerates for its mitigations: CPUID.0's vendor, in EBX, EDX, and ECX, and
/// CPUID.1:EAX, whose family AMD's vulnerabilities go by; CPUID.(EAX=7,ECX=0):EDX,
/// CPUID.(EAX=7,ECX=2):EDX, and IA32_ARCH_CAPABILITIES, which reads as 0 where it doesn't exist, as
/// Intel does; and CPUID.80000008H:EBX, where AMD enumerates IBPB and IA32_SPEC_CTRL's controls
/// instead, and CPUID.80000021H's EAX and ECX, which read as 0 where the leaves don't exist.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Enumerated {
    pub vendor: [u32; 3],
    pub leaf1_eax: u32,
    pub leaf7_edx: u32,
    pub leaf7_2_edx: u32,
    pub arch_capabilities: u64,
    pub leaf8000_0008_ebx: u32,
    pub leaf8000_0021_eax: u32,
    pub leaf8000_0021_ecx: u32,
}

/// How hv mitigates Branch History Injection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bhi {
    /// The CPU isn't affected (BHI_NO).
    None,
    /// hv runs with IA32_SPEC_CTRL.BHI_DIS_S set.
    DisableS,
    /// hv clears the branch history after every exit from a child.
    Clear,
}

/// The mitigations that a CPU applies on its partition changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mitigations {
    pub ibpb: bool,
    pub l1d_flush: bool,
    pub verw: bool,
    pub rsb_fill: bool,
    pub bhi: Bhi,
}

/// What hv's IA32_SPEC_CTRL can hold, given the CPUs seen so far: it's one value on every CPU, so
/// that hv's NMI handler can restore it anywhere. It exists if every CPU has the MSR, and sets IBRS
/// if every CPU has enhanced IBRS, and BHI_DIS_S if every CPU has BHI_CTRL. hv's value is what the
/// CPUs that have the MSR can hold (`shared`).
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

    /// IA32_ARCH_CAPABILITIES as hv reads it: 0 where CPUID says it doesn't exist.
    pub open spec fn caps(self) -> u64 {
        if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
            self.arch_capabilities
        } else {
            0
        }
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

    /// The mitigations for this CPU: IBPB and the L1D flush where the CPU has them and, for the
    /// flush, L1TF affects it; VERW where it clears something that can leak; the RSB fill always;
    /// and BHI_DIS_S, else a branch-history clear, unless BHI doesn't affect the CPU. Intel
    /// enumerates IBPB in leaf 7 and AMD in leaf 80000008H.
    pub fn choose(self) -> (m: Mitigations)
        ensures
            m.ibpb == (self.leaf7_edx & IBRS_IBPB != 0 || self.leaf8000_0008_ebx & AMD_IBPB != 0),
            m.l1d_flush == (self.leaf7_edx & L1D_FLUSH != 0 && self.caps() & RDCL_NO == 0
                && self.caps() & SKIP_L1DFL_VMENTRY == 0),
            m.verw == self.verw_clears(),
            m.rsb_fill,
            m.bhi == if self.caps() & BHI_NO != 0 {
                Bhi::None
            } else if self.leaf7_2_edx & BHI_CTRL != 0 {
                Bhi::DisableS
            } else {
                Bhi::Clear
            },
    {
        let caps = if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
            self.arch_capabilities
        } else {
            0
        };
        let mmio = caps & MMIO_NO != MMIO_NO;
        let buffers = caps & MDS_NO == 0 || caps & TAA_NO == 0 || mmio;
        let verw = (self.leaf7_edx & MD_CLEAR != 0 && buffers) || (caps & FB_CLEAR != 0 && mmio)
            || (caps & RFDS_CLEAR != 0 && caps & RFDS_NO == 0);
        let bhi = if caps & BHI_NO != 0 {
            Bhi::None
        } else if self.leaf7_2_edx & BHI_CTRL != 0 {
            Bhi::DisableS
        } else {
            Bhi::Clear
        };
        Mitigations {
            ibpb: self.leaf7_edx & IBRS_IBPB != 0 || self.leaf8000_0008_ebx & AMD_IBPB != 0,
            l1d_flush: self.leaf7_edx & L1D_FLUSH != 0 && caps & RDCL_NO == 0 && caps
                & SKIP_L1DFL_VMENTRY == 0,
            verw,
            rsb_fill: true,
            bhi,
        }
    }
}

impl SpecCtrl {
    /// Before any CPU is seen: every feature, as far as anything says.
    pub const ANY: SpecCtrl = SpecCtrl { msr: true, ibrs: true, bhi_dis_s: true };

    /// CPU `e` has every control that the value sets: the MSR, enhanced IBRS for IBRS, and
    /// BHI_CTRL for BHI_DIS_S. Only such a CPU can hold hv's value.
    pub open spec fn admits(self, e: Enumerated) -> bool {
        &&& self.msr ==> e.has_spec_ctrl()
        &&& self.ibrs ==> e.caps() & IBRS_ALL != 0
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
            r.ibrs == (self.ibrs && e.caps() & IBRS_ALL != 0),
            r.bhi_dis_s == (self.bhi_dis_s && e.leaf7_2_edx & BHI_CTRL != 0),
            r.admits(e),
            forall|f: Enumerated| self.admits(f) ==> #[trigger] r.admits(f),
    {
        let caps = if e.leaf7_edx & ARCH_CAPABILITIES != 0 {
            e.arch_capabilities
        } else {
            0
        };
        SpecCtrl {
            msr: self.msr && e.has_spec_ctrl(),
            ibrs: self.ibrs && caps & IBRS_ALL != 0,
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
        let caps = if e.leaf7_edx & ARCH_CAPABILITIES != 0 {
            e.arch_capabilities
        } else {
            0
        };
        let msr = e.has_spec_ctrl();
        (!self.msr || msr) && (!self.ibrs || caps & IBRS_ALL != 0) && (!self.bhi_dis_s
            || e.leaf7_2_edx & BHI_CTRL != 0) && (self.msr || !msr)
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
