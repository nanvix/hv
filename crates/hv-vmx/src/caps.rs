// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VMX capability discovery: what the processor's VMX implementation offers (the capability MSRs,
//! SDM Vol. 3D Appendix A, and the CPUID facts that VM-entry checks depend on), and whether hv can
//! run on it.
//!
//! hv requires what its VMCSs use and treats every other feature as optional. It accepts a
//! processor that forces controls on, as long as hv's VMCSs can carry them. It also requires the
//! bits that VMX operation fixes in CR0 and CR4 to let a guest run in real mode, as RESET, INIT, and
//! a new VP start one, and to let MOV to CR0 and LMSW set MP, EM, TS, WP, and AM, as the root's
//! mode switches may (`spec::fixed_ok`): Intel's processors and nested VMX fix only PE, NE, and PG
//! in CR0, and VMXE in CR4, to 1. Nested VMX under QEMU/WHPX (docs/nested-probe.md) passes: it
//! forces HLT, MWAIT, and MONITOR exiting on, and it has no VMX-preemption timer, no wait-for-SIPI
//! activity state, no APIC virtualization, VMCS shadowing, PML, or WBINVD exiting, and only
//! write-back EPT paging structures. A processor without the TRUE capability MSRs
//! (IA32_VMX_BASIC[55]) forces CR3-load and CR3-store exiting on, which hv doesn't handle, so hv
//! refuses it.
//!
//! Where firmware turned on memory encryption with several keys (TME-MK), the top bits of a
//! physical address choose the key, and only the bits below them address memory, so each frame has
//! an address for every key. Discovery counts all of those bits (`spec::keyid_bits`), and hv's
//! physical-address width leaves them out (`Caps::offer`), so that one address of each frame, with
//! key ID 0, is all that hv maps. VM-entry checks see fewer: MAXPHYADDR shrinks by the bits that
//! TDX reserves alone (hv-hwspec's `VmxCaps::tme_keyid_bits`).
//!
//! Discovery also reports whether the processor is immune to iTLB multihit (CVE-2018-12207), a
//! machine check when a guest executes from a page whose size the paging structures change. On a
//! processor that isn't, hv backs a child's large pages with 4 KiB EPT entries instead of 2 MiB
//! ones (owner decision, 2026-12-02), as it does where EPT has no 2-MByte pages.

use hv_hwspec::vmx::caps::VmxCaps;
use vstd::prelude::*;

use crate::bits::bit;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What discovery reads: the VMX capability MSRs, and the CPUID registers whose bits VM-entry
/// checks depend on. An MSR that the processor doesn't enumerate reads as 0 here, as does a CPUID
/// leaf above the processor's maximum.
#[derive(Clone, Copy, Debug)]
pub struct Raw {
    /// CPUID.01H:ECX, whose bit 5 enumerates VMX.
    pub cpuid_1_ecx: u32,
    /// CPUID.(EAX=07H,ECX=0):EBX, whose bit 2 enumerates SGX and bit 11 RTM.
    pub cpuid_7_ebx: u32,
    /// CPUID.(EAX=07H,ECX=0):EDX, whose bit 29 enumerates IA32_ARCH_CAPABILITIES.
    pub cpuid_7_edx: u32,
    /// CPUID.(EAX=07H,ECX=1):EAX, whose bit 26 enumerates linear-address masking.
    pub cpuid_7_1_eax: u32,
    /// CPUID.80000001H:EDX, whose bit 20 enumerates execute-disable (IA32_EFER.NXE).
    pub cpuid_80000001_edx: u32,
    /// CPUID.80000008H:EAX: MAXPHYADDR in bits 7:0, and the linear-address width in bits 15:8.
    pub cpuid_80000008_eax: u32,
    /// IA32_TME_ACTIVATE, where CPUID.(EAX=07H,ECX=0):ECX[13] enumerates TME.
    pub tme_activate: u64,
    /// IA32_ARCH_CAPABILITIES (10AH), where CPUID.(EAX=07H,ECX=0):EDX[29] enumerates it. Its bit 6
    /// is PSCHANGE_MC_NO.
    pub arch_capabilities: u64,
    /// IA32_VMX_BASIC.
    pub basic: u64,
    /// IA32_VMX_PINBASED_CTLS, IA32_VMX_PROCBASED_CTLS, IA32_VMX_EXIT_CTLS, and
    /// IA32_VMX_ENTRY_CTLS.
    pub controls: Controls,
    /// Their TRUE variants (IA32_VMX_TRUE_PINBASED_CTLS and so on), where IA32_VMX_BASIC[55] is 1.
    pub true_controls: Controls,
    /// IA32_VMX_PROCBASED_CTLS2, where the primary controls allow "activate secondary controls".
    pub procbased2: u64,
    /// IA32_VMX_EPT_VPID_CAP, where the secondary controls allow "enable EPT" or "enable VPID".
    pub ept_vpid_cap: u64,
    /// IA32_VMX_MISC.
    pub misc: u64,
    /// IA32_VMX_CR0_FIXED0, IA32_VMX_CR0_FIXED1, IA32_VMX_CR4_FIXED0, and IA32_VMX_CR4_FIXED1.
    pub cr0_fixed0: u64,
    pub cr0_fixed1: u64,
    pub cr4_fixed0: u64,
    pub cr4_fixed1: u64,
    /// The bits of `DEBUGCTL_FREEZES` that the processor took when hv tried them (`cpu::prepare`),
    /// or 0 where hv didn't try them.
    pub debugctl_freezes: u64,
}

/// The capability MSRs of the pin-based, primary processor-based, VM-exit, and VM-entry controls.
#[derive(Clone, Copy, Debug)]
pub struct Controls {
    pub pinbased: u64,
    pub procbased: u64,
    pub exit: u64,
    pub entry: u64,
}

/// The pin-based VM-execution controls that hv's VMCSs may set (Table 27-5): external-interrupt
/// exiting (bit 0), NMI exiting (3), and virtual NMIs (5).
pub const PIN_USED: u64 = 0x29;

/// The pin-based controls that a processor may force on: the ones hv may set, and the reserved
/// bits 1, 2, and 4, which are 1 by default (A.2).
pub const PIN_FORCEABLE: u64 = 0x3f;

/// The primary processor-based VM-execution controls that hv's VMCSs may set (Table 27-6):
/// interrupt-window exiting (bit 2), use TSC offsetting (3), HLT exiting (7), MWAIT exiting (10),
/// RDPMC exiting (11), CR8-load and CR8-store exiting (19, 20), NMI-window exiting (22), use I/O
/// bitmaps (25), use MSR bitmaps (28), MONITOR exiting (29), and activate secondary controls (31).
pub const PROC_USED: u64 = 0xb258_0c8c;

/// The primary controls that a processor may force on: the reserved bits 1, 4 to 6, 8, 13, 14,
/// and 26, which are 1 by default; the exits that hv handles in every VMCS (HLT, MWAIT, MONITOR,
/// and PAUSE exiting, bit 30); and the bitmaps and secondary controls, which hv always sets. The
/// window exits aren't: hv turns them on only while an event waits.
pub const PROC_FORCEABLE: u64 = 0xf600_65f2;

/// The secondary processor-based VM-execution controls that hv's VMCSs set (Table 27-7): enable
/// EPT (bit 1), enable VPID (5), and unrestricted guest (7). A processor may force only these on.
pub const PROC2_USED: u64 = 0xa2;

/// The secondary controls that let guests execute instructions natively, which would raise #UD
/// in VMX non-root operation without them (Table 27-7): enable RDTSCP (bit 3), enable INVPCID
/// (12), enable XSAVES/XRSTORS (20), and enable user wait and pause (26). hv's VMCSs set the ones
/// that the processor allows, and hv-virt's capabilities report them (`Caps::offer`), but a
/// child's VMCS leaves user wait and pause off (`PROC2_USER_WAIT`).
pub const PROC2_NATIVE: u64 = 0x0410_1008;

/// Enable user wait and pause (bit 26), which a child's VMCS leaves off, so that TPAUSE, UMONITOR,
/// and UMWAIT raise #UD in a child, as on a processor without them: they would run against the
/// CPU's IA32_UMWAIT_CONTROL, which hv doesn't switch, and UMWAIT and TPAUSE report in CF whether
/// its time limit ended the wait.
pub const PROC2_USER_WAIT: u64 = 0x0400_0000;

/// Enable ENCLS exiting (bit 15), which every VMCS of hv's sets where the processor allows it, with
/// an all-ones ENCLS-exiting bitmap (`vmcs::ENCLS_EXITING`): every leaf of a guest's ENCLS then
/// exits, and hv raises #UD, as on a processor without SGX, which is what the root's CPUID and a
/// child's show (docs/architecture/root-partition.md#intercepts).
pub const PROC2_ENCLS: u64 = 0x8000;

/// The primary VM-exit controls that hv's VMCSs set (Table 27-14): save debug controls (bit 2),
/// host address-space size (9), save and load IA32_PAT (18, 19), and save and load IA32_EFER (20,
/// 21).
pub const EXIT_USED: u64 = 0x3c_0204;

/// The VM-exit controls that a processor may force on: the ones hv sets, and the reserved bits 0,
/// 1, 3 to 8, 10, 11, 13, 14, 16, and 17, which are 1 by default (A.2). Acknowledge interrupt on
/// exit (bit 15) isn't: physical interrupts stay pending at the CPU, for the root to take.
pub const EXIT_FORCEABLE: u64 = 0x3f_6fff;

/// The VM-entry controls that hv's VMCSs may set (Table 27-17): load debug controls (bit 2),
/// IA-32e mode guest (9), load IA32_PAT (14), and load IA32_EFER (15).
pub const ENTRY_USED: u64 = 0xc204;

/// The VM-entry controls that a processor may force on: the ones hv always sets, and the reserved
/// bits 0, 1, 3 to 8, and 12, which are 1 by default (A.2). IA-32e mode guest isn't: hv also enters
/// guests outside IA-32e mode, such as an AP at its SIPI vector.
pub const ENTRY_FORCEABLE: u64 = 0xd1ff;

/// The EPT and VPID capabilities that hv uses (A.10): a page-walk length of 4 (bit 6), write-back
/// paging structures (14), INVEPT (20) with its single-context (25) and all-context (26) types,
/// and INVVPID (32) with its single-context (41) and all-context (42) types.
pub const EPT_VPID_USED: u64 = 0x0601_0610_4040;

/// The IA32_DEBUGCTL bits that hv counts as supported everywhere: LBR (bit 0) and BTF (bit 1),
/// which every processor with VMX supports (SDM Vol. 3B §20.4.1). The real set is model-specific
/// and may be larger, so hv traps guest writes to IA32_DEBUGCTL and keeps them within these bits
/// and those of `DEBUGCTL_FREEZES` that the processors take.
pub const DEBUGCTL_SUPPORTED: u64 = 0x3;

/// The IA32_DEBUGCTL bits that hv counts as supported only where the processor took them when hv
/// tried them (`cpu::prepare`), since a hypervisor that runs hv may refuse them although CPUID
/// lists what they come with, as KVM does: FREEZE_LBRS_ON_PMI (bit 11), which stops the last-branch
/// records when a performance counter overflows (SDM Vol. 3B §20.4.7), and FREEZE_WHILE_SMM (bit
/// 14), which stops the performance counters in SMM (§20.4.1).
pub const DEBUGCTL_FREEZES: u64 = 0x4800;

/// FREEZE_LBRS_ON_PMI and FREEZE_WHILE_SMM, the two bits of `DEBUGCTL_FREEZES`.
pub const FREEZE_LBRS_ON_PMI: u64 = 0x800;

pub const FREEZE_WHILE_SMM: u64 = 0x4000;

/// The bits of `DEBUGCTL_FREEZES` that a processor says it has: FREEZE_LBRS_ON_PMI from version 2
/// of architectural performance monitoring on (bits 7:0 of `leaf_a_eax`, CPUID.0AH:EAX; SDM Vol. 3B
/// §20.4.7), and FREEZE_WHILE_SMM with bit 12 of `perf_capabilities`, IA32_PERF_CAPABILITIES
/// (§20.4.1).
pub fn listed_freezes(leaf_a_eax: u32, perf_capabilities: u64) -> u64 {
    let lbrs = if leaf_a_eax & 0xff >= 2 {
        FREEZE_LBRS_ON_PMI
    } else {
        0
    };
    let smm = if bit(perf_capabilities, 12) {
        FREEZE_WHILE_SMM
    } else {
        0
    };
    lbrs | smm
}

/// The CR0 bits that hv lets VMX operation fix to 1 (IA32_VMX_CR0_FIXED0, A.7): PE and PG, which
/// unrestricted guest frees, NE, and ET, which a real-mode guest of hv's sets.
pub const CR0_FIXABLE: u64 = 0x8000_0031;

/// The CR0 bits that a real-mode guest of hv's sets, which IA32_VMX_CR0_FIXED1 must let be 1: NE
/// and ET.
pub const CR0_REAL: u64 = 0x30;

/// The CR0 bits that a guest's MOV to CR0 or LMSW may set, beside those in `CR0_REAL` and those
/// that VMX operation doesn't check for an unrestricted guest (PE, NW, CD, and PG), which
/// IA32_VMX_CR0_FIXED1 must let be 1, so that the mode switches that hv completes for the root
/// pass the entry checks (hv-virt's `Processor::lemma_cr0_switch`): MP, EM, TS, WP, and AM.
pub const CR0_WRITABLE: u64 = 0x5_000e;

/// The CR4 bit that hv lets VMX operation fix to 1 (IA32_VMX_CR4_FIXED0, A.8): VMXE.
pub const CR4_FIXABLE: u64 = 0x2000;

/// The CR4 bits that a real-mode guest of hv's sets, which IA32_VMX_CR4_FIXED1 must let be 1: VMXE,
/// and MCE (bit 6), which hv keeps set in a child (hv-virt's `CHILD_MCE`).
pub const CR4_REAL: u64 = 0x2040;

/// What a processor lacks that hv needs from VMX.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Missing {
    /// CPUID doesn't enumerate VMX.
    Vmx,
    /// IA32_VMX_BASIC reports VMCS regions that hv can't use: larger than a 4-KByte frame,
    /// limited to 32-bit physical addresses, or not write-back.
    Vmcs,
    /// A control that hv sets isn't allowed, or the processor forces one on that hv's VMCSs can't
    /// carry: in the pin-based, the primary or secondary processor-based, the VM-exit, or the
    /// VM-entry controls.
    PinControls,
    ProcControls,
    SecondaryControls,
    ExitControls,
    EntryControls,
    /// An EPT or VPID capability in `EPT_VPID_USED`.
    EptVpid,
    /// VM exits don't save IA32_EFER.LMA in the "IA-32e mode guest" VM-entry control
    /// (IA32_VMX_MISC[5]).
    Misc,
    /// CPUID reports a linear-address width other than 48 or 57 bits, or a MAXPHYADDR above 52
    /// bits or not above the key-ID bits that TDX reserves; or memory encryption's key IDs leave
    /// fewer than 36 of a physical address's bits, the least that a child's EPT takes.
    AddressWidths,
    /// VMX operation fixes a CR0 or CR4 bit that a real-mode guest of hv's can't have, or that
    /// the root's mode switches may set (`spec::fixed_ok`): IA32_VMX_CR0_FIXED0 fixes to 1 a bit
    /// other than PE, ET, NE, and PG, IA32_VMX_CR0_FIXED1 fixes ET, NE, MP, EM, TS, WP, or AM to
    /// 0, IA32_VMX_CR4_FIXED0 fixes to 1 a bit other than VMXE, or IA32_VMX_CR4_FIXED1 fixes VMXE
    /// or MCE to 0.
    FixedBits,
}

/// The VMX capabilities of a processor that has everything hv needs (`spec::requirements_met`):
/// `discover` makes them.
pub struct Caps {
    pub(crate) vmx: VmxCaps,
    /// How many of a physical address's top bits choose an encryption key, not memory
    /// (`spec::keyid_bits`).
    pub(crate) keyid_bits: u64,
    pub(crate) pschange_mc_no: bool,
    /// Another hypervisor runs hv, as CPUID.01H:ECX[31] reports (`spec::hypervisor`).
    pub(crate) hypervisor: bool,
}

impl Caps {
    /// The capabilities that VM-entry checks depend on.
    pub fn vmx(&self) -> (vmx: &VmxCaps)
        ensures
            *vmx == self@,
    {
        &self.vmx
    }

    /// Whether `other`'s capabilities that VM-entry checks depend on are this processor's, but for
    /// the IA32_DEBUGCTL bits, and its key-ID bits too (`spec::keyid_bits`). hv-virt requires every
    /// CPU that runs guests to have the bootstrap processor's capabilities
    /// (`Processor::EntryCaps`), so that a VP that passes the checks on one passes them on any. The
    /// IA32_DEBUGCTL bits may differ here, because each CPU then narrows its own to the ones that
    /// all of them take (`narrow_debugctl`). The root's EPT is as wide as the bootstrap processor's
    /// key-ID bits leave it, so on a CPU with more of them, it would reach hv's memory at the
    /// addresses of another key.
    pub fn same_entry_caps(&self, other: &Caps) -> (r: bool)
        ensures
            r == (spec::with_debugctl(self@, 0) == spec::with_debugctl(other@, 0)
                && self.spec_keyid_bits() == other.spec_keyid_bits()),
    {
        let (a, b) = (&self.vmx, &other.vmx);
        a.basic == b.basic && a.pinbased == b.pinbased && a.procbased == b.procbased && a.procbased2
            == b.procbased2 && a.exit == b.exit && a.entry == b.entry && a.misc == b.misc
            && a.cr0_fixed0 == b.cr0_fixed0 && a.cr0_fixed1 == b.cr0_fixed1 && a.cr4_fixed0
            == b.cr4_fixed0 && a.cr4_fixed1 == b.cr4_fixed1 && a.ept_vpid_cap == b.ept_vpid_cap
            && a.maxphyaddr == b.maxphyaddr && a.tme_keyid_bits == b.tme_keyid_bits
            && a.linear_width == b.linear_width && a.nx == b.nx && a.lam == b.lam && a.sgx == b.sgx
            && a.rtm == b.rtm && self.keyid_bits == other.keyid_bits
    }

    /// Narrows the IA32_DEBUGCTL bits that VM-entry checks take to those in `shared`, the ones that
    /// every CPU that runs guests takes: CPUs with the same other capabilities (`same_entry_caps`)
    /// then have the same ones there too (`proofs::lemma_narrowed`).
    pub fn narrow_debugctl(&mut self, shared: u64)
        ensures
            final(self)@ == spec::narrowed(old(self)@, shared),
            final(self).spec_keyid_bits() == old(self).spec_keyid_bits(),
            final(self).spec_pschange_mc_no() == old(self).spec_pschange_mc_no(),
            final(self).spec_hypervisor() == old(self).spec_hypervisor(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            proofs::lemma_narrowed_bits(self.vmx.debugctl_supported, shared);
        }
        self.vmx.debugctl_supported &= shared;
    }

    /// Whether the processor enumerates PSCHANGE_MC_NO (`spec::pschange_mc_no`): a guest can't
    /// cause a machine check by executing from a page whose size the paging structures change, so
    /// 2 MiB EPT leaves are safe for children (iTLB multihit, CVE-2018-12207).
    pub fn pschange_mc_no(&self) -> (r: bool)
        ensures
            r == self.spec_pschange_mc_no(),
    {
        self.pschange_mc_no
    }

    /// Whether the processor allows "enable ENCLS exiting" (IA32_VMX_PROCBASED_CTLS2[47], A.3.3),
    /// which every entry then sets (`vmcs::proofs::lemma_encls`).
    pub fn encls_exiting(&self) -> (r: bool)
        ensures
            r == hv_hwspec::bits::bit(self@.procbased2, 47),
    {
        bit(self.vmx.procbased2, 47)
    }

    /// Whether a child's large page may be a single 2 MiB EPT leaf on the processor: EPT supports
    /// 2-MByte pages (IA32_VMX_EPT_VPID_CAP[16], A.10), and the processor enumerates
    /// PSCHANGE_MC_NO.
    pub fn large_leaf(&self) -> (r: bool)
        ensures
            r == self.spec_large_leaf(),
    {
        bit(self.vmx.ept_vpid_cap, 16) && self.pschange_mc_no
    }

    /// The VMCS revision identifier (IA32_VMX_BASIC[30:0]), which the VMXON region and every
    /// VMCS start with (A.1).
    pub fn revision(&self) -> (r: u32)
        ensures
            r as u64 == self@.basic & 0x7fff_ffff,
    {
        proof {
            proofs::lemma_revision(self.vmx.basic);
        }
        (self.vmx.basic & 0x7fff_ffff) as u32
    }
}

/// Whether children's large pages may be single 2 MiB EPT leaves, given the CPUs that hv adds:
/// only if every one of them allows it (`Caps::large_leaf`): its EPT supports 2-MByte pages, and it
/// enumerates PSCHANGE_MC_NO (iTLB multihit). Otherwise a child's large page is a table of 4 KiB
/// leaves, which every CPU supports. hv adds every CPU in VMX operation, as it meets their offers
/// (`offer::meet`), and publishes `allowed`.
pub struct LargeLeaves {
    pub(crate) all: bool,
    // Ghost state: plain builds erase every read of it.
    #[allow(dead_code)]
    pub(crate) seen: Ghost<Seq<bool>>,
}

impl LargeLeaves {
    /// No CPU yet.
    pub fn start() -> (r: LargeLeaves)
        ensures
            r.seen() == Seq::<bool>::empty(),
    {
        LargeLeaves { all: true, seen: Ghost(Seq::empty()) }
    }

    /// Adds `cpu`'s capabilities.
    pub fn add(&mut self, cpu: &Caps)
        ensures
            final(self).seen() == old(self).seen().push(cpu.spec_large_leaf()),
    {
        proof {
            use_type_invariant(&*self);
        }
        let b = cpu.large_leaf();
        let ghost s = self.seen@;
        proof {
            proofs::lemma_every_push(s, b);
        }
        *self = LargeLeaves { all: self.all && b, seen: Ghost(s.push(b)) };
    }

    /// Whether every CPU added allows 2 MiB leaves for children: none was added, or all were.
    pub fn allowed(&self) -> (r: bool)
        ensures
            r == spec::every(self.seen()),
    {
        proof {
            use_type_invariant(self);
        }
        self.all
    }
}

/// Fills hwspec's `VmxCaps` from `raw` (`spec::vmx_caps`).
fn vmx_caps(raw: &Raw) -> (vmx: VmxCaps)
    ensures
        vmx == spec::vmx_caps(*raw),
{
    let controls = if bit(raw.basic, 55) {
        raw.true_controls
    } else {
        raw.controls
    };
    let tme_keyid_bits = if bit(raw.tme_activate, 0) {
        (raw.tme_activate >> 36) & 0xf
    } else {
        0
    };
    let widths = raw.cpuid_80000008_eax as u64;
    VmxCaps {
        basic: raw.basic,
        pinbased: controls.pinbased,
        procbased: controls.procbased,
        procbased2: raw.procbased2,
        exit: controls.exit,
        entry: controls.entry,
        misc: raw.misc,
        cr0_fixed0: raw.cr0_fixed0,
        cr0_fixed1: raw.cr0_fixed1,
        cr4_fixed0: raw.cr4_fixed0,
        cr4_fixed1: raw.cr4_fixed1,
        ept_vpid_cap: raw.ept_vpid_cap,
        maxphyaddr: widths & 0xff,
        tme_keyid_bits,
        linear_width: (widths >> 8) & 0xff,
        nx: bit(raw.cpuid_80000001_edx as u64, 20),
        lam: bit(raw.cpuid_7_1_eax as u64, 26),
        sgx: bit(raw.cpuid_7_ebx as u64, 2),
        rtm: bit(raw.cpuid_7_ebx as u64, 11),
        debugctl_supported: DEBUGCTL_SUPPORTED | (raw.debugctl_freezes & DEBUGCTL_FREEZES),
    }
}

/// How many of a physical address's top bits choose an encryption key (`spec::keyid_bits`).
fn keyid_bits(raw: &Raw) -> (r: u64)
    ensures
        r == spec::keyid_bits(*raw),
{
    if bit(raw.tme_activate, 0) {
        let (all, tdx) = ((raw.tme_activate >> 32) & 0xf, (raw.tme_activate >> 36) & 0xf);
        if tdx <= all {
            all
        } else {
            tdx
        }
    } else {
        0
    }
}

/// `spec::controls_ok`.
fn controls_ok(msr: u64, used: u64, forceable: u64) -> (r: bool)
    ensures
        r == spec::controls_ok(msr, used, forceable),
{
    let forced = msr & 0xffff_ffff;
    let allowed = msr >> 32;
    used & !allowed == 0 && forced & !allowed == 0 && forced & !forceable == 0
}

/// Discovers the VMX capabilities of the processor that `raw` was read on, or what it lacks that hv
/// needs.
pub fn discover(raw: &Raw) -> (r: Result<Caps, Missing>)
    ensures
        r is Ok <==> spec::supported(*raw),
        r matches Ok(caps) ==> caps@ == spec::vmx_caps(*raw) && caps.spec_keyid_bits()
            == spec::keyid_bits(*raw) && caps.spec_pschange_mc_no() == spec::pschange_mc_no(*raw)
            && caps.spec_hypervisor() == spec::hypervisor(*raw),
{
    proof {
        proofs::lemma_debugctl(raw.debugctl_freezes);
    }
    let vmx = vmx_caps(raw);
    let keyid_bits = keyid_bits(raw);
    if !bit(raw.cpuid_1_ecx as u64, 5) {
        return Err(Missing::Vmx);
    }
    if (vmx.basic >> 32) & 0x1fff > 0x1000 || bit(vmx.basic, 48) || (vmx.basic >> 50) & 0xf != 6 {
        return Err(Missing::Vmcs);
    }
    if !controls_ok(vmx.pinbased, PIN_USED, PIN_FORCEABLE) {
        return Err(Missing::PinControls);
    }
    if !controls_ok(vmx.procbased, PROC_USED, PROC_FORCEABLE) {
        return Err(Missing::ProcControls);
    }
    if !controls_ok(vmx.procbased2, PROC2_USED, PROC2_USED) {
        return Err(Missing::SecondaryControls);
    }
    if !controls_ok(vmx.exit, EXIT_USED, EXIT_FORCEABLE) {
        return Err(Missing::ExitControls);
    }
    if !controls_ok(vmx.entry, ENTRY_USED, ENTRY_FORCEABLE) {
        return Err(Missing::EntryControls);
    }
    if vmx.ept_vpid_cap & EPT_VPID_USED != EPT_VPID_USED {
        return Err(Missing::EptVpid);
    }
    if !bit(vmx.misc, 5) {
        return Err(Missing::Misc);
    }
    if !(vmx.tme_keyid_bits < vmx.maxphyaddr && vmx.maxphyaddr <= 52 && (vmx.linear_width == 48
        || vmx.linear_width == 57)) {
        return Err(Missing::AddressWidths);
    }
    if keyid_bits != 0 && (vmx.maxphyaddr < 36 || keyid_bits > vmx.maxphyaddr - 36) {
        return Err(Missing::AddressWidths);
    }
    let cr0_settable = CR0_REAL | CR0_WRITABLE;
    if vmx.cr0_fixed0 & !CR0_FIXABLE != 0 || vmx.cr0_fixed1 & cr0_settable != cr0_settable
        || vmx.cr4_fixed0 & !CR4_FIXABLE != 0 || vmx.cr4_fixed1 & CR4_REAL != CR4_REAL {
        return Err(Missing::FixedBits);
    }
    Ok(
        Caps {
            vmx,
            keyid_bits,
            pschange_mc_no: bit(raw.cpuid_7_edx as u64, 29) && bit(raw.arch_capabilities, 6),
            hypervisor: bit(raw.cpuid_1_ecx as u64, 31),
        },
    )
}

} // verus!
