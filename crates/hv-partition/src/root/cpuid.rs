// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's CPUID view (docs/architecture/root-partition.md): the CPU's own results, minus VMX
//! and SVM, SMX and SKINIT, the hypervisor bit, the features that hv can't support for the root,
//! and those whose MSRs, or MSR bits, hv denies the root. In the hypervisor range, hv's discovery
//! leaves (hv-abi) answer instead. `spec::view` gives the reasons; bit names follow the SDM, Vol.
//! 2A, CPUID, and AMD's own bits the APM.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// CPUID.01H:ECX bits: DTES64, MONITOR, DS-CPL, VMX, SMX, silicon debug (SDBG), direct cache
/// access (DCA), the TSC-deadline timer, OSXSAVE, and the hypervisor bit.
pub const DTES64: u32 = 1 << 2;

pub const MONITOR: u32 = 1 << 3;

pub const DS_CPL: u32 = 1 << 4;

pub const VMX: u32 = 1 << 5;

pub const SMX: u32 = 1 << 6;

pub const SDBG: u32 = 1 << 11;

pub const DCA: u32 = 1 << 18;

pub const TSC_DEADLINE: u32 = 1 << 24;

pub const OSXSAVE: u32 = 1 << 27;

pub const HYPERVISOR: u32 = 1 << 31;

/// CPUID.01H:EDX[21]: the debug store.
pub const DS: u32 = 1 << 21;

/// CPUID.06H:EAX bits: hardware duty cycling (HDC), fast IA32_HWP_REQUEST access, the hardware
/// feedback interface (HFI), Intel Thread Director, and HFI's initialization table.
pub const HDC: u32 = 1 << 13;

pub const FAST_HWP_REQUEST: u32 = 1 << 18;

pub const HFI: u32 = 1 << 19;

pub const THREAD_DIRECTOR: u32 = 1 << 23;

pub const HFI_INIT_TABLE: u32 = 1 << 25;

/// CPUID.06H:ECX[15:8]: the number of Thread Director classes.
pub const THREAD_DIRECTOR_CLASSES: u32 = 0xff << 8;

/// CPUID.(EAX=07H,ECX=0):EBX bits: IA32_TSC_ADJUST, SGX, INVPCID, RDT monitoring, MPX, RDT
/// allocation, RDSEED, and Intel Processor Trace.
pub const TSC_ADJUST: u32 = 1 << 1;

pub const SGX: u32 = 1 << 2;

pub const INVPCID: u32 = 1 << 10;

pub const RDT_M: u32 = 1 << 12;

pub const MPX: u32 = 1 << 14;

pub const RDT_A: u32 = 1 << 15;

pub const RDSEED: u32 = 1 << 18;

pub const PT: u32 = 1 << 25;

/// CPUID.(EAX=07H,ECX=0):ECX bits: OSPKE, WAITPKG (UMONITOR, UMWAIT, and TPAUSE), CET's shadow
/// stacks (CET_SS), RDPID, bus-lock detection, ENQCMD, and SGX launch control.
pub const OSPKE: u32 = 1 << 4;

pub const WAITPKG: u32 = 1 << 5;

pub const CET_SS: u32 = 1 << 7;

pub const RDPID: u32 = 1 << 22;

pub const BUS_LOCK_DETECT: u32 = 1 << 24;

pub const ENQCMD: u32 = 1 << 29;

pub const SGX_LC: u32 = 1 << 30;

/// CPUID.(EAX=07H,ECX=0):EDX bits: user interrupts, TSX force-abort, PCONFIG, architectural LBRs,
/// CET's indirect-branch tracking (CET_IBT), and IA32_ARCH_CAPABILITIES.
pub const UINTR: u32 = 1 << 5;

pub const TSX_FORCE_ABORT: u32 = 1 << 13;

pub const PCONFIG: u32 = 1 << 18;

pub const ARCH_LBR: u32 = 1 << 19;

pub const CET_IBT: u32 = 1 << 20;

pub const ARCH_CAPABILITIES: u32 = 1 << 29;

/// CPUID.(EAX=07H,ECX=1): EAX[8] ARCH_PERFMON_EXT, which enumerates leaf 23H, EAX[17] FRED, EAX[22]
/// HRESET, and EAX[27] MSRLIST (RDMSRLIST and WRMSRLIST); EBX[0] the protected processor inventory
/// number (PPIN), and EBX[1] PBNDKB, of total storage encryption; ECX[0] and ECX[1] asymmetric RDT
/// monitoring and allocation, which enumerate leaves 27H and 28H, ECX[5] MSR_IMM, the immediate
/// forms of RDMSR and WRMSRNS, and ECX[8] SOC_CAPABILITIES, the MSR IA32_SOC_CAPABILITIES; and
/// EDX[13] UINTR_MSRS, reserved but in the SDM's Vol. 4, Table 2-2, which ties the user interrupts'
/// MSRs to it (until June 2026, Intel's extensions reference gave it to user-timer events, whose
/// MSR, 1B00H, hv refuses too), EDX[15] USER_MSR (URDMSR and UWRMSR), EDX[21] APX, and EDX[24]
/// SLSM, static lockstep.
pub const ARCH_PERFMON_EXT: u32 = 1 << 8;

pub const FRED: u32 = 1 << 17;

pub const HRESET: u32 = 1 << 22;

pub const MSRLIST: u32 = 1 << 27;

pub const PPIN: u32 = 1 << 0;

pub const PBNDKB: u32 = 1 << 1;

pub const RDT_M_ASYM: u32 = 1 << 0;

pub const RDT_A_ASYM: u32 = 1 << 1;

pub const MSR_IMM: u32 = 1 << 5;

pub const SOC_CAPABILITIES: u32 = 1 << 8;

pub const UINTR_MSRS: u32 = 1 << 13;

pub const USER_MSR: u32 = 1 << 15;

pub const APX: u32 = 1 << 21;

pub const SLSM: u32 = 1 << 24;

/// CPUID.(EAX=07H,ECX=1):EDX[18]: CET's supervisor shadow stacks (CET_SSS).
pub const CET_SSS: u32 = 1 << 18;

/// CPUID.(EAX=07H,ECX=1):EDX[23]: MWAIT, even where `MONITOR` is clear.
pub const MWAIT: u32 = 1 << 23;

/// CPUID.0AH, performance monitoring: the most that the root sees, which is what its MSR policy
/// serves. Version 5 (EAX[7:0]), since version 6 gives the counters new MSRs, from 1900H on; 8
/// general counters (EAX[15:8]); and fixed counters 0 to 3, a bitmap in ECX and a count in EDX[4:0].
pub const PMU_VERSION: u32 = 5;

pub const PMU_GENERAL: u32 = 8;

pub const PMU_FIXED: u32 = 4;

pub const PMU_FIXED_MASK: u32 = 0xf;

/// CPUID.(EAX=0DH,ECX=1):EAX[3]: XSAVES and XRSTORS.
pub const XSAVES: u32 = 1 << 3;

/// The XSAVE state components that the root may see, as bits of XCR0 (CPUID.(EAX=0DH,ECX=0):EAX)
/// and of IA32_XSS (CPUID.(EAX=0DH,ECX=1):ECX): x87, SSE, AVX, AVX-512's opmask, ZMM_Hi256, and
/// Hi16_ZMM, PKRU, and AMX's TILECFG and TILEDATA (bits 0 to 2, 5 to 7, 9, 17, and 18); and CET's
/// user and supervisor states and HWP's (bits 11, 12, and 16), whose MSRs are native to the root.
/// The others stay hidden: MPX's, whose IA32_BNDCFGS is denied; those whose XRSTORS would load
/// denied MSRs (Processor Trace, PASID, HDC, user interrupts, and architectural LBRs); and any
/// later one, such as APX's, whose XSETBV rules hv doesn't model.
pub const XCR0_VISIBLE: u32 = 0x6_02e7;

pub const XSS_VISIBLE: u32 = 0x1_1800;

/// IA32_XSS's CET states, user and supervisor (bits 11 and 12).
pub const XSS_CET: u32 = 0x1800;

/// CPUID.19H:EBX[4]: Key Locker's IWKey backup.
pub const IWKEY_BACKUP: u32 = 1 << 4;

/// CPUID.80000001H:EDX[27]: RDTSCP.
pub const RDTSCP: u32 = 1 << 27;

/// CPUID.80000001H:ECX bits of AMD's, which Intel's processors leave clear (APM, Vol. 3, E.4.2):
/// SVM, SKINIT (SVM's secure launch, as SMX is Intel's), and MONITORX (MONITORX and MWAITX).
pub const SVM: u32 = 1 << 2;

pub const SKINIT: u32 = 1 << 12;

pub const MONITORX: u32 = 1 << 29;

/// The CPUID.80000001H:ECX bits of AMD's features whose MSRs the root's MSR policy denies: OSVW
/// (bit 9), IBS (10), the watchdog timer (13), LWP (15), NodeId (19), the data-fabric and LLC
/// counters (24 and 28), the breakpoint address masks (DataBkptExt, 26, and AddrMaskExt, 30), and
/// PerfTsc (27).
pub const EXT1_ECX_MSRS: u32 = 0x5d08_a600;

/// CPUID.80000007H bits of AMD's whose MSRs the root's MSR policy denies: in EBX, hardware asserts
/// (HWA, bit 2) and the MCA query MSRs (15), and in EDX, ProcFeedbackInterface (11) and
/// ProcPowerReporting (12).
pub const EXT7_EBX_HIDDEN: u32 = 0x8004;

pub const EXT7_EDX_HIDDEN: u32 = 0x1800;

/// CPUID.80000008H:EBX bits of AMD's, which Intel's processors leave clear: INVLPGB and TLBSYNC,
/// INVLPGB's nested pages, and RDPRU.
pub const INVLPGB: u32 = 1 << 3;

pub const INVLPGB_NESTED: u32 = 1 << 21;

pub const RDPRU: u32 = 1 << 4;

/// The CPUID.80000008H:EBX bits of AMD's features that only an IA32_EFER bit turns on, which hv
/// doesn't let the root set: MCOMMIT (EFER bit 17), and interruptible WBINVD and WBNOINVD (18).
pub const MCOMMIT: u32 = 1 << 8;

pub const INT_WBINVD: u32 = 1 << 13;

/// The CPUID.80000008H:EBX bits of AMD's features whose MSRs the root's MSR policy denies, or
/// whose MSR bits it doesn't let the root change: IRPERF (InstRetCntMsr, bit 1), QoS's bandwidth
/// enforcement (6), PPIN (23), SSBD through VIRT_SPEC_CTRL (25), and branch sampling (31).
pub const EXT8_EBX_MSRS: u32 = 0x8280_0042;

/// CPUID.80000021H bits of AMD's features whose MSRs, or MSR bits, hv denies the root. In EAX:
/// Upper Address Ignore (bit 7, IA32_EFER bit 20) and its Version 2 (26, IA32_EFER bits 22 and 23,
/// AMD's publication 69207), the prefetch control (13), CPUID faulting (CpuidUserDis, 17), the
/// FP512 downgrade (21), workload classification (22), and the SRSO fix in BP_CFG (31). In ECX: the
/// thread's patch level (3, MSR C001_0023H), and the report of one FP width for every core
/// (SameFpWidthReporting, 10, an HWCR bit).
pub const EXT21_EAX_HIDDEN: u32 = 0x8462_2080;

pub const EXT21_ECX_HIDDEN: u32 = 0x408;

/// CPUID.80000022H: EAX's LBR stack (bit 1) and its freeze on counter overflow (2), whose MSRs the
/// root's MSR policy denies; and EBX's fields that the root sees, the number of core counters
/// (bits 3:0), without the LBR stack's size or the data-fabric and memory controllers' counters.
/// ECX, the mask of the memory controllers that have counters, reads as zero with them.
pub const EXT22_EAX_HIDDEN: u32 = 0x6;

pub const EXT22_EBX_VISIBLE: u32 = 0xf;

/// CR4.OSXSAVE and CR4.PKE.
pub const CR4_OSXSAVE: u64 = 1 << 18;

pub const CR4_PKE: u64 = 1 << 22;

/// The bits that the root never sees, by leaf and register.
pub const LEAF1_ECX_HIDDEN: u32 = DTES64 | DS_CPL | VMX | SMX | SDBG | DCA | HYPERVISOR;

pub const LEAF6_EAX_HIDDEN: u32 = HDC | FAST_HWP_REQUEST | HFI | THREAD_DIRECTOR | HFI_INIT_TABLE;

pub const LEAF7_EBX_HIDDEN: u32 = SGX | RDT_M | MPX | RDT_A | PT;

pub const LEAF7_ECX_HIDDEN: u32 = BUS_LOCK_DETECT | ENQCMD | SGX_LC;

pub const LEAF7_EDX_HIDDEN: u32 = UINTR | TSX_FORCE_ABORT | PCONFIG | ARCH_LBR;

pub const LEAF7_1_EAX_HIDDEN: u32 = ARCH_PERFMON_EXT | FRED | HRESET | MSRLIST;

pub const LEAF7_1_EBX_HIDDEN: u32 = PPIN | PBNDKB;

pub const LEAF7_1_ECX_HIDDEN: u32 = RDT_M_ASYM | RDT_A_ASYM | MSR_IMM | SOC_CAPABILITIES;

pub const LEAF7_1_EDX_HIDDEN: u32 = UINTR_MSRS | USER_MSR | APX | SLSM;

pub const EXT1_ECX_HIDDEN: u32 = SVM | SKINIT | MONITORX | EXT1_ECX_MSRS;

pub const EXT8_EBX_HIDDEN: u32 = INVLPGB | INVLPGB_NESTED | RDPRU | MCOMMIT | INT_WBINVD
    | EXT8_EBX_MSRS;

/// CPUID's results.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Regs {
    pub eax: u32,
    pub ebx: u32,
    pub ecx: u32,
    pub edx: u32,
}

/// The physical-address bits that the root's identity tables map, with their four levels (hv-ept's
/// `GPA_END`).
pub const ADDRESS_BITS: u32 = 48;

/// What the root's view depends on besides the CPU's own results.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// MONITOR and MWAIT exit unconditionally, as nested VMX forces.
    pub hide_monitor: bool,
    /// The root can execute RDTSCP and RDPID; INVPCID; XSAVES and XRSTORS; and UMONITOR, UMWAIT,
    /// and TPAUSE: the backend enables them (hv-virt's `Caps::native`).
    pub rdtscp: bool,
    pub invpcid: bool,
    pub xsaves: bool,
    pub user_wait: bool,
    /// CET is hidden, with its IA32_XSS states, because the backend doesn't switch CET's state (SVM
    /// in v0).
    pub hide_cet: bool,
    /// The TSC-deadline timer and IA32_TSC_ADJUST are hidden, because the vendor's MSR table
    /// denies IA32_TSC_DEADLINE and IA32_TSC_ADJUST: AMD's. Its processors have no such timer, and
    /// have IA32_TSC_ADJUST only from Zen 5 on, though another hypervisor's virtual CPU may report
    /// both on any of them, as KVM's does.
    pub hide_tsc_msrs: bool,
    /// RDSEED is hidden, because on some CPU it may report success for a number that isn't random
    /// (hv-vp's `Enumerated::rdseed_broken`).
    pub hide_rdseed: bool,
    /// The root sees at most `ADDRESS_BITS` physical-address bits: SVM's nested walk may take an
    /// address past them for the one that its low bits name (hv-hwspec's `svm::npt`), so the root
    /// must use none. Under VMX, such an address faults, and Linux takes TME-MK's key-ID bits off
    /// the width that it sees, so the root sees the CPU's.
    pub cap_addresses: bool,
    /// For each topology level type, 1 (SMT) to 6 (die group), the number of the root's logical
    /// processors in this CPU's domain at that level, or 0 to keep the CPU's own count.
    pub topology: [u16; 6],
    /// Likewise for each level type of AMD's extended topology leaf 8000_0026H, 1 (core) to 4
    /// (socket).
    pub ext_topology: [u16; 4],
}

/// Whether CPUID leaf `leaf` is in the hypervisor range, which hv's discovery leaves answer.
pub fn hypervisor_leaf(leaf: u32) -> (r: bool)
    ensures
        r == spec::hypervisor_leaf(leaf),
{
    proof {
        proofs::lemma_hypervisor_leaf(leaf);
    }
    leaf >> 28 == 4
}

/// What CPUID leaf `leaf`, subleaf `subleaf`, returns to the root on a CPU whose own results are
/// `native`, while the root's CR4 is `cr4`. hv executes CPUID on the CPU that the root VP runs
/// on, with the root's XCR0 and IA32_XSS in place, so `native` carries the root's APIC IDs and
/// XSAVE sizes. hv's discovery leaves answer the hypervisor range, so the view is zeros there:
/// the CPU's own leaves in that range, an outer hypervisor's under nesting, never reach the root.
pub fn view(leaf: u32, subleaf: u32, native: Regs, cr4: u64, config: Config) -> (r: Regs)
    ensures
        r == spec::view(leaf, subleaf, native, cr4, config),
{
    let c = config;
    if zeroed(leaf, subleaf, &c) {
        Regs { eax: 0, ebx: 0, ecx: 0, edx: 0 }
    } else if leaf == 1 {
        let monitor_hidden = if c.hide_monitor {
            MONITOR
        } else {
            0
        };
        let deadline_hidden = if c.hide_tsc_msrs {
            TSC_DEADLINE
        } else {
            0
        };
        let hidden = LEAF1_ECX_HIDDEN | monitor_hidden | deadline_hidden;
        let ecx = set_bits(native.ecx & !hidden, OSXSAVE, cr4 & CR4_OSXSAVE != 0);
        Regs { ecx, edx: native.edx & !DS, ..native }
    } else if leaf == 6 {
        // EDX is all the hardware feedback interface's enumeration: its capabilities, its table's
        // size, and this CPU's row in it.
        let eax = native.eax & !LEAF6_EAX_HIDDEN;
        Regs { eax, ecx: native.ecx & !THREAD_DIRECTOR_CLASSES, edx: 0, ..native }
    } else if leaf == 7 && subleaf == 0 {
        let invpcid_hidden = if c.invpcid {
            0
        } else {
            INVPCID
        };
        let adjust_hidden = if c.hide_tsc_msrs {
            TSC_ADJUST
        } else {
            0
        };
        let rdseed_hidden = if c.hide_rdseed {
            RDSEED
        } else {
            0
        };
        let ebx_hidden = LEAF7_EBX_HIDDEN | invpcid_hidden | adjust_hidden | rdseed_hidden;
        let wait_hidden = if c.user_wait {
            0
        } else {
            WAITPKG
        };
        let rdpid_hidden = if c.rdtscp {
            0
        } else {
            RDPID
        };
        let (ss_hidden, ibt_hidden) = if c.hide_cet {
            (CET_SS, CET_IBT)
        } else {
            (0, 0)
        };
        let ecx_hidden = LEAF7_ECX_HIDDEN | wait_hidden | rdpid_hidden | ss_hidden;
        let ecx = set_bits(native.ecx & !ecx_hidden, OSPKE, cr4 & CR4_PKE != 0);
        let edx = (native.edx & !(LEAF7_EDX_HIDDEN | ibt_hidden)) | ARCH_CAPABILITIES;
        Regs { ebx: native.ebx & !ebx_hidden, ecx, edx, ..native }
    } else if leaf == 7 && subleaf == 1 {
        let eax = native.eax & !LEAF7_1_EAX_HIDDEN;
        let sss_hidden = if c.hide_cet {
            CET_SSS
        } else {
            0
        };
        let mwait_hidden = if c.hide_monitor {
            MWAIT
        } else {
            0
        };
        let edx = native.edx & !(LEAF7_1_EDX_HIDDEN | sss_hidden | mwait_hidden);
        let (ebx, ecx) = (native.ebx & !LEAF7_1_EBX_HIDDEN, native.ecx & !LEAF7_1_ECX_HIDDEN);
        Regs { eax, ebx, ecx, edx }
    } else if leaf == 0xa {
        let version = at_most(native.eax & 0xff, PMU_VERSION);
        let general = at_most((native.eax >> 8) & 0xff, PMU_GENERAL);
        let eax = (native.eax & 0xffff_0000) | (general << 8) | version;
        let edx = (native.edx & !0x1f) | at_most(native.edx & 0x1f, PMU_FIXED);
        Regs { eax, ecx: native.ecx & PMU_FIXED_MASK, edx, ..native }
    } else if leaf == 0xd && subleaf == 0 {
        Regs { eax: native.eax & XCR0_VISIBLE, edx: 0, ..native }
    } else if leaf == 0xd && subleaf == 1 {
        if c.xsaves {
            Regs { ecx: native.ecx & xss_visible(&c), edx: 0, ..native }
        } else {
            Regs { eax: native.eax & !XSAVES, ecx: 0, edx: 0, ..native }
        }
    } else if leaf == 0x19 {
        Regs { ebx: native.ebx & !IWKEY_BACKUP, ..native }
    } else if leaf == 0xb || leaf == 0x1f {
        let count = topology_count(&c, (native.ecx >> 8) & 0xff);
        if count != 0 {
            Regs { ebx: (native.ebx & 0xffff_0000) | count as u32, ..native }
        } else {
            native
        }
    } else if leaf == 0x8000_0026 {
        let count = ext_topology_count(&c, (native.ecx >> 8) & 0xff);
        if count != 0 {
            Regs { ebx: (native.ebx & 0xffff_0000) | count as u32, ..native }
        } else {
            native
        }
    } else if leaf == 0x8000_0001 {
        let edx_hidden = if c.rdtscp {
            0
        } else {
            RDTSCP
        };
        Regs { ecx: native.ecx & !EXT1_ECX_HIDDEN, edx: native.edx & !edx_hidden, ..native }
    } else if leaf == 0x8000_0007 {
        Regs { ebx: native.ebx & !EXT7_EBX_HIDDEN, edx: native.edx & !EXT7_EDX_HIDDEN, ..native }
    } else if leaf == 0x8000_0008 {
        let eax = address_sizes(native.eax, &c);
        Regs { eax, ebx: native.ebx & !EXT8_EBX_HIDDEN, ..native }
    } else if leaf == 0x8000_0021 {
        Regs { eax: native.eax & !EXT21_EAX_HIDDEN, ecx: native.ecx & !EXT21_ECX_HIDDEN, ..native }
    } else if leaf == 0x8000_0022 {
        let ebx = native.ebx & EXT22_EBX_VISIBLE;
        Regs { eax: native.eax & !EXT22_EAX_HIDDEN, ebx, ecx: 0, ..native }
    } else {
        native
    }
}

fn set_bits(value: u32, mask: u32, on: bool) -> (r: u32)
    ensures
        r == spec::set_bits(value, mask, on),
{
    if on {
        value | mask
    } else {
        value & !mask
    }
}

fn address_sizes(eax: u32, c: &Config) -> (r: u32)
    ensures
        r == spec::address_sizes(eax, *c),
{
    if c.cap_addresses && eax & 0xff > ADDRESS_BITS {
        (eax & !0xff) | ADDRESS_BITS
    } else {
        eax
    }
}

fn xss_visible(c: &Config) -> (r: u32)
    ensures
        r == spec::xss_visible(*c),
{
    if c.hide_cet {
        XSS_VISIBLE & !XSS_CET
    } else {
        XSS_VISIBLE
    }
}

fn zeroed(leaf: u32, subleaf: u32, c: &Config) -> (r: bool)
    ensures
        r == spec::zeroed(leaf, subleaf, *c),
{
    let monitor = leaf == 5 && c.hide_monitor;
    let visible = if c.xsaves {
        XCR0_VISIBLE | xss_visible(c)
    } else {
        XCR0_VISIBLE
    };
    let state = leaf == 0xd && subleaf >= 2 && (subleaf >= 32 || visible & (1u32 << subleaf) == 0);
    let features = leaf == 9 || leaf == 0xf || leaf == 0x10 || leaf == 0x12 || leaf == 0x14 || leaf
        == 0x1b || leaf == 0x1c || leaf == 0x20 || leaf == 0x23 || leaf == 0x27 || leaf == 0x28
        || leaf == 0x8000_000a || leaf == 0x8000_001b || leaf == 0x8000_001c || leaf == 0x8000_001f
        || leaf == 0x8000_0020 || leaf == 0x8000_0023 || leaf == 0x8000_0025;
    hypervisor_leaf(leaf) || monitor || state || features
}

fn topology_count(c: &Config, level_type: u32) -> (n: u16)
    ensures
        n == spec::topology_count(*c, level_type),
{
    if level_type != 0 && level_type <= 6 {
        c.topology[(level_type - 1) as usize]
    } else {
        0
    }
}

fn ext_topology_count(c: &Config, level_type: u32) -> (n: u16)
    ensures
        n == spec::ext_topology_count(*c, level_type),
{
    if level_type != 0 && level_type <= 4 {
        c.ext_topology[(level_type - 1) as usize]
    } else {
        0
    }
}

fn at_most(n: u32, max: u32) -> (r: u32)
    ensures
        r == spec::at_most(n, max),
{
    if n <= max {
        n
    } else {
        max
    }
}

} // verus!
