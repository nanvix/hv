// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::state::Backend;

verus! {

/// The x2APIC ICR, IA32_DEBUGCTL, IA32_XSS, and IA32_MISC_ENABLE (SDM Vol. 4, Table 2-2).
pub spec const IA32_X2APIC_ICR: nat = 0x830;

pub spec const IA32_DEBUGCTL: nat = 0x1d9;

pub spec const IA32_XSS: nat = 0xda0;

pub spec const IA32_MISC_ENABLE: nat = 0x1a0;

/// IA32_DEBUGCTL's BTS (bit 7): the processor stores branch records in the debug store.
pub spec const DEBUGCTL_BTS: u64 = 0x80;

/// IA32_XSS's Processor Trace state (bit 8): XRSTORS would load Processor Trace's output
/// registers.
pub spec const XSS_PT: u64 = 0x100;

/// The IA32_MISC_ENABLE bits that hv relies on: ENABLE MONITOR FSM (bit 18) and Limit CPUID
/// Maxval (bit 22), which change the CPUID results that hv reads, and XD Bit Disable (bit 34),
/// which would turn execute-disable off in hv's own page tables.
pub spec const MISC_ENABLE_PINNED: u64 = 0x4_0044_0000;

/// CR4.VMXE (bit 13), CR4.SMXE (bit 14), and CR4.UINTR (bit 25). VMX and SMX belong to hv, and
/// SENDUIPI, which CR4.UINTR enables, sends a physical notification IPI to the x2APIC ID that a
/// user posted-interrupt descriptor names, past hv's emulation of the ICR.
pub spec const CR4_CONFINED: u64 = 0x200_6000;

/// CR0.NW (bit 29). With CR0.CD set, NW stops the caches' coherency (SDM Vol. 3A, table 12-5), on
/// which the state that hv's CPUs share relies.
pub spec const CR0_CONFINED: u64 = 0x2000_0000;

/// EFER.SVME (bit 12), under SVM: SVM belongs to hv. VMRUN refuses a guest whose EFER doesn't set
/// it, so the processor's stays set while the root runs, and the root reads and writes its own.
pub spec const EFER_CONFINED: u64 = 0x1000;

/// CR4.CET (bit 23), under SVM: v0 doesn't switch CET's state for the root there. Its entries
/// clear the root's S_CET, and its policies deny the root's CET MSRs and hide XSAVE's CET states,
/// so the root can't turn CET on, as its CPUID view, which hides CET, says.
pub spec const CR4_CET: u64 = 0x80_0000;

/// The ports of PCI's configuration mechanism (PCI Local Bus 3.0 §3.2.2.3.2): CONFIG_ADDRESS, the
/// dword at 0CF8h, and CONFIG_DATA, the four bytes at 0CFCh.
pub spec const CONFIG_ADDRESS: nat = 0xcf8;

pub spec const CONFIG_DATA: nat = 0xcfc;

/// HWCR's bits that hv relies on (AMD64 APM Vol. 2 §3.2.10, and AMD's PPRs): SmmLock (bit 0) and
/// SmmPgCfgLock (bit 33), which lock SMM's configuration; McStatusWrEn (bit 18), which lets
/// software write the machine-check banks' status; IoCfgGpFault (bit 20), which makes accesses to
/// ports 0CF8H to 0CFFH raise #GP, among them hv's own to the reset register, 0CF9H, after a fatal
/// error, and to PCI's configuration ports, for the root; LockTscToCurrentP0 (bit 21), which
/// changes the TSC's rate; and MonMwaitDis (bit 9) and ReportSameFpWidth (bit 40), which change
/// what CPUID reports to hv.
pub spec const HWCR_PINNED: u64 = 0x102_0034_0201;

/// The bits of MSR `msr` that the root can't change, since hv relies on them, or 0 for an MSR whose
/// bits hv doesn't pin:
/// - IA32_MISC_ENABLE (1A0H): `MISC_ENABLE_PINNED`;
/// - AMD's HWCR (C001_0015H): `HWCR_PINNED`;
/// - the speculation controls that hv's mitigations set on AMD's CPUs and never clear, as Linux's
///   msr-index.h names them: FP_CFG (C001_1028H) bit 9 (Linux e55d98e77561); DE_CFG (C001_1029H)
///   bits 1, which makes LFENCE dispatch-serializing, and 9; BP_CFG (C001_102EH) bits 4
///   (BpSpecReduce), 5, and 33 (Linux c21b90f77687, CVE-2026-46174); and DE_CFG2 (C001_10E3H)
///   bit 1.
pub open spec fn pinned(msr: nat) -> u64 {
    if msr == IA32_MISC_ENABLE {
        MISC_ENABLE_PINNED
    } else if msr == 0xc001_0015 {
        HWCR_PINNED
    } else if msr == 0xc001_1028 {
        0x200
    } else if msr == 0xc001_1029 {
        0x202
    } else if msr == 0xc001_102e {
        0x2_0000_0030
    } else if msr == 0xc001_10e3 {
        0x2
    } else {
        0
    }
}

impl RootIntercepts {
    /// What hv does with the root's read, or write if `write`, of MSR `msr`.
    pub open spec fn msr(self, msr: nat, write: bool) -> MsrHandling {
        msr_handling(self.msrs, self.msr_default, msr, write)
    }
}

/// What hv does with a read, or a write if `write`, of MSR `msr`: what the first range of `msrs`
/// that holds it says, and `default` if none does.
pub open spec fn msr_handling(
    msrs: Seq<(nat, nat, MsrHandling, MsrHandling)>,
    default: MsrHandling,
    msr: nat,
    write: bool,
) -> MsrHandling
    decreases msrs.len(),
{
    if msrs.len() == 0 {
        default
    } else if msrs[0].0 <= msr <= msrs[0].1 {
        if write {
            msrs[0].3
        } else {
            msrs[0].2
        }
    } else {
        msr_handling(msrs.drop_first(), default, msr, write)
    }
}

/// The MSRs whose writes must never reach the processor (SDM Vol. 4, Table 2-2, and AMD64 APM
/// Vol. 2), for both vendors: the root's MSR policy is default-deny, so on each vendor's processors
/// the other's MSRs fall to its default:
/// - IA32_APIC_BASE (1BH): a write could move the APIC's registers over memory, or leave x2APIC
///   mode, where the ICR would be a memory-mapped register that hv doesn't intercept;
/// - IA32_FEATURE_CONTROL (3AH) and IA32_SMM_MONITOR_CTL (9BH): VMX and SMX belong to hv;
/// - IA32_BIOS_UPDT_TRIG (79H): a microcode load would change the processor underneath hv;
/// - the MSRs that point the processor at memory by a physical address, or by a linear address
///   that stays in effect while hv runs, so that the root's address space doesn't confine the
///   processor's accesses: the debug store (IA32_DS_AREA, 600H), PEBS (3F1H to 3F7H), Processor
///   Trace (560H to 58FH), hardware feedback (17D0H to 17D2H), and Remote Action Requests (EDH to
///   F0H; SDM Vol. 4, Table 2-52, and Intel's white paper 341431), with which a processor does what
///   another one asks, such as a TLB flush, and writes its answer at the physical address in EEH;
/// - the range registers and memory encryption, which change how memory decodes: the SMRRs and
///   PRMRRs (1F2H to 1F5H), and TME's activation and exclusion range (982H to 984H);
/// - AMD's (AMD64 APM Vol. 2, Table A-1, and AMD's PPRs): TSC_RATIO (C000_0104H), which scales the
///   TSC of the guests that hv runs, the root among them; SYSCFG (C001_0010H), the IORRs
///   (C001_0016H to C001_0019H), TOP_MEM and TOP_MEM2 (C001_001AH and C001_001DH), NB_CFG
///   (C001_001FH), and MMIO_CFG_BASE_ADDR (C001_0058H), which decide what is DRAM, MMIO, or PCI
///   configuration, and turn memory encryption and SNP on; the microcode patch loader (C001_0020H);
///   the SMI trap and trigger registers (C001_0050H to C001_0054H, and C001_0056H); SMBASE,
///   SMM_ADDR, and SMM_MASK (C001_0111H to C001_0113H), which place SMRAM and TSEG; VM_CR, IGNNE,
///   SMM_CTL, VM_HSAVE_PA, SVM_KEY, SMM_KEY, Local_SMI_Status, and the AVIC doorbell (C001_0114H to
///   C001_011BH), which belong to SVM and SMM or send an interrupt to another core; VMPAGE_FLUSH
///   (C001_011EH), and SEV's and SNP's (C001_0130H to C001_013AH), among them the RMP's base, end,
///   and configuration, and SNP's wake-up ICR; and the CPUID overrides (C001_1002H to C001_1005H),
///   which change what CPUID reports to hv.
pub open spec fn sealed(msr: nat) -> bool {
    ||| msr == 0x1b
    ||| msr == 0x3a
    ||| msr == 0x79
    ||| msr == 0x9b
    ||| 0xed <= msr <= 0xf0
    ||| msr == 0x600
    ||| 0x3f1 <= msr <= 0x3f7
    ||| 0x560 <= msr <= 0x58f
    ||| 0x17d0 <= msr <= 0x17d2
    ||| 0x1f2 <= msr <= 0x1f5
    ||| 0x982 <= msr <= 0x984
    ||| msr == 0xc000_0104
    ||| msr == 0xc001_0010
    ||| 0xc001_0016 <= msr <= 0xc001_001a
    ||| msr == 0xc001_001d
    ||| 0xc001_001f <= msr <= 0xc001_0020
    ||| 0xc001_0050 <= msr <= 0xc001_0054
    ||| msr == 0xc001_0056
    ||| msr == 0xc001_0058
    ||| 0xc001_0111 <= msr <= 0xc001_011b
    ||| msr == 0xc001_011e
    ||| 0xc001_0130 <= msr <= 0xc001_013a
    ||| 0xc001_1002 <= msr <= 0xc001_1005
}

/// The MTRRs (SDM Vol. 3A §13.11): the variable ranges (200H to 21FH), the fixed ranges (250H,
/// 258H, 259H, and 268H to 26FH), and the default type (2FFH). AMD's fixed ranges also hold RdMem
/// and WrMem fields (AMD64 APM Vol. 2 §7.9.1), which send accesses to DRAM or to MMIO while
/// SYSCFG's MtrrFixDramEn is set, and which only its MtrrFixDramModEn lets software change: while
/// it's clear, they read as 0 and keep their values. SYSCFG is sealed.
pub open spec fn mtrr(msr: nat) -> bool {
    ||| 0x200 <= msr <= 0x21f
    ||| msr == 0x250
    ||| msr == 0x258
    ||| msr == 0x259
    ||| 0x268 <= msr <= 0x26f
    ||| msr == 0x2ff
}

/// Handling `h` lets no write that sets a bit in `bits` reach the MSR.
pub open spec fn keeps_clear(h: MsrHandling, bits: u64) -> bool {
    match h {
        MsrHandling::Contained => true,
        MsrHandling::Checked { forbidden } => forbidden & bits == bits,
        _ => false,
    }
}

/// Handling `h` lets no write that changes a bit in `bits` reach the MSR.
pub open spec fn pins(h: MsrHandling, bits: u64) -> bool {
    match h {
        MsrHandling::Contained => true,
        MsrHandling::Pinned { mask } => mask & bits == bits,
        _ => false,
    }
}

/// Whether the root's accesses to port `port` exit: a port of a PM1 control register, the policed
/// SMI command port, or, while the port policy hides PCI functions, CONFIG_ADDRESS's first port and
/// CONFIG_DATA's ports. 0CF9h, the reset register, and 0CFAh-0CFBh stay native.
pub open spec fn policed(i: RootIntercepts, port: nat) -> bool {
    ||| exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && i.pm1[k].port <= port < i.pm1[k].port + i.pm1[k].len
    ||| i.smi matches Some(smi) && port == smi.port
    ||| i.hidden.len() > 0 && (port == CONFIG_ADDRESS || CONFIG_DATA <= port < CONFIG_DATA + 4)
}

/// Whether CONFIG_ADDRESS value `latch` names the configuration space of a function that the port
/// policy hides: its enable bit (31) is set, and its bus, device, and function (bits 23:8) are a
/// DeviceID in `hidden`. A CONFIG_DATA access while the root's CONFIG_ADDRESS holds such a value
/// reads all ones and drops its writes, so the root finds no function there. hv holds the root's
/// CONFIG_ADDRESS itself, one value for every root CPU, as the chipset does, and performs every
/// other CONFIG_DATA access with it.
pub open spec fn config_hidden(i: RootIntercepts, latch: u32) -> bool {
    &&& latch & 0x8000_0000 != 0
    &&& i.hidden.contains(((latch >> 8u32) & 0xffff) as nat)
}

/// Byte `k` of `value`, for `k` below 4: the I/O sizes of `refused` and `sleeps` are 1, 2, or 4.
pub open spec fn byte(value: u32, k: nat) -> u32
    recommends
        k < 4,
{
    (value >> ((k * 8) as u32)) & 0xff
}

/// Whether hv drops the root's write of `value`, `size` bytes at port `port`, since it could put
/// the platform to sleep in a state that resumes without hv: it writes the first or second byte of
/// a PM1 control register with SLP_EN set and a sleep type other than the register's S5
/// (`sleeps`), or its byte at the policed SMI command port is the S4BIOS request. hv raises #GP for
/// string I/O to a policed port and for any access that wraps past port FFFFh, and forwards every
/// other access.
pub open spec fn refused(i: RootIntercepts, port: nat, size: nat, value: u32) -> bool {
    ||| exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && sleeps(i.pm1[k], port, size, value)
    ||| i.smi matches Some(smi) && port <= smi.port < port + size && byte(
        value,
        (smi.port - port) as nat,
    ) as nat == smi.s4bios
}

/// Whether the write of `value`, `size` bytes at port `port`, asks PM1 control register `r` for a
/// sleep state other than its S5: it writes the register's first or second byte, with SLP_EN
/// (bit 5) set and another sleep type (SLP_TYP, bits 4:2). A PM1 control register has them in its
/// second byte (ACPI 6.5 §4.8.3.2.1). A sleep control register, which is one byte, has them at the
/// same bits (§4.8.3.7), with PM1a's sleep types (§7.4.2), and a FADT may name either of PM1a's two
/// bytes as one. In the PM1 control register's own first byte, bit 5 is reserved and reads as 0
/// (§4.6.1).
pub open spec fn sleeps(r: Pm1, port: nat, size: nat, value: u32) -> bool {
    &&& r.len >= 2
    &&& asks(r.port, r.s5, port, size, value) || asks(r.port + 1, r.s5, port, size, value)
}

/// Whether the write of `value`, `size` bytes at port `port`, writes the byte at port `control` with
/// SLP_EN (bit 5) set and a sleep type (SLP_TYP, bits 4:2) other than `s5`.
pub open spec fn asks(control: nat, s5: Option<nat>, port: nat, size: nat, value: u32) -> bool {
    let b = byte(value, (control - port) as nat);
    &&& port <= control < port + size
    &&& b & 0x20 != 0
    &&& !(s5 matches Some(t) && ((b >> 2u32) & 0x7) as nat == t)
}

/// A delivery mode of an IPI (SDM Vol. 3A §13.6.1).
pub enum IpiMode {
    Fixed,
    LowestPriority,
    Smi,
    Nmi,
    Init,
    StartUp,
}

/// An IPI that hv sends through a processor's physical APIC for a write of the root's to its ICR:
/// its delivery mode, and which x2APIC IDs it reaches.
pub struct PhysicalIpi {
    pub mode: IpiMode,
    pub reaches: spec_fn(nat) -> bool,
}

/// What `MsrHandling::Ipi` requires of `sends`, the IPIs that hv sends for one of the root's ICR
/// writes, where `root` holds the x2APIC IDs of the processors that run root vCPUs: none is an
/// INIT or a SIPI, which could start a processor outside hv's control, and each reaches only
/// processors in `root`, never a parked SMT sibling. hv turns the root's INITs and SIPIs into
/// signals to root vCPUs instead (`exit::Exit::Init` and `exit::Exit::Sipi`). This allows an SMI,
/// which only runs the firmware's handler, but hv sends none for the root (hv-vp's
/// `icr::proofs::lemma_kind`).
pub open spec fn ipi_confined(sends: Seq<PhysicalIpi>, root: spec_fn(nat) -> bool) -> bool {
    forall|k: int|
        #![trigger sends[k]]
        0 <= k < sends.len() ==> {
            &&& !(sends[k].mode is Init)
            &&& !(sends[k].mode is StartUp)
            &&& forall|id: nat| #[trigger] (sends[k].reaches)(id) ==> root(id)
        }
}

/// T3's share of the root's intercepts (docs/architecture/root-partition.md#intercepts), under
/// `backend`, the virtualization extension that hv's backend drives: every access that would let
/// the root reach past its address space and its domains exits, and hv's answer keeps the root
/// inside.
/// - MSRs are default-deny: hv contains every access to an MSR that it doesn't list, so a later
///   processor's new MSRs can't reach past it.
/// - hv contains every write to a sealed MSR, so the APIC never moves or leaves x2APIC mode.
/// - hv shadows the MTRRs and emulates the ICR.
/// - IA32_DEBUGCTL never turns the branch trace store on, IA32_XSS never adds Processor Trace's
///   state, and the root changes no bit that hv pins (`pinned`).
/// - The processor's CR0.NW stays clear while the root runs, so the root never stops the caches'
///   coherency, and INVD runs as WBINVD, so the root never discards hv's dirty cache lines.
/// - Every PM1 control register has the byte that holds SLP_EN and SLP_TYP, the PM1 control
///   registers are the platform's only sleep registers, and hv polices the FADT's SMI command
///   port, if it has one, so the root can put the platform to sleep only in S5, soft-off.
/// - The port policy hides every IOMMU that is a PCI function (`config_hidden`), so the root can't
///   reach the configuration space of an IOMMU that hv owns through the configuration ports.
/// - Under VMX, the root can't set CR4.VMXE, CR4.SMXE, or CR4.UINTR, and VMX instructions, GETSEC,
///   and ENCLS where hv intercepts it raise #UD. Under SVM, the processor's EFER.SVME stays set
///   while the root reads and writes its own, the root can't set CR4.CET, whose state v0 doesn't
///   switch there, and the SVM instructions and INVLPGB raise #UD. Each backend's conjuncts name
///   only its own state: the other vendor's instructions and bits are #UD or reserved on the
///   processor itself.
///
/// Where a conjunct names a handling, `Contained` is stricter and does too.
///
/// `confines` checks only each handling's kind. What a handling means is an obligation on hv's
/// code: hv-partition proves that the root's MSR and port policies do what their handlings say,
/// the configuration ports' included (`config_hidden`), and hv-vp proves that the IPIs of its ICR
/// emulation meet `ipi_confined`, which `Ipi` stands for. T3's conjuncts about them rest on those
/// proofs. It's opaque, so the proofs that carry the invariant don't see its quantifiers; the ones
/// that need them reveal it.
#[verifier::opaque]
pub open spec fn confines(i: RootIntercepts, backend: Backend) -> bool {
    &&& i.msr_default is Contained
    &&& forall|msr: nat| #[trigger] sealed(msr) ==> i.msr(msr, true) is Contained
    &&& forall|msr: nat| #[trigger]
        mtrr(msr) ==> i.msr(msr, true) is Contained || i.msr(msr, true) is Shadowed
    &&& i.msr(IA32_X2APIC_ICR, true) is Contained || i.msr(IA32_X2APIC_ICR, true) is Ipi
    &&& keeps_clear(i.msr(IA32_DEBUGCTL, true), DEBUGCTL_BTS)
    &&& keeps_clear(i.msr(IA32_XSS, true), XSS_PT)
    &&& forall|msr: nat| #[trigger] pinned(msr) != 0 ==> pins(i.msr(msr, true), pinned(msr))
    &&& i.cr0_clear & CR0_CONFINED == CR0_CONFINED
    &&& i.invd is Wbinvd
    &&& forall|k: int| #![trigger i.pm1[k]] 0 <= k < i.pm1.len() ==> i.pm1[k].len >= 2
    &&& i.pm1_only
    &&& i.smi_cmd != 0 ==> i.smi == Some(Smi { port: i.smi_cmd, s4bios: i.s4bios_req })
    &&& forall|k: int|
        #![trigger i.iommus[k]]
        0 <= k < i.iommus.len() ==> i.hidden.contains(i.iommus[k])
    &&& backend is Vmx ==> {
        &&& i.cr4_owned & CR4_CONFINED == CR4_CONFINED
        &&& i.vmx is Ud
        &&& i.getsec is Ud
    }
    &&& backend is Svm ==> {
        &&& i.efer_owned & EFER_CONFINED == EFER_CONFINED
        &&& i.cr4_owned & CR4_CET == CR4_CET
        &&& i.svm is Ud
    }
}

} // verus!
