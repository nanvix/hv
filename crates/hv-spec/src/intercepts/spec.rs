// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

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

/// The MSRs whose writes must never reach the processor (SDM Vol. 4, Table 2-2):
/// - IA32_APIC_BASE (1BH): a write could move the APIC's registers over memory, or leave x2APIC
///   mode, where the ICR would be a memory-mapped register that hv doesn't intercept;
/// - IA32_FEATURE_CONTROL (3AH) and IA32_SMM_MONITOR_CTL (9BH): VMX and SMX belong to hv;
/// - IA32_BIOS_UPDT_TRIG (79H): a microcode load would change the processor underneath hv;
/// - the MSRs that point the processor at memory by a physical address, or by a linear address
///   that stays in effect while hv runs, so that the root's address space doesn't confine the
///   processor's accesses: the debug store (IA32_DS_AREA, 600H), PEBS (3F1H to 3F7H), Processor
///   Trace (560H to 58FH), and hardware feedback (17D0H to 17D2H);
/// - the range registers and memory encryption, which change how memory decodes: the SMRRs and
///   PRMRRs (1F2H to 1F5H), and TME's activation and exclusion range (982H to 984H).
pub open spec fn sealed(msr: nat) -> bool {
    ||| msr == 0x1b
    ||| msr == 0x3a
    ||| msr == 0x79
    ||| msr == 0x9b
    ||| msr == 0x600
    ||| 0x3f1 <= msr <= 0x3f7
    ||| 0x560 <= msr <= 0x58f
    ||| 0x17d0 <= msr <= 0x17d2
    ||| 0x1f2 <= msr <= 0x1f5
    ||| 0x982 <= msr <= 0x984
}

/// The MTRRs (SDM Vol. 3A §13.11): the variable ranges (200H to 21FH), the fixed ranges (250H,
/// 258H, 259H, and 268H to 26FH), and the default type (2FFH).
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

/// Whether the root's accesses to port `port` exit: a port of a PM1 control register, or the
/// policed SMI command port.
pub open spec fn policed(i: RootIntercepts, port: nat) -> bool {
    ||| exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && i.pm1[k].port <= port < i.pm1[k].port + i.pm1[k].len
    ||| i.smi matches Some(smi) && port == smi.port
}

/// Byte `k` of `value`, for `k` below 4: the I/O sizes of `refused` and `sleeps` are 1, 2, or 4.
pub open spec fn byte(value: u32, k: nat) -> u32
    recommends
        k < 4,
{
    (value >> ((k * 8) as u32)) & 0xff
}

/// Whether hv drops the root's write of `value`, `size` bytes at port `port`, since it would put
/// the platform to sleep in a state that resumes without hv: it writes the second byte of a PM1
/// control register with SLP_EN set and a sleep type other than the register's S5 (`sleeps`), or
/// its byte at the policed SMI command port is the S4BIOS request. hv raises #GP for string I/O to
/// a policed port and for any access that wraps past port FFFFh, and forwards every other access.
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
/// sleep state other than its S5: it writes the register's second byte, with SLP_EN (bit 5) set
/// and another sleep type (SLP_TYP, bits 4:2).
pub open spec fn sleeps(r: Pm1, port: nat, size: nat, value: u32) -> bool {
    let control = r.port + 1;
    let b = byte(value, (control - port) as nat);
    &&& r.len >= 2
    &&& port <= control < port + size
    &&& b & 0x20 != 0
    &&& !(r.s5 matches Some(t) && ((b >> 2u32) & 0x7) as nat == t)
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
/// signals to root vCPUs instead (`exit::Exit::Init` and `exit::Exit::Sipi`); an SMI goes to the
/// firmware's SMM handler.
pub open spec fn ipi_confined(sends: Seq<PhysicalIpi>, root: spec_fn(nat) -> bool) -> bool {
    forall|k: int|
        #![trigger sends[k]]
        0 <= k < sends.len() ==> {
            &&& !(sends[k].mode is Init)
            &&& !(sends[k].mode is StartUp)
            &&& forall|id: nat| #[trigger] (sends[k].reaches)(id) ==> root(id)
        }
}

/// T3's share of the root's intercepts (docs/architecture/root-partition.md#intercepts): every
/// access that would let the root reach past its address space and its domains exits, and hv's
/// answer keeps the root inside.
/// - MSRs are default-deny: hv contains every access to an MSR that it doesn't list, so a later
///   processor's new MSRs can't reach past it.
/// - hv contains every write to a sealed MSR, so the APIC never moves or leaves x2APIC mode.
/// - hv shadows the MTRRs and emulates the ICR.
/// - IA32_DEBUGCTL never turns the branch trace store on, IA32_XSS never adds Processor Trace's
///   state, and IA32_MISC_ENABLE keeps the bits that hv relies on.
/// - The root can't set CR4.VMXE, CR4.SMXE, or CR4.UINTR, and the processor's CR0.NW stays clear
///   while it runs, so the root never stops the caches' coherency.
/// - VMX instructions and GETSEC raise #UD, and INVD runs as WBINVD, so the root never discards
///   hv's dirty cache lines.
/// - Every PM1 control register has the byte that holds SLP_EN and SLP_TYP, the PM1 control
///   registers are the platform's only sleep registers, and hv polices the FADT's SMI command
///   port, if it has one, so the root can put the platform to sleep only in S5, soft-off.
///
/// Where a conjunct names a handling, `Contained` is stricter and does too.
///
/// `confines` checks only each handling's kind. What a handling means is an obligation on hv's
/// code: hv-partition proves that the root's MSR and port policies do what their handlings say,
/// and hv-vp proves that the IPIs of its ICR emulation meet `ipi_confined`, which `Ipi` stands for.
/// Until those proofs land, T3's conjuncts about them rest on them. It's opaque, so the proofs that
/// carry the invariant don't see its quantifiers; the ones that need them reveal it.
#[verifier::opaque]
pub open spec fn confines(i: RootIntercepts) -> bool {
    &&& i.msr_default is Contained
    &&& forall|msr: nat| #[trigger] sealed(msr) ==> i.msr(msr, true) is Contained
    &&& forall|msr: nat| #[trigger]
        mtrr(msr) ==> i.msr(msr, true) is Contained || i.msr(msr, true) is Shadowed
    &&& i.msr(IA32_X2APIC_ICR, true) is Contained || i.msr(IA32_X2APIC_ICR, true) is Ipi
    &&& keeps_clear(i.msr(IA32_DEBUGCTL, true), DEBUGCTL_BTS)
    &&& keeps_clear(i.msr(IA32_XSS, true), XSS_PT)
    &&& pins(i.msr(IA32_MISC_ENABLE, true), MISC_ENABLE_PINNED)
    &&& i.cr4_owned & CR4_CONFINED == CR4_CONFINED
    &&& i.cr0_clear & CR0_CONFINED == CR0_CONFINED
    &&& i.vmx is Ud
    &&& i.getsec is Ud
    &&& i.invd is Wbinvd
    &&& forall|k: int| #![trigger i.pm1[k]] 0 <= k < i.pm1.len() ==> i.pm1[k].len >= 2
    &&& i.pm1_only
    &&& i.smi_cmd != 0 ==> i.smi == Some(Smi { port: i.smi_cmd, s4bios: i.s4bios_req })
}

} // verus!
