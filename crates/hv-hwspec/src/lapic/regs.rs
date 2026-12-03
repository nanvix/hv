// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local APIC's register interface (SDM Vol. 3A §13.4.1, Table 13-1, §13.4.8, §13.12.1 to
//! §13.12.2, and Table 13-6): which register an x2APIC MSR or an xAPIC page offset names, which
//! accesses each register takes, and which of its bits a write must leave clear.
//!
//! In x2APIC mode, RDMSR and WRMSR reach the registers at MSRs 800H to 8FFH; an access that a
//! register doesn't take, an access to an MSR that names none, and a write that sets a reserved
//! bit raise #GP (§13.12.1.3). In xAPIC mode, software reaches them with 32-bit accesses to the
//! 4-KByte page at the APIC base, at offsets that are multiples of 16; the model leaves out other
//! sizes and alignments, whose behavior is model-specific (Table 13-1). Each mode's other
//! interface isn't available (§13.12.2).
//!
//! The model describes a processor that supports TSC-deadline mode (CPUID.01H:ECX[24] = 1), as
//! hv's vLAPIC is: there, the LVT timer entry's mode is bits 18:17, while without TSC-deadline
//! mode, bit 18 is reserved (§13.5.4.1).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// An entry of the local vector table (Figure 13-8).
pub enum Lvt {
    Cmci,
    Timer,
    Thermal,
    Perf,
    Lint0,
    Lint1,
    Error,
}

/// A local APIC register (Tables 13-1 and 13-6).
pub enum Reg {
    Id,
    Version,
    Tpr,
    Ppr,
    Eoi,
    Ldr,
    /// The destination format register, which only xAPIC mode has.
    Dfr,
    Svr,
    /// ISR bits 32k + 31 to 32k, for `k` from 0 to 7, and likewise for the TMR and the IRR.
    Isr(u8),
    Tmr(u8),
    Irr(u8),
    Esr,
    Lvt(Lvt),
    /// The ICR: all 64 bits in x2APIC mode, and bits 31:0 in xAPIC mode, where writing them
    /// sends the IPI.
    Icr,
    /// ICR bits 63:32, a register of their own in xAPIC mode only.
    IcrHigh,
    InitialCount,
    CurrentCount,
    Dcr,
    /// The SELF IPI register, which only x2APIC mode has (§13.12.11).
    SelfIpi,
}

/// Whether an APIC whose version register reads `version` has LVT entry `e`. The register's
/// max-LVT-entry field, bits 23:16, is the number of entries minus 1 (§13.4.8): processors with
/// 4 entries have the timer, LINT0, LINT1, and error entries; 5 add the performance-monitoring
/// entry, 6 the thermal entry, and 7 the CMCI entry (§13.5.1).
pub open spec fn has_lvt(version: u32, e: Lvt) -> bool {
    let max = bits(version as u64, 23, 16);
    match e {
        Lvt::Cmci => max >= 6,
        Lvt::Thermal => max >= 5,
        Lvt::Perf => max >= 4,
        _ => true,
    }
}

/// The register at index `i` of the 4-KByte xAPIC page, at offset `i * 16` (Table 13-1). The
/// other offsets, the arbitration priority (90H) and remote read (C0H) registers among them,
/// which the Pentium 4 and later processors don't have, are reserved.
pub open spec fn xapic_reg(version: u32, i: u64) -> Option<Reg> {
    if i == 0x2 {
        Some(Reg::Id)
    } else if i == 0x3 {
        Some(Reg::Version)
    } else if i == 0x8 {
        Some(Reg::Tpr)
    } else if i == 0xa {
        Some(Reg::Ppr)
    } else if i == 0xb {
        Some(Reg::Eoi)
    } else if i == 0xd {
        Some(Reg::Ldr)
    } else if i == 0xe {
        Some(Reg::Dfr)
    } else if i == 0xf {
        Some(Reg::Svr)
    } else if 0x10 <= i < 0x18 {
        Some(Reg::Isr((i - 0x10) as u8))
    } else if 0x18 <= i < 0x20 {
        Some(Reg::Tmr((i - 0x18) as u8))
    } else if 0x20 <= i < 0x28 {
        Some(Reg::Irr((i - 0x20) as u8))
    } else if i == 0x28 {
        Some(Reg::Esr)
    } else if i == 0x2f && has_lvt(version, Lvt::Cmci) {
        Some(Reg::Lvt(Lvt::Cmci))
    } else if i == 0x30 {
        Some(Reg::Icr)
    } else if i == 0x31 {
        Some(Reg::IcrHigh)
    } else if i == 0x32 {
        Some(Reg::Lvt(Lvt::Timer))
    } else if i == 0x33 && has_lvt(version, Lvt::Thermal) {
        Some(Reg::Lvt(Lvt::Thermal))
    } else if i == 0x34 && has_lvt(version, Lvt::Perf) {
        Some(Reg::Lvt(Lvt::Perf))
    } else if i == 0x35 {
        Some(Reg::Lvt(Lvt::Lint0))
    } else if i == 0x36 {
        Some(Reg::Lvt(Lvt::Lint1))
    } else if i == 0x37 {
        Some(Reg::Lvt(Lvt::Error))
    } else if i == 0x38 {
        Some(Reg::InitialCount)
    } else if i == 0x39 {
        Some(Reg::CurrentCount)
    } else if i == 0x3e {
        Some(Reg::Dcr)
    } else {
        None
    }
}

/// The register that MSR `msr` names in x2APIC mode (Table 13-6): MSR 800H plus the register's
/// xAPIC page index, except that the DFR (80EH) and ICR bits 63:32 (831H) have no MSR, and the
/// SELF IPI register is at 83FH.
pub open spec fn x2apic_reg(version: u32, msr: u32) -> Option<Reg> {
    if msr == 0x83f {
        Some(Reg::SelfIpi)
    } else if 0x800 <= msr < 0x900 && msr != 0x80e && msr != 0x831 {
        xapic_reg(version, (msr - 0x800) as u64)
    } else {
        None
    }
}

/// Whether software can read `r`: every register but the write-only EOI and SELF IPI registers.
pub open spec fn readable(r: Reg) -> bool {
    !(r is Eoi) && !(r is SelfIpi)
}

/// Whether software can write `r` in x2APIC mode (`x2apic`) or in xAPIC mode. The ID, version,
/// PPR, ISR, TMR, IRR, and current-count registers are read-only, and so is the LDR in x2APIC
/// mode; WRMSR to a read-only register raises #GP (Table 13-6).
pub open spec fn writable(r: Reg, x2apic: bool) -> bool {
    match r {
        Reg::Id | Reg::Ldr => !x2apic,
        Reg::Version
        | Reg::Ppr
        | Reg::Isr(_)
        | Reg::Tmr(_)
        | Reg::Irr(_)
        | Reg::CurrentCount => false,
        _ => true,
    }
}

/// The bits of LVT entry `e` that software can write: the vector (bits 7:0), the delivery mode
/// (10:8) of every entry but the timer and error entries, the polarity (13) and trigger mode
/// (15) of the LINT0 and LINT1 entries, the mask (16), and the timer entry's mode (18:17), with
/// TSC-deadline mode (Figure 13-8, §13.5.4.1).
pub open spec fn lvt_writable_bits(e: Lvt) -> u64 {
    match e {
        Lvt::Timer => mask(7, 0) | mask(16, 16) | mask(18, 17),
        Lvt::Error => mask(7, 0) | mask(16, 16),
        Lvt::Lint0 | Lvt::Lint1 => mask(7, 0) | mask(10, 8) | mask(13, 13) | mask(16, 15),
        _ => mask(7, 0) | mask(10, 8) | mask(16, 16),
    }
}

/// The read-only bits of LVT entry `e`: the delivery status (bit 12), and the remote IRR flag
/// (bit 14) of the LINT0 and LINT1 entries (Figure 13-8).
pub open spec fn lvt_status_bits(e: Lvt) -> u64 {
    match e {
        Lvt::Lint0 | Lvt::Lint1 => mask(12, 12) | mask(14, 14),
        _ => mask(12, 12),
    }
}

/// The bits of `r`'s low 32 that are reserved for writes, on an APIC whose version register
/// reads `version`: in x2APIC mode a WRMSR that sets one raises #GP, and in xAPIC mode the write
/// ignores them. The SVR's focus-processor-checking bit (9) is reserved on the Pentium 4 and
/// later processors, and its EOI-broadcast suppression bit (12) unless version bit 24 reports
/// the feature (§13.9). The DCR uses bits 3, 1, and 0 (Figure 13-10).
pub open spec fn reserved_bits(r: Reg, version: u32) -> u64 {
    match r {
        Reg::Id | Reg::Ldr => mask(23, 0),
        Reg::Tpr => mask(31, 8),
        Reg::Svr => mask(31, 13) | mask(11, 9) | if bit(version as u64, 24) {
            0
        } else {
            mask(12, 12)
        },
        Reg::Lvt(e) => mask(31, 0) & !(lvt_writable_bits(e) | lvt_status_bits(e)),
        Reg::Icr => mask(31, 20) | mask(17, 16) | mask(13, 13),
        Reg::IcrHigh => mask(23, 0),
        Reg::Dcr => mask(31, 4) | mask(2, 2),
        Reg::SelfIpi => mask(31, 8),
        _ => 0,
    }
}

/// Whether RDMSR of MSR `msr` raises #GP in x2APIC mode: it names no register, or a write-only
/// one (§13.12.1.3, Table 13-6).
pub open spec fn rdmsr_faults(version: u32, msr: u32) -> bool {
    match x2apic_reg(version, msr) {
        Some(r) => !readable(r),
        None => true,
    }
}

/// Whether WRMSR of `value` to MSR `msr` raises #GP in x2APIC mode (§13.12.1.3, Table 13-6): the
/// MSR names no register or a read-only one, or `value` sets a reserved bit, which includes bits
/// 63:32 of every register but the ICR. The EOI and ESR registers take only zero.
pub open spec fn wrmsr_faults(version: u32, msr: u32, value: u64) -> bool {
    match x2apic_reg(version, msr) {
        Some(r) => {
            ||| !writable(r, true)
            ||| (r is Eoi || r is Esr) && value != 0
            ||| !(r is Icr) && value >> 32u64 != 0
            ||| value & reserved_bits(r, version) != 0
        },
        None => true,
    }
}

} // verus!
