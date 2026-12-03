// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's register interface: which register an x2APIC MSR or an xAPIC page offset names,
//! which accesses each register takes, and which of its bits a write must leave clear, verified
//! against hv-hwspec's model of the local APIC's register interface (`hv_hwspec::lapic::regs`)
//! for the version that the vLAPIC reports.

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_hwspec::lapic::regs::{
    rdmsr_faults, readable, reserved_bits, writable, wrmsr_faults, x2apic_reg, xapic_reg,
};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::*;

verus! {

/// The version register that the vLAPIC reports (SDM Vol. 3A §13.4.8): version 14H, an
/// integrated APIC, with six LVT entries, as bits 23:16 say with 5: the timer, thermal-sensor,
/// performance-monitoring, LINT0, LINT1, and error entries. Bit 24 is clear, so software can't
/// suppress EOI broadcasts.
pub const VERSION: u32 = 0x0005_0014;

/// An entry of the vLAPIC's local vector table (Figure 13-8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lvt {
    Timer,
    Thermal,
    Perf,
    Lint0,
    Lint1,
    Error,
}

/// A vLAPIC register (Tables 13-1 and 13-6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    /// The ICR: all 64 bits in x2APIC mode, and bits 31:0 in xAPIC mode.
    Icr,
    /// ICR bits 63:32, a register of their own in xAPIC mode only.
    IcrHigh,
    InitialCount,
    CurrentCount,
    Dcr,
    /// The SELF IPI register, which only x2APIC mode has.
    SelfIpi,
}

impl Reg {
    /// The register at index `i` of the xAPIC page, at offset `i * 16`, if any; the other
    /// offsets are reserved.
    pub fn xapic(i: u64) -> (r: Option<Reg>)
        ensures
            view_reg(r) == xapic_reg(VERSION, i),
            word_in_range(r),
    {
        proof {
            lemma_version();
        }
        if i < 0x10 {
            match i {
                0x2 => Some(Reg::Id),
                0x3 => Some(Reg::Version),
                0x8 => Some(Reg::Tpr),
                0xa => Some(Reg::Ppr),
                0xb => Some(Reg::Eoi),
                0xd => Some(Reg::Ldr),
                0xe => Some(Reg::Dfr),
                0xf => Some(Reg::Svr),
                _ => None,
            }
        } else if i < 0x18 {
            Some(Reg::Isr((i - 0x10) as u8))
        } else if i < 0x20 {
            Some(Reg::Tmr((i - 0x18) as u8))
        } else if i < 0x28 {
            Some(Reg::Irr((i - 0x20) as u8))
        } else {
            match i {
                0x28 => Some(Reg::Esr),
                0x30 => Some(Reg::Icr),
                0x31 => Some(Reg::IcrHigh),
                0x32 => Some(Reg::Lvt(Lvt::Timer)),
                0x33 => Some(Reg::Lvt(Lvt::Thermal)),
                0x34 => Some(Reg::Lvt(Lvt::Perf)),
                0x35 => Some(Reg::Lvt(Lvt::Lint0)),
                0x36 => Some(Reg::Lvt(Lvt::Lint1)),
                0x37 => Some(Reg::Lvt(Lvt::Error)),
                0x38 => Some(Reg::InitialCount),
                0x39 => Some(Reg::CurrentCount),
                0x3e => Some(Reg::Dcr),
                _ => None,
            }
        }
    }

    /// The register that MSR `msr` names in x2APIC mode, if any: MSR 800H plus the register's
    /// xAPIC page index, except that the DFR and ICR bits 63:32 have no MSR, and the SELF IPI
    /// register is at 83FH.
    pub fn x2apic(msr: u32) -> (r: Option<Reg>)
        ensures
            view_reg(r) == x2apic_reg(VERSION, msr),
            word_in_range(r),
    {
        if msr == 0x83f {
            Some(Reg::SelfIpi)
        } else if msr >= 0x800 && msr != 0x80e && msr != 0x831 {
            Reg::xapic((msr - 0x800) as u64)
        } else {
            None
        }
    }

    /// Whether software can read the register: all but the write-only EOI and SELF IPI ones.
    pub fn readable(self) -> (r: bool)
        ensures
            r == readable(self@),
    {
        !matches!(self, Reg::Eoi | Reg::SelfIpi)
    }

    /// Whether software can write the register in x2APIC mode (if `x2apic`) or in xAPIC mode.
    pub fn writable(self, x2apic: bool) -> (r: bool)
        ensures
            r == writable(self@, x2apic),
    {
        match self {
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

    /// The bits of the register's low 32 that are reserved for writes: WRMSR raises #GP if it
    /// sets one, and an xAPIC write ignores them.
    pub fn reserved_bits(self) -> (r: u64)
        ensures
            r == reserved_bits(self@, VERSION),
    {
        proof {
            lemma_version();
            lemma_reserved_bits();
        }
        match self {
            Reg::Id | Reg::Ldr | Reg::IcrHigh => 0x00ff_ffff,
            Reg::Tpr | Reg::SelfIpi => 0xffff_ff00,
            Reg::Svr => 0xffff_fe00,
            Reg::Lvt(Lvt::Timer) => 0xfff8_ef00,
            Reg::Lvt(Lvt::Error) => 0xfffe_ef00,
            Reg::Lvt(Lvt::Lint0) | Reg::Lvt(Lvt::Lint1) => 0xfffe_0800,
            Reg::Lvt(_) => 0xfffe_e800,
            Reg::Icr => 0xfff3_2000,
            Reg::Dcr => 0xffff_fff4,
            _ => 0,
        }
    }

    /// The register that RDMSR of `msr` reads in x2APIC mode, or `None` if it raises #GP.
    pub fn rdmsr(msr: u32) -> (r: Option<Reg>)
        ensures
            r is None <==> rdmsr_faults(VERSION, msr),
            r is Some ==> view_reg(r) == x2apic_reg(VERSION, msr),
            word_in_range(r),
    {
        match Reg::x2apic(msr) {
            Some(reg) if reg.readable() => Some(reg),
            _ => None,
        }
    }

    /// The register that WRMSR of `value` to `msr` writes in x2APIC mode, or `None` if it raises
    /// #GP: `msr` names no register or a read-only one, `value` sets a reserved bit, which
    /// includes bits 63:32 of all but the ICR, or `value` isn't 0 for the EOI and ESR registers.
    pub fn wrmsr(msr: u32, value: u64) -> (r: Option<Reg>)
        ensures
            r is None <==> wrmsr_faults(VERSION, msr, value),
            r is Some ==> view_reg(r) == x2apic_reg(VERSION, msr),
            word_in_range(r),
    {
        match Reg::x2apic(msr) {
            Some(reg) => {
                let zero_only = matches!(reg, Reg::Eoi | Reg::Esr);
                let wide = !matches!(reg, Reg::Icr) && value >> 32u64 != 0;
                let reserved = value & reg.reserved_bits() != 0;
                if !reg.writable(true) || (zero_only && value != 0) || wide || reserved {
                    None
                } else {
                    Some(reg)
                }
            },
            None => None,
        }
    }
}

} // verus!
