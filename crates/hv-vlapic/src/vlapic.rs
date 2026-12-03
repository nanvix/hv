// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's vLAPIC: its registers and its IA32_APIC_BASE, whose mode decides which interface reaches
//! the registers, verified against hv-hwspec's models of IA32_APIC_BASE's writes
//! (`hv_hwspec::msr`) and of the local APIC across power-up, INIT, and changes of mode
//! (`hv_hwspec::lapic::mode`).

use vstd::prelude::*;

use crate::registers::{Effect, Registers};

#[cfg(verus_only)]
use crate::registers::proofs::lemma_registers_wf;
#[cfg(verus_only)]
use crate::regs::VERSION;
#[cfg(verus_only)]
use hv_hwspec::lapic::access::{read_allows, reserved_access_allows, write_allows};
#[cfg(verus_only)]
use hv_hwspec::lapic::mode::{init, msr_interface, page_interface, power_up, transition_allows};
#[cfg(verus_only)]
use hv_hwspec::lapic::regs::{rdmsr_faults, wrmsr_faults, x2apic_reg, xapic_reg};
#[cfg(verus_only)]
use hv_hwspec::msr::{apic_base_write_faults, apic_mode};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::*;

verus! {

/// IA32_APIC_BASE's EN flag (bit 11), the APIC's global enable.
const EN: u64 = 0x800;

/// IA32_APIC_BASE's EXTD flag (bit 10), which selects x2APIC mode.
const EXTD: u64 = 0x400;

/// A VP's vLAPIC. Its view is its IA32_APIC_BASE and its registers, hv-hwspec's `Apic`.
pub struct Vlapic {
    base: u64,
    regs: Registers,
}

impl Vlapic {
    /// The vLAPIC after power-up or reset of the VP whose x2APIC ID is `id`, the bootstrap
    /// processor if `bsp`: in xAPIC mode, with its page at FEE0_0000H (§13.4.4), and with the
    /// registers' power-up values.
    pub fn power_up(id: u32, bsp: bool) -> (r: Self)
        ensures
            r@.0 == 0xfee0_0800 | if bsp {
                0x100u64
            } else {
                0
            },
            r@.1 == power_up(id, VERSION),
    {
        let bsp_flag: u64 = if bsp {
            0x100
        } else {
            0
        };
        Vlapic { base: 0xfee0_0800 | bsp_flag, regs: Registers::power_up(id) }
    }

    /// IA32_APIC_BASE, as RDMSR reads it.
    pub fn apic_base(&self) -> (r: u64)
        ensures
            r == self@.0,
    {
        self.base
    }

    /// The registers.
    pub fn registers(&self) -> (r: &Registers)
        ensures
            r@ == self@.1,
    {
        &self.regs
    }

    /// WRMSR of `value` to IA32_APIC_BASE, on a VP whose physical addresses have `maxphyaddr` bits:
    /// `false` if it raises #GP, and then nothing changes. The vLAPIC has an x2APIC, which isn't
    /// locked. A change of mode changes the registers as the SDM says, and the registers that it
    /// leaves undefined take their power-up values.
    pub fn set_apic_base(&mut self, value: u64, maxphyaddr: u64) -> (ok: bool)
        requires
            maxphyaddr < 64,
        ensures
            ok == !apic_base_write_faults(true, false, maxphyaddr, old(self)@.0, value),
            !ok ==> final(self)@ == old(self)@,
            ok ==> final(self)@.0 == value && transition_allows(
                old(self)@.1,
                apic_mode(old(self)@.0),
                apic_mode(value),
                final(self)@.1,
            ),
    {
        proof {
            lemma_apic_mode(self.base);
            lemma_apic_mode(value);
            lemma_reserved(value, maxphyaddr);
            lemma_registers_wf(self.regs);
        }
        let (from_en, from_x2) = (self.base & EN != 0, self.base & EXTD != 0);
        let (to_en, to_x2) = (value & EN != 0, value & EXTD != 0);
        let reserved = value & (0x2ff | u64::MAX << maxphyaddr) != 0;
        let invalid = !to_en && to_x2;
        let leaves_x2apic = from_en && from_x2 && to_en && !to_x2;
        let skips_xapic = !from_en && !from_x2 && to_x2;
        if reserved || invalid || leaves_x2apic || skips_xapic {
            return false;
        }
        if from_en != to_en || from_x2 != to_x2 {
            if from_en && !from_x2 && to_x2 {
                self.regs.to_x2apic();
            } else {
                self.regs.init();
            }
        }
        self.base = value;
        true
    }

    /// An INIT: IA32_APIC_BASE, and so the mode, stays, and the registers but the IDs take their
    /// power-up values (§13.4.7.3, §13.12.5.1).
    pub fn init(&mut self)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == init(old(self)@.1),
    {
        self.regs.init();
    }

    /// RDMSR of `msr`, one of the APIC's MSRs (800H to BFFH): `None` if it raises #GP, as it does
    /// outside x2APIC mode, and otherwise the value read.
    pub fn rdmsr(&self, msr: u32) -> (r: Option<u64>)
        ensures
            r is None <==> !msr_interface(apic_mode(self@.0)) || rdmsr_faults(VERSION, msr),
            r matches Some(value) ==> read_allows(
                self@.1,
                x2apic_reg(VERSION, msr).unwrap(),
                true,
                value,
            ),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN != 0 && self.base & EXTD != 0 {
            self.regs.rdmsr(msr)
        } else {
            None
        }
    }

    /// WRMSR of `value` to `msr`, one of the APIC's MSRs: `None` if it raises #GP, as it does
    /// outside x2APIC mode, and then nothing changes; otherwise the write's effect.
    pub fn wrmsr(&mut self, msr: u32, value: u64) -> (r: Option<Effect>)
        ensures
            r is None <==> !msr_interface(apic_mode(old(self)@.0)) || wrmsr_faults(
                VERSION,
                msr,
                value,
            ),
            r is None ==> final(self)@ == old(self)@,
            final(self)@.0 == old(self)@.0,
            r matches Some(e) ==> write_allows(
                old(self)@.1,
                final(self)@.1,
                x2apic_reg(VERSION, msr).unwrap(),
                true,
                value,
                e@,
            ),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN != 0 && self.base & EXTD != 0 {
            self.regs.wrmsr(msr, value)
        } else {
            None
        }
    }

    /// A read of index `i` of the xAPIC page: `None` outside xAPIC mode, where the page isn't the
    /// APIC's, and otherwise the register's value, or 0 at a reserved offset.
    pub fn xapic_read(&self, i: u64) -> (r: Option<u32>)
        ensures
            r is None <==> !page_interface(apic_mode(self@.0)),
            r matches Some(value) ==> (xapic_reg(VERSION, i) matches Some(reg) ==> read_allows(
                self@.1,
                reg,
                false,
                value as u64,
            )),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN != 0 && self.base & EXTD == 0 {
            Some(self.regs.xapic_read(i))
        } else {
            None
        }
    }

    /// A write of `value` to index `i` of the xAPIC page: `None` outside xAPIC mode, where the
    /// page isn't the APIC's, and then nothing changes; otherwise the write's effect.
    pub fn xapic_write(&mut self, i: u64, value: u32) -> (r: Option<Effect>)
        ensures
            r is None <==> !page_interface(apic_mode(old(self)@.0)),
            r is None ==> final(self)@ == old(self)@,
            final(self)@.0 == old(self)@.0,
            r matches Some(e) ==> match xapic_reg(VERSION, i) {
                Some(reg) => write_allows(
                    old(self)@.1,
                    final(self)@.1,
                    reg,
                    false,
                    value as u64,
                    e@,
                ),
                None => reserved_access_allows(old(self)@.1, final(self)@.1) && e is None,
            },
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN != 0 && self.base & EXTD == 0 {
            Some(self.regs.xapic_write(i, value))
        } else {
            None
        }
    }
}

} // verus!
