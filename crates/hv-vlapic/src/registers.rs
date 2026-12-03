// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's registers, but the timer's, and what reading them returns, verified against
//! hv-hwspec's model of the local APIC's register reads (`hv_hwspec::lapic::access`).

use vstd::prelude::*;

use crate::fixed::Fixed;
use crate::regs::{Lvt, Reg, VERSION};

#[cfg(verus_only)]
use crate::fixed::spec::power_up_state;
#[cfg(verus_only)]
use crate::regs::spec::word_in_range;
#[cfg(verus_only)]
use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index, read_allows};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::*;

verus! {

/// The vLAPIC's registers, but the timer's. Their view is hv-hwspec's `lapic::access::Apic`.
pub struct Registers {
    x2apic_id: u32,
    xapic_id: u8,
    fixed: Fixed,
    esr: u32,
    ldr: u32,
    dfr: u32,
    icr: u64,
    /// The LVT entries, in `Lvt`'s order.
    lvt: [u32; 6],
}

/// The logical x2APIC ID that x2APIC mode derives from x2APIC ID `id`: the cluster ID, the ID's
/// bits 19:4, in bits 31:16, and the bit that the ID's bits 3:0 select in bits 15:0.
pub fn logical_id(id: u32) -> (r: u64)
    ensures
        r == hv_hwspec::apic::logical_id(id),
{
    proof {
        lemma_logical_id(id);
    }
    (((id as u64 & 0xf_fff0) >> 4u64) << 16u64) | (1u64 << (id as u64 & 0xf))
}

/// The index of LVT entry `e` in `Registers::lvt`: the model's index, but for the CMCI entry,
/// which the vLAPIC doesn't have.
fn lvt_slot(e: Lvt) -> (r: usize)
    ensures
        r < 6,
        r + 1 == lvt_index(e@),
{
    match e {
        Lvt::Timer => 0,
        Lvt::Thermal => 1,
        Lvt::Perf => 2,
        Lvt::Lint0 => 3,
        Lvt::Lint1 => 4,
        Lvt::Error => 5,
    }
}

impl Registers {
    /// The registers after power-up or reset of the VP whose x2APIC ID is `id` (SDM Vol. 3A
    /// §13.4.7.1): the xAPIC ID is the ID's bits 7:0, the fixed-interrupt state is
    /// `Fixed::power_up`'s, the ESR, the LDR, and the ICR are 0, the DFR reads all ones, and every
    /// LVT entry is masked.
    pub fn power_up(id: u32) -> (r: Self)
        ensures
            r@ == (Apic {
                x2apic_id: id,
                xapic_id: id as u8,
                version: VERSION,
                ints: power_up_state(),
                esr: 0,
                ldr: 0,
                dfr: 0xf000_0000,
                icr: 0,
                lvt: Seq::new(7, |_i: int| LVT_MASK),
            }),
    {
        let r = Registers {
            x2apic_id: id,
            xapic_id: id as u8,
            fixed: Fixed::power_up(),
            esr: 0,
            ldr: 0,
            dfr: 0xf000_0000,
            icr: 0,
            lvt: [0x1_0000, 0x1_0000, 0x1_0000, 0x1_0000, 0x1_0000, 0x1_0000],
        };
        assert(r@.lvt =~= Seq::new(7, |_i: int| LVT_MASK));
        r
    }

    /// What reading `r` returns, in x2APIC mode (if `x2apic`) or in xAPIC mode. An x2APIC ICR read
    /// returns the last write, and an xAPIC one reports the IPI delivered. The write-only
    /// registers, which only xAPIC mode lets software read, read 0, and so do the timer
    /// registers until the vLAPIC has its timer.
    pub fn read(&self, r: Reg, x2apic: bool) -> (value: u64)
        requires
            word_in_range(Some(r)),
        ensures
            read_allows(self@, r@, x2apic, value),
    {
        match r {
            Reg::Id => if x2apic {
                self.x2apic_id as u64
            } else {
                (self.xapic_id as u64) << 24u64
            },
            Reg::Version => VERSION as u64,
            Reg::Tpr => self.fixed.tpr() as u64,
            Reg::Ppr => self.fixed.ppr() as u64,
            Reg::Ldr => if x2apic {
                logical_id(self.x2apic_id)
            } else {
                self.ldr as u64
            },
            Reg::Dfr => (self.dfr | 0x0fff_ffff) as u64,
            Reg::Svr => self.fixed.svr() as u64,
            Reg::Isr(k) => self.fixed.isr().word(k) as u64,
            Reg::Tmr(k) => self.fixed.tmr().word(k) as u64,
            Reg::Irr(k) => self.fixed.irr().word(k) as u64,
            Reg::Esr => self.esr as u64,
            Reg::Lvt(e) => {
                let value = self.lvt[lvt_slot(e)];
                proof {
                    lemma_u32_wide(value);
                }
                value as u64
            },
            Reg::Icr => if x2apic {
                self.icr
            } else {
                proof {
                    lemma_icr_read(self.icr);
                }
                self.icr & 0xffff_efff
            },
            Reg::IcrHigh => self.icr >> 32u64,
            Reg::Eoi | Reg::SelfIpi | Reg::InitialCount | Reg::CurrentCount | Reg::Dcr => 0,
        }
    }
}

} // verus!
