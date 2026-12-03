// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's vLAPIC: its registers, its IA32_APIC_BASE, whose mode decides which interface reaches
//! the registers, and its TSC-deadline timer, verified against hv-hwspec's models of
//! IA32_APIC_BASE's writes (`hv_hwspec::msr`), of the local APIC across power-up, INIT, and changes
//! of mode (`hv_hwspec::lapic::mode`), and of the timer (`hv_hwspec::lapic::timer`).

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
use hv_hwspec::lapic::timer::{
    deadline_after, deadline_read_allows, deadline_write_allows, due, expire_allows, timer_mode,
};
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

/// A VP's vLAPIC. Its view is its IA32_APIC_BASE, its registers, hv-hwspec's `Apic`, and its
/// timer's deadline, IA32_TSC_DEADLINE.
pub struct Vlapic {
    base: u64,
    regs: Registers,
    deadline: u64,
}

impl Vlapic {
    /// The vLAPIC after power-up or reset of the VP whose x2APIC ID is `id`, the bootstrap
    /// processor if `bsp`: in xAPIC mode, with its page at FEE0_0000H (§13.4.4), with the
    /// registers' power-up values, and with the timer disarmed.
    pub fn power_up(id: u32, bsp: bool) -> (r: Self)
        ensures
            r@.0 == 0xfee0_0800 | if bsp {
                0x100u64
            } else {
                0
            },
            r@.1 == power_up(id, VERSION),
            r@.2 == 0,
    {
        let bsp_flag: u64 = if bsp {
            0x100
        } else {
            0
        };
        Vlapic { base: 0xfee0_0800 | bsp_flag, regs: Registers::power_up(id), deadline: 0 }
    }

    /// Disarms the timer if the timer mode isn't `before` anymore, as a change of timer mode does.
    fn track_timer_mode(&mut self, before: u64)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == old(self)@.1,
            final(self)@.2 == if before != timer_mode(old(self)@.1) {
                0
            } else {
                old(self)@.2
            },
    {
        if self.regs.timer_mode() != before {
            self.deadline = 0;
        }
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
            ok ==> final(self)@.2 == deadline_after(old(self)@.1, final(self)@.1, old(self)@.2),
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
        let before = self.regs.timer_mode();
        if from_en != to_en || from_x2 != to_x2 {
            if from_en && !from_x2 && to_x2 {
                self.regs.to_x2apic();
            } else {
                self.regs.init();
            }
        }
        self.base = value;
        self.track_timer_mode(before);
        true
    }

    /// An INIT: IA32_APIC_BASE, and so the mode, stays, the registers but the IDs take their
    /// power-up values (§13.4.7.3, §13.12.5.1), and so a timer in TSC-deadline mode disarms.
    pub fn init(&mut self)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == init(old(self)@.1),
            final(self)@.2 == deadline_after(old(self)@.1, final(self)@.1, old(self)@.2),
    {
        let before = self.regs.timer_mode();
        self.regs.init();
        self.track_timer_mode(before);
    }

    /// RDMSR of IA32_TSC_DEADLINE: the deadline in TSC-deadline mode, and 0 in the other modes.
    pub fn tsc_deadline(&self) -> (r: u64)
        ensures
            deadline_read_allows(self@.1, self@.2, r),
    {
        if self.regs.timer_mode() == 2 {
            self.deadline
        } else {
            0
        }
    }

    /// WRMSR of `value` to IA32_TSC_DEADLINE: in TSC-deadline mode, a nonzero value arms the timer
    /// and 0 disarms it; the other modes ignore the write.
    pub fn set_tsc_deadline(&mut self, value: u64)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == old(self)@.1,
            deadline_write_allows(old(self)@.1, old(self)@.2, value, final(self)@.2),
    {
        if self.regs.timer_mode() == 2 {
            self.deadline = value;
        }
    }

    /// The deadline, if the timer is armed in TSC-deadline mode: when hv's timer path must next
    /// call `expire`.
    pub fn armed_deadline(&self) -> (r: Option<u64>)
        ensures
            r matches Some(d) ==> d == self@.2 && timer_mode(self@.1) == 2 && d != 0,
            r is None ==> forall|tsc: u64| !due(self@.1, self@.2, tsc),
    {
        if self.regs.timer_mode() == 2 && self.deadline != 0 {
            Some(self.deadline)
        } else {
            None
        }
    }

    /// The timer at TSC value `tsc`: if it's due, it expires, disarming itself and delivering the
    /// LVT timer entry's vector unless the entry is masked, and the result is `true`.
    pub fn expire(&mut self, tsc: u64) -> (r: bool)
        ensures
            r == due(old(self)@.1, old(self)@.2, tsc),
            final(self)@.0 == old(self)@.0,
            r ==> expire_allows(old(self)@.1, old(self)@.2, final(self)@.1, final(self)@.2),
            !r ==> final(self)@ == old(self)@,
    {
        if self.regs.timer_mode() == 2 && self.deadline != 0 && tsc >= self.deadline {
            self.regs.fire_timer();
            self.deadline = 0;
            true
        } else {
            false
        }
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
    /// outside x2APIC mode, and then nothing changes; otherwise the write's effect. A write that
    /// changes the timer mode disarms the timer.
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
            final(self)@.2 == deadline_after(old(self)@.1, final(self)@.1, old(self)@.2),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN != 0 && self.base & EXTD != 0 {
            let before = self.regs.timer_mode();
            let r = self.regs.wrmsr(msr, value);
            self.track_timer_mode(before);
            r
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
    /// page isn't the APIC's, and then nothing changes; otherwise the write's effect. A write that
    /// changes the timer mode disarms the timer.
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
            final(self)@.2 == deadline_after(old(self)@.1, final(self)@.1, old(self)@.2),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN != 0 && self.base & EXTD == 0 {
            let before = self.regs.timer_mode();
            let r = self.regs.xapic_write(i, value);
            self.track_timer_mode(before);
            Some(r)
        } else {
            None
        }
    }
}

} // verus!
