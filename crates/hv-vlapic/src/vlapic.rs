// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's vLAPIC: its registers, its IA32_APIC_BASE, whose mode decides which interface reaches
//! the registers, its TSC-deadline timer, its local interrupts, its IPIs' sends and receipts, the
//! VMM's fixed interrupts, CR8, and the interrupt that hv injects next, verified against
//! hv-hwspec's models of IA32_APIC_BASE's writes (`hv_hwspec::msr`), of fixed interrupts
//! (`hv_hwspec::lapic`), of the local APIC across power-up, INIT, and changes of mode
//! (`hv_hwspec::lapic::mode`), of the timer (`hv_hwspec::lapic::timer`), of local interrupts
//! (`hv_hwspec::lapic::local`), and of IPIs (`hv_hwspec::lapic::ipi`). Each operation that can
//! detect an error raises the error interrupt for the first one since the last ESR write.

use vstd::prelude::*;

use crate::count::Counter;
use crate::local::{Pin, PinReceipt, Signal};
use crate::registers::state::{STATE_DWORDS, same_state};
use crate::registers::{Effect, Registers};

#[cfg(verus_only)]
use crate::fixed::spec::undispatch;
#[cfg(verus_only)]
use crate::local::spec::{lint_delivers, pin_received, pulse_allows, view_signal};
#[cfg(verus_only)]
use crate::registers::proofs::{lemma_lint_entry, lemma_registers_ids, lemma_registers_wf};
#[cfg(verus_only)]
use crate::registers::spec::to_x2apic;
#[cfg(verus_only)]
use crate::registers::state::proofs::lemma_state_unique;
#[cfg(verus_only)]
use crate::registers::state::spec::{loaded, state_allows, state_valid};
#[cfg(verus_only)]
use crate::regs::VERSION;
#[cfg(verus_only)]
use hv_hwspec::lapic::Lapic;
#[cfg(verus_only)]
use hv_hwspec::lapic::access::{Apic, read_allows, reserved_access_allows, write_allows};
#[cfg(verus_only)]
use hv_hwspec::lapic::ipi::{receive_allows, send_allows};
#[cfg(verus_only)]
use hv_hwspec::lapic::local::{self, error_allows, lint_allows};
#[cfg(verus_only)]
use hv_hwspec::lapic::mode::{
    apic_wf, init, msr_interface, page_interface, power_up, transition_allows,
};
#[cfg(verus_only)]
use hv_hwspec::lapic::regs::{rdmsr_faults, wrmsr_faults, x2apic_reg, xapic_reg};
#[cfg(verus_only)]
use hv_hwspec::lapic::timer::{
    count_due, count_expire_allows, deadline_after, deadline_read_allows, deadline_write_allows,
    due, expire_allows, timer_mode,
};
#[cfg(verus_only)]
use hv_hwspec::lapic::{
    cr8_from_tpr, dispatch, pending, receive_fixed, software_enabled, tpr_from_cr8,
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

/// Where the VMM directs an interrupt: an APIC bus destination, or a VP's local interrupt pin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Destination {
    Physical(u64),
    Logical(u64),
    Pin(u64),
}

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

    /// A globally enabled APIC can receive messages on the APIC bus, regardless of software enable.
    pub fn on_bus(&self) -> (r: bool)
        ensures
            r == (apic_mode(self@.0) is XApic || apic_mode(self@.0) is X2Apic),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        self.base & EN != 0
    }

    /// The registers.
    pub fn registers(&self) -> (r: &Registers)
        ensures
            r@ == self@.1,
    {
        &self.regs
    }

    /// The x2APIC ID, which `InitialApicId` reads (docs/abi.md, "Stage B").
    pub fn id(&self) -> (r: u32)
        ensures
            r == self@.1.x2apic_id,
    {
        self.regs.id()
    }

    /// Whether a VMM interrupt names this VP. Bus messages use this vLAPIC's own mode, whereas
    /// a pin is wired to the full APIC ID even when the APIC is off.
    pub fn is_destination(&self, destination: Destination) -> (r: bool)
        ensures
            r == destination.names(self@.0, self@.1),
    {
        let (dest, logical) = match destination {
            Destination::Pin(id) => return id == self.id() as u64,
            Destination::Physical(id) => (id, false),
            Destination::Logical(id) => (id, true),
        };
        if !self.on_bus() {
            return false;
        }
        proof {
            lemma_apic_mode(self.base);
        }
        crate::ipi::matches_explicit(
            &self.regs.dest(),
            dest,
            logical,
            self.base & EXTD != 0,
            Ghost(self@.1),
        )
    }

    /// Sets the APIC ID to `id`, as a write of `InitialApicId` does (docs/abi.md, "Stage B"): the
    /// x2APIC ID becomes `id`, and the xAPIC ID, whose writes the vLAPIC ignores, its bits 7:0, as
    /// at power-up.
    pub fn set_id(&mut self, id: u32)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == (Apic { x2apic_id: id, xapic_id: id as u8, ..old(self)@.1 }),
            final(self)@.2 == old(self)@.2,
    {
        self.regs.set_id(id);
    }

    /// The registers hold a flag per vector in each vector register, and seven LVT entries
    /// (hv-hwspec's `apic_wf`).
    pub proof fn lemma_wf(&self)
        ensures
            apic_wf(self@.1),
    {
        lemma_registers_wf(self.regs);
    }

    /// The registers report the vLAPIC's version (`regs::VERSION`), their xAPIC ID is their x2APIC
    /// ID's bits 7:0, since the vLAPIC ignores writes to the xAPIC ID (docs/architecture/vlapic.md),
    /// and their CMCI entry, which the vLAPIC doesn't have, is masked.
    pub proof fn lemma_ids(&self)
        ensures
            self@.1.version == VERSION,
            self@.1.xapic_id == self@.1.x2apic_id as u8,
            self@.1.lvt[0] == hv_hwspec::lapic::access::LVT_MASK,
    {
        lemma_registers_ids(self.regs);
    }

    /// The `APIC` state of `GetVpState` (docs/abi.md, "Stage B"): the registers as the vLAPIC's
    /// mode reads them, with IRR bit 2 set if the VP has a pending NMI (`nmi`).
    pub fn state(&self, nmi: bool) -> (s: [u32; STATE_DWORDS])
        ensures
            state_allows(self@.1, apic_mode(self@.0) is X2Apic, nmi, s@),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        self.regs.state(self.base & EN != 0 && self.base & EXTD != 0, nmi)
    }

    /// `SetVpState` of the `APIC` state `s` (docs/abi.md, "Stage B"): whether IRR bit 2 holds a
    /// pending NMI if the vLAPIC can hold `s` in its mode, and the vLAPIC then reports `s`; `None`
    /// otherwise, and nothing changes. With the APIC globally disabled, the registers hold the
    /// state that INIT left, which only that same state restores. A change of the timer's mode
    /// disarms the timer.
    pub fn set_state(&mut self, s: &[u32; STATE_DWORDS]) -> (r: Option<bool>)
        ensures
            final(self)@.0 == old(self)@.0,
            r is None ==> final(self)@ == old(self)@,
            (apic_mode(old(self)@.0) is XApic || apic_mode(old(self)@.0) is X2Apic) && r is Some
                ==> final(self)@.1 == loaded(old(self)@.1, apic_mode(old(self)@.0) is X2Apic, s@),
            r matches Some(nmi) ==> state_allows(
                final(self)@.1,
                apic_mode(old(self)@.0) is X2Apic,
                nmi,
                s@,
            ),
            (apic_mode(old(self)@.0) is XApic || apic_mode(old(self)@.0) is X2Apic) ==> (r is Some
                <==> state_valid(old(self)@.1, apic_mode(old(self)@.0) is X2Apic, s@)),
            !(apic_mode(old(self)@.0) is XApic || apic_mode(old(self)@.0) is X2Apic)
                ==> final(self)@ == old(self)@,
            !(apic_mode(old(self)@.0) is XApic || apic_mode(old(self)@.0) is X2Apic) ==> (r is Some
                <==> state_allows(old(self)@.1, false, s@[21] & 4 != 0, s@)),
            r is Some ==> final(self)@.2 == deadline_after(
                old(self)@.1,
                final(self)@.1,
                old(self)@.2,
            ),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN == 0 {
            let nmi = s[21] & 4 != 0;
            let current = self.regs.state(false, nmi);
            if same_state(s, &current) {
                return Some(nmi);
            }
            proof {
                if state_allows(self@.1, false, nmi, s@) {
                    lemma_state_unique(self@.1, false, nmi, s@, current@);
                }
            }
            return None;
        }
        let before = self.regs.timer_mode();
        let r = self.regs.set_state(s, self.base & EXTD != 0);
        if r.is_some() {
            self.track_timer_mode(before);
        }
        r
    }

    /// Whether `set_state` would take `APIC` state `s`, checked without changing anything: so a
    /// caller that checks other inputs too can refuse the call before it changes anything.
    pub fn takes_state(&self, s: &[u32; STATE_DWORDS]) -> (r: bool)
        ensures
            (apic_mode(self@.0) is XApic || apic_mode(self@.0) is X2Apic) ==> (r <==> state_valid(
                self@.1,
                apic_mode(self@.0) is X2Apic,
                s@,
            )),
            !(apic_mode(self@.0) is XApic || apic_mode(self@.0) is X2Apic) ==> (r <==> state_allows(
                self@.1,
                false,
                s@[21] & 4 != 0,
                s@,
            )),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN == 0 {
            let nmi = s[21] & 4 != 0;
            let current = self.regs.state(false, nmi);
            proof {
                if state_allows(self@.1, false, nmi, s@) {
                    lemma_state_unique(self@.1, false, nmi, s@, current@);
                }
            }
            return same_state(s, &current);
        }
        self.regs.holds(s, self.base & EXTD != 0)
    }

    /// Whether a WRMSR of `value` to IA32_APIC_BASE raises #GP while it holds `from`, on a VP whose
    /// physical addresses have `maxphyaddr` bits (`set_apic_base`): so a caller that writes several
    /// values in turn can check them all before it writes any.
    pub fn base_write_faults(from: u64, value: u64, maxphyaddr: u64) -> (r: bool)
        requires
            maxphyaddr < 64,
        ensures
            r == apic_base_write_faults(true, false, maxphyaddr, from, value),
    {
        proof {
            lemma_apic_mode(from);
            lemma_apic_mode(value);
            lemma_reserved(value, maxphyaddr);
        }
        let (from_en, from_x2) = (from & EN != 0, from & EXTD != 0);
        let (to_en, to_x2) = (value & EN != 0, value & EXTD != 0);
        let reserved = value & (0x2ff | u64::MAX << maxphyaddr) != 0;
        let invalid = !to_en && to_x2;
        let leaves_x2apic = from_en && from_x2 && to_en && !to_x2;
        let skips_xapic = !from_en && !from_x2 && to_x2;
        reserved || invalid || leaves_x2apic || skips_xapic
    }

    /// Whether a WRMSR of `value` to IA32_APIC_BASE while it holds `from`, which doesn't fault,
    /// changes the mode to or from the disabled state, and so leaves the registers that INIT leaves
    /// (`set_apic_base`).
    pub fn base_write_resets(from: u64, value: u64) -> (r: bool)
        ensures
            r == (apic_mode(from) != apic_mode(value) && !(apic_mode(from) is XApic && apic_mode(
                value,
            ) is X2Apic)),
    {
        proof {
            lemma_apic_mode(from);
            lemma_apic_mode(value);
        }
        let (from_en, from_x2) = (from & EN != 0, from & EXTD != 0);
        let (to_en, to_x2) = (value & EN != 0, value & EXTD != 0);
        (from_en != to_en || from_x2 != to_x2) && !(from_en && !from_x2 && to_en && to_x2)
    }

    /// WRMSR of `value` to IA32_APIC_BASE, on a VP whose physical addresses have `maxphyaddr` bits:
    /// `false` if it raises #GP, and then nothing changes. The vLAPIC has an x2APIC, which isn't
    /// locked. A change of mode changes the registers as the SDM says, and the registers that it
    /// leaves undefined take their power-up values: a change to or from the disabled state leaves
    /// the registers that INIT leaves, and the change from xAPIC to x2APIC mode is `to_x2apic`.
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
            ok ==> final(self)@.1 == if apic_mode(old(self)@.0) == apic_mode(value) {
                old(self)@.1
            } else if apic_mode(old(self)@.0) is XApic && apic_mode(value) is X2Apic {
                to_x2apic(old(self)@.1)
            } else {
                init(old(self)@.1)
            },
            ok ==> final(self)@.2 == deadline_after(old(self)@.1, final(self)@.1, old(self)@.2),
    {
        if Self::base_write_faults(self.base, value, maxphyaddr) {
            return false;
        }
        proof {
            lemma_apic_mode(self.base);
            lemma_apic_mode(value);
            lemma_registers_wf(self.regs);
        }
        let (from_en, from_x2) = (self.base & EN != 0, self.base & EXTD != 0);
        let (to_en, to_x2) = (value & EN != 0, value & EXTD != 0);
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
            r == if timer_mode(self@.1) == 2 {
                self@.2
            } else {
                0
            },
    {
        if self.regs.timer_mode() == 2 {
            self.deadline
        } else {
            0
        }
    }

    /// IA32_TSC_DEADLINE as the vLAPIC keeps it, whatever the timer's mode: what RDMSR reads in
    /// TSC-deadline mode (`tsc_deadline`).
    pub fn deadline(&self) -> (r: u64)
        ensures
            r == self@.2,
    {
        self.deadline
    }

    /// WRMSR of `value` to IA32_TSC_DEADLINE: in TSC-deadline mode, a nonzero value arms the timer
    /// and 0 disarms it; the other modes ignore the write.
    pub fn set_tsc_deadline(&mut self, value: u64)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == old(self)@.1,
            deadline_write_allows(old(self)@.1, old(self)@.2, value, final(self)@.2),
            final(self)@.2 == if timer_mode(old(self)@.1) == 2 {
                value
            } else {
                old(self)@.2
            },
    {
        if self.regs.timer_mode() == 2 {
            self.deadline = value;
        }
    }

    /// Disarms the timer whatever its mode: IA32_TSC_DEADLINE becomes 0, as the VMM's write of 0
    /// to the register in the VP's setup leaves it (hv-vp's `Vps::set`), where no guest write is
    /// involved.
    pub fn disarm(&mut self)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == old(self)@.1,
            final(self)@.2 == 0,
    {
        self.deadline = 0;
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
    /// LVT timer entry's vector unless the entry is masked, and the result is `true`. An illegal
    /// vector raises the error interrupt.
    pub fn expire(&mut self, tsc: u64) -> (r: bool)
        ensures
            r == due(old(self)@.1, old(self)@.2, tsc),
            final(self)@.0 == old(self)@.0,
            r ==> exists|mid: Apic|
                #![trigger error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)]
                expire_allows(old(self)@.1, old(self)@.2, mid, final(self)@.2) && error_allows(
                    old(self)@.1.ints.errors,
                    mid,
                    final(self)@.1,
                ),
            !r ==> final(self)@ == old(self)@,
    {
        if self.regs.timer_mode() == 2 && self.deadline != 0 && tsc >= self.deadline {
            let errors = self.regs.errors();
            self.regs.fire_timer();
            let ghost mid = self.regs@;
            self.regs.raise_error(errors);
            self.deadline = 0;
            assert(expire_allows(old(self)@.1, old(self)@.2, mid, self@.2) && error_allows(
                old(self)@.1.ints.errors,
                mid,
                self@.1,
            ));
            true
        } else {
            false
        }
    }

    /// The timer's count `count` at clock value `now`, in the one-shot and periodic modes: if an
    /// interrupt of it is due and its floor has passed, the vLAPIC takes the LVT timer entry's
    /// vector, the count goes on or stops, and the result is `true` (`Counter::expire`, with the
    /// floor `floor`). An illegal vector raises the error interrupt.
    pub fn expire_count(&mut self, count: &mut Counter, now: u64, floor: u64) -> (r: bool)
        requires
            old(count).wf(old(self)@.1),
        ensures
            final(count).wf(final(self)@.1),
            final(self)@.0 == old(self)@.0,
            final(self)@.2 == old(self)@.2,
            r == (count_due(old(self)@.1, old(count)@, now as nat) && old(count).held() <= now),
            r ==> final(count).held() == if now + floor <= u64::MAX {
                now + floor
            } else {
                u64::MAX as int
            },
            r ==> exists|mid: Apic|
                #![trigger error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)]
                count_expire_allows(old(self)@.1, old(count)@, now as nat, mid, final(count)@)
                    && error_allows(old(self)@.1.ints.errors, mid, final(self)@.1),
            !r ==> *final(count) == *old(count) && final(self)@ == old(self)@,
    {
        let ghost (a, c) = (self.regs@, count@);
        let r = count.expire(&mut self.regs, now, floor);
        proof {
            if r {
                let mid = choose|mid: Apic|
                    #![trigger error_allows(a.ints.errors, mid, self.regs@)]
                    count_expire_allows(a, c, now as nat, mid, count@) && error_allows(
                        a.ints.errors,
                        mid,
                        self.regs@,
                    );
                assert(count_expire_allows(a, c, now as nat, mid, count@));
                assert(error_allows(old(self)@.1.ints.errors, mid, self@.1));
            }
        }
        r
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
    /// changes the timer mode disarms the timer, and a SELF IPI with an illegal vector raises the
    /// error interrupt.
    pub fn wrmsr(&mut self, msr: u32, value: u64) -> (r: Option<Effect>)
        ensures
            r is None <==> !msr_interface(apic_mode(old(self)@.0)) || wrmsr_faults(
                VERSION,
                msr,
                value,
            ),
            r is None ==> final(self)@ == old(self)@,
            final(self)@.0 == old(self)@.0,
            r matches Some(e) ==> exists|mid: Apic|
                #![trigger error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)]
                write_allows(old(self)@.1, mid, x2apic_reg(VERSION, msr).unwrap(), true, value, e@)
                    && error_allows(old(self)@.1.ints.errors, mid, final(self)@.1),
            final(self)@.2 == deadline_after(old(self)@.1, final(self)@.1, old(self)@.2),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN != 0 && self.base & EXTD != 0 {
            let before = self.regs.timer_mode();
            let errors = self.regs.errors();
            let r = self.regs.wrmsr(msr, value);
            let ghost mid = self.regs@;
            self.regs.raise_error(errors);
            self.track_timer_mode(before);
            assert(r matches Some(e) ==> write_allows(
                old(self)@.1,
                mid,
                x2apic_reg(VERSION, msr).unwrap(),
                true,
                value,
                e@,
            ) && error_allows(old(self)@.1.ints.errors, mid, self@.1));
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
    /// changes the timer mode disarms the timer, and one that records an error raises the error
    /// interrupt.
    pub fn xapic_write(&mut self, i: u64, value: u32) -> (r: Option<Effect>)
        ensures
            r is None <==> !page_interface(apic_mode(old(self)@.0)),
            r is None ==> final(self)@ == old(self)@,
            final(self)@.0 == old(self)@.0,
            r matches Some(e) ==> exists|mid: Apic|
                #![trigger error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)]
                match xapic_reg(VERSION, i) {
                    Some(reg) => write_allows(old(self)@.1, mid, reg, false, value as u64, e@),
                    None => reserved_access_allows(old(self)@.1, mid) && e is None,
                } && error_allows(old(self)@.1.ints.errors, mid, final(self)@.1),
            final(self)@.2 == deadline_after(old(self)@.1, final(self)@.1, old(self)@.2),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN != 0 && self.base & EXTD == 0 {
            let before = self.regs.timer_mode();
            let errors = self.regs.errors();
            let r = self.regs.xapic_write(i, value);
            let ghost mid = self.regs@;
            self.regs.raise_error(errors);
            self.track_timer_mode(before);
            assert(match xapic_reg(VERSION, i) {
                Some(reg) => write_allows(old(self)@.1, mid, reg, false, value as u64, r@),
                None => reserved_access_allows(old(self)@.1, mid) && r is None,
            } && error_allows(old(self)@.1.ints.errors, mid, self@.1));
            Some(r)
        } else {
            None
        }
    }

    /// An interrupt signaled at `pin`, and what it signals to the VP directly; a fixed interrupt
    /// goes into the IRR. With the APIC globally disabled, LINT0 is the VP's INTR input, which
    /// delivers an external interrupt from the VMM's PIC, and LINT1 its NMI input. An illegal
    /// vector raises the error interrupt.
    pub fn lint(&mut self, pin: Pin) -> (r: Option<Signal>)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.2 == old(self)@.2,
            exists|mid: Apic|
                #![trigger error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)]
                lint_delivers(old(self)@.1, apic_mode(old(self)@.0), pin@, mid, view_signal(r))
                    && error_allows(old(self)@.1.ints.errors, mid, final(self)@.1),
    {
        self.pulse(pin).signal()
    }

    /// Deliver a pin pulse and report the fixed vector, direct signal, or drop at this receiver.
    /// Deciding this from the IRR afterwards would miss an already pending vector or an error.
    pub fn pulse(&mut self, pin: Pin) -> (r: PinReceipt)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.2 == old(self)@.2,
            pulse_allows(old(self)@.1, apic_mode(old(self)@.0), pin@, final(self)@.1, r),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN == 0 {
            let r = PinReceipt::Signal(
                match pin {
                    Pin::Lint0 => Signal::ExtInt,
                    Pin::Lint1 => Signal::Nmi,
                },
            );
            assert(pin_received(old(self)@.1, apic_mode(old(self)@.0), pin@, old(self)@.1, r)
                && error_allows(old(self)@.1.ints.errors, old(self)@.1, self@.1));
            return r;
        }
        let errors = self.regs.errors();
        let r = self.regs.pulse(pin);
        let ghost mid = self.regs@;
        self.regs.raise_error(errors);
        assert(pin_received(old(self)@.1, apic_mode(old(self)@.0), pin@, mid, r) && error_allows(
            old(self)@.1.ints.errors,
            mid,
            self@.1,
        ));
        r
    }

    /// Whether the vLAPIC accepts the interrupts of the VMM's PIC, which hv injects as external
    /// interrupts: whether an interrupt at LINT0 delivers an external interrupt, and leaves the
    /// registers as they are. It does with the APIC globally disabled, where LINT0 is the VP's
    /// INTR input, and with LINT0's LVT entry unmasked in ExtINT mode, as KVM decides for a PIC
    /// that user space keeps (`kvm_apic_accept_pic_intr`).
    pub fn accepts_pic(&self) -> (r: bool)
        ensures
            r == lint_allows(
                self@.1,
                apic_mode(self@.0),
                local::Pin::Lint0,
                self@.1,
                Some(local::Signal::ExtInt),
            ),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN == 0 {
            return true;
        }
        let entry = self.regs.lint0();
        proof {
            lemma_lint_entry(entry);
        }
        entry & 0x1_0000 == 0 && (entry >> 8u32) & 7 == 7
    }

    /// Records the errors that sending the IPI with ICR value `icr`, which an ICR write returned,
    /// detects, and raises the error interrupt for the first one. The vLAPIC sends lowest-priority
    /// IPIs, so the IPI goes out.
    pub fn send(&mut self, icr: u64)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.2 == old(self)@.2,
            exists|mid: Apic|
                #![trigger error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)]
                {
                    &&& send_allows(
                        old(self)@.1.ints.errors,
                        icr,
                        apic_mode(old(self)@.0) is X2Apic,
                        true,
                        mid.ints.errors,
                    )
                    &&& mid == (Apic {
                        ints: Lapic { errors: mid.ints.errors, ..old(self)@.1.ints },
                        ..old(self)@.1
                    })
                    &&& error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)
                },
    {
        proof {
            lemma_apic_mode(self.base);
        }
        let x2apic = self.base & EN != 0 && self.base & EXTD != 0;
        let errors = self.regs.errors();
        self.regs.send(icr, x2apic);
        let ghost mid = self.regs@;
        self.regs.raise_error(errors);
        assert(x2apic == (apic_mode(old(self)@.0) is X2Apic));
        assert(send_allows(
            old(self)@.1.ints.errors,
            icr,
            apic_mode(old(self)@.0) is X2Apic,
            true,
            mid.ints.errors,
        ) && error_allows(old(self)@.1.ints.errors, mid, self@.1));
    }

    /// Takes the IPI with ICR value `icr`, sent in x2APIC mode (if `x2apic`) or in xAPIC mode, as
    /// one of its receivers. An illegal vector raises the error interrupt. A globally disabled
    /// vLAPIC takes nothing, as a processor's doesn't.
    pub fn accept(&mut self, icr: u64, x2apic: bool)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.2 == old(self)@.2,
            !(apic_mode(old(self)@.0) is XApic || apic_mode(old(self)@.0) is X2Apic)
                ==> final(self)@ == old(self)@,
            (apic_mode(old(self)@.0) is XApic || apic_mode(old(self)@.0) is X2Apic) ==> exists|
                mid: Apic,
            |
                #![trigger error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)]
                receive_allows(old(self)@.1, mid, icr, x2apic) && error_allows(
                    old(self)@.1.ints.errors,
                    mid,
                    final(self)@.1,
                ),
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN == 0 {
            return;
        }
        let errors = self.regs.errors();
        self.regs.accept(icr, x2apic);
        let ghost mid = self.regs@;
        self.regs.raise_error(errors);
        assert(receive_allows(old(self)@.1, mid, icr, x2apic) && error_allows(
            old(self)@.1.ints.errors,
            mid,
            self@.1,
        ));
    }

    /// A fixed interrupt with `vector` that the VMM asserts for its device models, level-triggered
    /// if `level` holds. An illegal vector raises the error interrupt. A globally disabled vLAPIC
    /// takes nothing; a software-disabled one drops legal vectors even if already pending, and an
    /// illegal one, whose error it records, requests nothing there: its IRR and TMR stay.
    pub fn assert_fixed(&mut self, vector: u8, level: bool)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.2 == old(self)@.2,
            vector >= 16 && !software_enabled(old(self)@.1.ints) ==> final(self)@ == old(self)@,
            !software_enabled(old(self)@.1.ints) ==> final(self)@.1.ints.irr == old(
                self,
            )@.1.ints.irr && final(self)@.1.ints.tmr == old(self)@.1.ints.tmr,
            !(apic_mode(old(self)@.0) is XApic || apic_mode(old(self)@.0) is X2Apic)
                ==> final(self)@ == old(self)@,
            (apic_mode(old(self)@.0) is XApic || apic_mode(old(self)@.0) is X2Apic) ==> exists|
                mid: Apic,
            |
                #![trigger error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)]
                {
                    &&& receive_fixed(old(self)@.1.ints, mid.ints, vector, level)
                    &&& mid == (Apic { ints: mid.ints, ..old(self)@.1 })
                    &&& error_allows(old(self)@.1.ints.errors, mid, final(self)@.1)
                },
    {
        proof {
            lemma_apic_mode(self.base);
        }
        if self.base & EN == 0 {
            return;
        }
        let errors = self.regs.errors();
        self.regs.receive(vector, level);
        let ghost mid = self.regs@;
        self.regs.raise_error(errors);
        assert(receive_fixed(old(self)@.1.ints, mid.ints, vector, level) && error_allows(
            old(self)@.1.ints.errors,
            mid,
            self@.1,
        ));
    }

    /// The vector that the vLAPIC dispatches to the VP next, once the VP can take an interrupt:
    /// the highest one requested, if its class is above the processor-priority class.
    pub fn pending(&self) -> (r: Option<u8>)
        ensures
            r == pending(self@.1.ints),
    {
        self.regs.pending()
    }

    /// Dispatches `vector`, which `pending` returned, as hv injects it into the VP: it moves from
    /// the IRR to the ISR.
    pub fn dispatch(&mut self, vector: u8)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == (Apic { ints: dispatch(old(self)@.1.ints, vector), ..old(self)@.1 }),
            final(self)@.2 == old(self)@.2,
    {
        self.regs.dispatch(vector);
    }

    /// Undoes `dispatch(vector)`, as hv takes back an injection that an exit's handling displaces
    /// before the VP ran any of its handler: the vector leaves the ISR, and a legal one, 16 or
    /// above, is requested again (`fixed::spec::undispatch`, which `fixed::proofs::lemma_undispatch`
    /// shows is `dispatch`'s inverse). Its ISR bit may be clear already, if an EOI ended its service
    /// meanwhile, and a request that arrived meanwhile keeps its IRR bit set, so one delivery serves
    /// both, as the IRR coalesces requests.
    pub fn undispatch(&mut self, vector: u8)
        ensures
            final(self)@.0 == old(self)@.0,
            final(self)@.1 == (Apic {
                ints: undispatch(old(self)@.1.ints, vector),
                ..old(self)@.1
            }),
            final(self)@.2 == old(self)@.2,
    {
        self.regs.undispatch(vector);
    }

    /// What a MOV from CR8 reads: the task-priority class.
    pub fn cr8(&self) -> (r: u64)
        ensures
            r == cr8_from_tpr(self@.1.ints.tpr),
    {
        self.regs.cr8()
    }

    /// A MOV to CR8 of `value`: `false` if it sets one of bits 63:4, which are reserved, so that it
    /// raises #GP, and then nothing changes; otherwise the TPR's class becomes `value`.
    pub fn set_cr8(&mut self, value: u64) -> (ok: bool)
        ensures
            ok == (value >> 4u64 == 0),
            final(self)@.0 == old(self)@.0,
            final(self)@.2 == old(self)@.2,
            !ok ==> final(self)@ == old(self)@,
            ok ==> final(self)@.1 == (Apic {
                ints: Lapic { tpr: tpr_from_cr8(value), ..old(self)@.1.ints },
                ..old(self)@.1
            }),
    {
        if value >> 4u64 != 0 {
            return false;
        }
        self.regs.set_cr8(value);
        true
    }
}

} // verus!
