// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's registers, but the timer's: what reading them returns and what writing them does,
//! in either mode, verified against hv-hwspec's model of the local APIC's register reads and
//! writes (`hv_hwspec::lapic::access`).

use vstd::prelude::*;

use crate::fixed::Fixed;
use crate::ipi::{Delivery, Dest, delivery_mode};
use crate::local::{Pin, PinReceipt, Signal};
use crate::regs::{Lvt, Reg, VERSION};

#[cfg(verus_only)]
use crate::fixed::proofs::lemma_fixed_wf;
#[cfg(verus_only)]
use crate::fixed::spec::undispatch;
#[cfg(verus_only)]
use crate::ipi::spec::dest_matches;
#[cfg(verus_only)]
use crate::local::spec::{lint_delivers, pin_received, view_signal};
#[cfg(verus_only)]
use crate::regs::spec::word_in_range;
#[cfg(verus_only)]
use hv_hwspec::lapic::Lapic;
#[cfg(verus_only)]
use hv_hwspec::lapic::access::{
    Apic, LVT_MASK, lvt_index, masked_lvt, read_allows, reserved_access_allows, write_allows,
};
#[cfg(verus_only)]
use hv_hwspec::lapic::ipi::{receive_allows, send_allows};
#[cfg(verus_only)]
use hv_hwspec::lapic::local::error_allows;
#[cfg(verus_only)]
use hv_hwspec::lapic::mode::{init, power_up, transition_allows};
#[cfg(verus_only)]
use hv_hwspec::lapic::regs::{
    lvt_status_bits, lvt_writable_bits, rdmsr_faults, writable, wrmsr_faults, x2apic_reg, xapic_reg,
};
#[cfg(verus_only)]
use hv_hwspec::lapic::timer::timer_mode;
#[cfg(verus_only)]
use hv_hwspec::lapic::{
    cr8_from_tpr, dispatch, pending, receive_fixed, software_enabled, tpr_from_cr8,
};
#[cfg(verus_only)]
use hv_hwspec::msr::ApicMode;
#[cfg(verus_only)]
use spec::to_x2apic;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod state;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::*;

verus! {

/// The vLAPIC's registers, but the timer's. Their view is hv-hwspec's `lapic::access::Apic`, whose
/// xAPIC ID is the x2APIC ID's bits 7:0: the vLAPIC ignores writes to the xAPIC ID
/// (docs/architecture/vlapic.md), which hv-hwspec allows, so the two never part.
pub struct Registers {
    x2apic_id: u32,
    fixed: Fixed,
    esr: u32,
    ldr: u32,
    dfr: u32,
    icr: u64,
    /// The LVT entries, in `Lvt`'s order.
    lvt: [u32; 6],
}

/// What a register write does besides changing the registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    None,
    /// An EOI message for this vector, for the I/O APICs.
    EoiBroadcast(u8),
    /// The IPI that this ICR value describes, to send.
    Ipi(u64),
    /// A write of this value to a timer register, for the timer.
    Timer(Reg, u32),
}

/// The logical x2APIC ID that x2APIC mode derives from x2APIC ID `id`: the cluster ID, the ID's
/// bits 19:4, in bits 31:16, and the bit that the ID's bits 3:0 select in bits 15:0.
pub fn logical_id(id: u32) -> (r: u32)
    ensures
        r as u64 == hv_hwspec::apic::logical_id(id),
{
    proof {
        lemma_logical_id(id);
    }
    (((id & 0xf_fff0) >> 4u32) << 16u32) | (1u32 << (id & 0xf))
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

/// The bits of LVT entry `e` that software can write, and its read-only status bits.
fn lvt_bits(e: Lvt) -> (r: (u64, u64))
    ensures
        r == (lvt_writable_bits(e@), lvt_status_bits(e@)),
{
    proof {
        lemma_lvt_bits();
    }
    match e {
        Lvt::Timer => (0x7_00ff, 0x1000),
        Lvt::Error => (0x1_00ff, 0x1000),
        Lvt::Lint0 | Lvt::Lint1 => (0x1_a7ff, 0x5000),
        Lvt::Thermal | Lvt::Perf => (0x1_07ff, 0x1000),
    }
}

impl Registers {
    /// The registers after power-up or reset of the VP whose x2APIC ID is `id`, as the model gives
    /// them (§13.4.7.1): the xAPIC ID is the ID's bits 7:0, the fixed-interrupt state is
    /// `Fixed::power_up`'s, the ESR, the LDR, and the ICR are 0, the DFR reads all ones, and every
    /// LVT entry is masked.
    pub fn power_up(id: u32) -> (r: Self)
        ensures
            r@ == power_up(id, VERSION),
    {
        let r = Registers {
            x2apic_id: id,
            fixed: Fixed::power_up(),
            esr: 0,
            ldr: 0,
            dfr: 0xf000_0000,
            icr: 0,
            lvt: [0x1_0000, 0x1_0000, 0x1_0000, 0x1_0000, 0x1_0000, 0x1_0000],
        };
        proof {
            lemma_power_up(id);
        }
        assert(r@.lvt =~= Seq::new(7, |_i: int| LVT_MASK));
        r
    }

    /// An INIT, or a change of mode to or from the disabled state: the IDs stay, and every other
    /// register takes its power-up value (§13.4.7.3, §13.12.5.1).
    pub fn init(&mut self)
        ensures
            final(self)@ == init(old(self)@),
    {
        *self = Registers::power_up(self.x2apic_id);
    }

    /// The change from xAPIC to x2APIC mode: the registers keep their values, but the LDR, the
    /// xAPIC ID, and ICR bits 63:32, which the SDM doesn't preserve, take their power-up values
    /// (§13.12.5.1).
    pub fn to_x2apic(&mut self)
        ensures
            final(self)@ == to_x2apic(old(self)@),
            transition_allows(old(self)@, ApicMode::XApic, ApicMode::X2Apic, final(self)@),
    {
        proof {
            lemma_x2apic_icr(self.icr);
            lemma_fixed_wf(self.fixed);
        }
        self.ldr = 0;
        self.icr &= 0xffff_ffff;
    }

    /// The timer mode that the LVT timer entry selects, its bits 18:17.
    pub fn timer_mode(&self) -> (r: u64)
        ensures
            r == timer_mode(self@),
    {
        proof {
            lemma_timer_mode(self.lvt[0]);
        }
        (self.lvt[0] as u64 >> 17u64) & 3
    }

    /// Whether the LVT timer entry is masked.
    pub fn timer_masked(&self) -> (r: bool)
        ensures
            r == (self@.lvt[lvt_index(hv_hwspec::lapic::regs::Lvt::Timer)] & LVT_MASK != 0),
    {
        self.lvt[0] & 0x1_0000 != 0
    }

    /// LINT0's LVT entry.
    pub fn lint0(&self) -> (r: u32)
        ensures
            r == self@.lvt[lvt_index(hv_hwspec::lapic::regs::Lvt::Lint0)],
    {
        self.lvt[3]
    }

    /// The timer's expiry, as the registers see it: unless the LVT timer entry is masked, the
    /// vLAPIC takes the entry's vector as an edge-triggered fixed interrupt.
    pub fn fire_timer(&mut self)
        ensures
            ({
                let entry = old(self)@.lvt[lvt_index(hv_hwspec::lapic::regs::Lvt::Timer)];
                if entry & LVT_MASK != 0 {
                    final(self)@ == old(self)@
                } else {
                    &&& receive_fixed(
                        old(self)@.ints,
                        final(self)@.ints,
                        (entry & 0xff) as u8,
                        false,
                    )
                    &&& final(self)@ == (Apic { ints: final(self)@.ints, ..old(self)@ })
                }
            }),
    {
        let entry = self.lvt[0];
        if entry & 0x1_0000 == 0 {
            self.fixed.receive((entry & 0xff) as u8, false);
        }
    }

    /// The errors detected since the ESR was last written, in its format.
    pub fn errors(&self) -> (r: u32)
        ensures
            r == self@.ints.errors,
    {
        self.fixed.errors()
    }

    /// Takes an interrupt signaled at `pin` while the APIC is globally enabled, and returns what it
    /// signals to the VP directly. A masked entry, or one with a reserved delivery mode, delivers
    /// nothing. A fixed entry delivers its vector into the IRR, level-triggered if its trigger mode
    /// says so, but LINT1, which doesn't support level-sensitive interrupts, delivers it
    /// edge-triggered. The SMI, NMI, INIT, and ExtINT delivery modes deliver that signal.
    pub fn lint(&mut self, pin: Pin) -> (r: Option<Signal>)
        ensures
            forall|mode: ApicMode|
                (mode is XApic || mode is X2Apic) ==> #[trigger] lint_delivers(
                    old(self)@,
                    mode,
                    pin@,
                    final(self)@,
                    view_signal(r),
                ),
    {
        let r = self.pulse(pin);
        assert forall|mode: ApicMode|
            mode is XApic || mode is X2Apic implies #[trigger] lint_delivers(
            old(self)@,
            mode,
            pin@,
            self@,
            view_signal(r.direct()),
        ) by {
            assert(pin_received(old(self)@, mode, pin@, self@, r));
        }
        r.signal()
    }

    /// Deliver the pulse and retain the distinction between an accepted fixed vector and no signal.
    pub(crate) fn pulse(&mut self, pin: Pin) -> (r: PinReceipt)
        ensures
            forall|mode: ApicMode|
                (mode is XApic || mode is X2Apic) ==> #[trigger] pin_received(
                    old(self)@,
                    mode,
                    pin@,
                    final(self)@,
                    r,
                ),
            !(r is Fixed) ==> final(self)@ == old(self)@,
    {
        let entry = match pin {
            Pin::Lint0 => self.lvt[3],
            Pin::Lint1 => self.lvt[4],
        };
        proof {
            lemma_lint_entry(entry);
        }
        if entry & 0x1_0000 != 0 {
            return PinReceipt::Dropped;
        }
        let mode = (entry >> 8u32) & 7;
        match mode {
            0 => {
                let vector = (entry & 0xff) as u8;
                if vector >= 16 && !self.fixed.software_enabled() {
                    return PinReceipt::Dropped;
                }
                let level = matches!(pin, Pin::Lint0) && entry & 0x8000 != 0;
                self.fixed.receive(vector, level);
                PinReceipt::Fixed(vector)
            },
            2 => PinReceipt::Signal(Signal::Smi),
            4 => PinReceipt::Signal(Signal::Nmi),
            5 => PinReceipt::Signal(Signal::Init),
            7 => PinReceipt::Signal(Signal::ExtInt),
            _ => PinReceipt::Dropped,
        }
    }

    /// Raises the error interrupt if the operation just done detected the first error since the
    /// last ESR write, `before` being the errors detected before it: the LVT error entry's vector,
    /// as an edge-triggered fixed interrupt, unless the entry is masked.
    pub fn raise_error(&mut self, before: u32)
        ensures
            error_allows(before, old(self)@, final(self)@),
            !software_enabled(old(self)@.ints) ==> final(self)@.ints.irr == old(self)@.ints.irr
                && final(self)@.ints.tmr == old(self)@.ints.tmr,
    {
        let entry = self.lvt[5];
        if before == 0 && self.fixed.errors() != 0 && entry & 0x1_0000 == 0 {
            self.fixed.receive((entry & 0xff) as u8, false);
        }
    }

    /// Receives a fixed interrupt with `vector`, level-triggered if `level` holds, such as one
    /// that the VMM asserts for its device models.
    pub fn receive(&mut self, vector: u8, level: bool)
        ensures
            receive_fixed(old(self)@.ints, final(self)@.ints, vector, level),
            final(self)@ == (Apic { ints: final(self)@.ints, ..old(self)@ }),
            vector >= 16 && !software_enabled(old(self)@.ints) ==> final(self)@ == old(self)@,
    {
        self.fixed.receive(vector, level);
    }

    /// The vector that the vLAPIC dispatches to the VP next, once the VP can take an interrupt:
    /// the highest one requested, if its class is above the processor-priority class.
    pub fn pending(&self) -> (r: Option<u8>)
        ensures
            r == pending(self@.ints),
    {
        self.fixed.pending()
    }

    /// Dispatches `vector` to the VP: it moves from the IRR to the ISR.
    pub fn dispatch(&mut self, vector: u8)
        ensures
            final(self)@ == (Apic { ints: dispatch(old(self)@.ints, vector), ..old(self)@ }),
    {
        self.fixed.dispatch(vector);
    }

    /// Undoes `dispatch(vector)`: the vector leaves the ISR, and a legal one is requested again
    /// (`fixed::spec::undispatch`).
    pub fn undispatch(&mut self, vector: u8)
        ensures
            final(self)@ == (Apic { ints: undispatch(old(self)@.ints, vector), ..old(self)@ }),
    {
        self.fixed.undispatch(vector);
    }

    /// What a MOV from CR8 reads: the task-priority class.
    pub fn cr8(&self) -> (r: u64)
        ensures
            r == cr8_from_tpr(self@.ints.tpr),
    {
        self.fixed.cr8()
    }

    /// The x2APIC ID.
    pub fn id(&self) -> (r: u32)
        ensures
            r == self@.x2apic_id,
    {
        self.x2apic_id
    }

    /// Sets the APIC ID to `id`: the x2APIC ID becomes `id`, and the xAPIC ID its bits 7:0, as at
    /// power-up.
    pub fn set_id(&mut self, id: u32)
        ensures
            final(self)@ == (Apic { x2apic_id: id, xapic_id: id as u8, ..old(self)@ }),
    {
        self.x2apic_id = id;
    }

    /// A MOV to CR8 of `value`, whose reserved bits 63:4 the caller checked: the TPR's class
    /// becomes `value`, and its sub-class 0.
    pub fn set_cr8(&mut self, value: u64)
        ensures
            final(self)@ == (Apic {
                ints: Lapic { tpr: tpr_from_cr8(value), ..old(self)@.ints },
                ..old(self)@
            }),
    {
        self.fixed.set_cr8(value);
    }

    /// What the IPI send path needs of this vLAPIC: its IDs, its LDR and DFR, and whether it's
    /// software-enabled.
    pub fn dest(&self) -> (r: Dest)
        ensures
            dest_matches(r, self@),
    {
        Dest {
            x2apic_id: self.x2apic_id,
            xapic_id: self.x2apic_id as u8,
            ldr: self.ldr,
            dfr: self.dfr,
            enabled: self.fixed.software_enabled(),
        }
    }

    /// Records the errors that sending the IPI with ICR value `icr`, in x2APIC mode (if `x2apic`)
    /// or in xAPIC mode, detects: a send-illegal-vector error for a fixed or lowest-priority IPI
    /// with vector 0 to 15. The vLAPIC sends lowest-priority IPIs, so the IPI goes out.
    pub fn send(&mut self, icr: u64, x2apic: bool)
        ensures
            send_allows(old(self)@.ints.errors, icr, x2apic, true, final(self)@.ints.errors),
            final(self)@ == (Apic {
                ints: Lapic { errors: final(self)@.ints.errors, ..old(self)@.ints },
                ..old(self)@
            }),
    {
        proof {
            lemma_vector(icr);
        }
        let mode = delivery_mode(icr, x2apic);
        if matches!(mode, Some(Delivery::Fixed) | Some(Delivery::LowestPriority)) && icr & 0xff
            < 16 {
            self.fixed.record_error(0x20);
        }
    }

    /// Takes the IPI with ICR value `icr`, in x2APIC mode (if `x2apic`) or in xAPIC mode, as one of
    /// its receivers: a fixed or lowest-priority IPI as an edge-triggered fixed interrupt with the
    /// ICR's vector. The other delivery modes leave the registers as they are, for the VP to act
    /// on.
    pub fn accept(&mut self, icr: u64, x2apic: bool)
        ensures
            receive_allows(old(self)@, final(self)@, icr, x2apic),
    {
        proof {
            lemma_vector(icr);
        }
        let mode = delivery_mode(icr, x2apic);
        if matches!(mode, Some(Delivery::Fixed) | Some(Delivery::LowestPriority)) {
            self.fixed.receive(icr as u8, false);
        }
    }

    /// What reading `r` returns, in x2APIC mode (if `x2apic`) or in xAPIC mode. An x2APIC ICR read
    /// returns the last write, and an xAPIC one reports the IPI delivered. The write-only
    /// registers, which only xAPIC mode lets software read, read 0, and so do the timer's, which
    /// its count holds (`count::Counter`).
    pub fn read(&self, r: Reg, x2apic: bool) -> (value: u64)
        requires
            word_in_range(Some(r)),
        ensures
            read_allows(self@, r@, x2apic, value),
    {
        if x2apic && matches!(r, Reg::Icr) {
            self.icr
        } else {
            self.read32(r, x2apic) as u64
        }
    }

    /// `read`, for the registers that 32 bits hold: all but the x2APIC ICR.
    fn read32(&self, r: Reg, x2apic: bool) -> (value: u32)
        requires
            word_in_range(Some(r)),
            !(x2apic && r is Icr),
        ensures
            read_allows(self@, r@, x2apic, value as u64),
    {
        proof {
            lemma_reads(self.x2apic_id as u8, self.icr);
        }
        match r {
            Reg::Id => if x2apic {
                self.x2apic_id
            } else {
                (self.x2apic_id as u8 as u32) << 24u32
            },
            Reg::Version => VERSION,
            Reg::Tpr => self.fixed.tpr() as u32,
            Reg::Ppr => self.fixed.ppr() as u32,
            Reg::Ldr => if x2apic {
                logical_id(self.x2apic_id)
            } else {
                self.ldr
            },
            Reg::Dfr => self.dfr | 0x0fff_ffff,
            Reg::Svr => self.fixed.svr(),
            Reg::Isr(k) => self.fixed.isr().word(k),
            Reg::Tmr(k) => self.fixed.tmr().word(k),
            Reg::Irr(k) => self.fixed.irr().word(k),
            Reg::Esr => self.esr,
            Reg::Lvt(e) => {
                let value = self.lvt[lvt_slot(e)];
                proof {
                    lemma_u32_wide(value);
                }
                value
            },
            Reg::Icr => (self.icr & 0xffff_efff) as u32,
            Reg::IcrHigh => (self.icr >> 32u64) as u32,
            Reg::Eoi | Reg::SelfIpi | Reg::InitialCount | Reg::CurrentCount | Reg::Dcr => 0,
        }
    }

    /// Writes `value` to `r`, in x2APIC mode (if `x2apic`) or in xAPIC mode, for a write that
    /// reaches `r` without a fault, and returns the write's effect. Writes to the xAPIC ID are
    /// ignored.
    pub fn write(&mut self, r: Reg, x2apic: bool, value: u64) -> (e: Effect)
        requires
            x2apic ==> writable(r@, true) && !(r is Dfr) && !(r is IcrHigh),
            !x2apic ==> !(r is SelfIpi),
        ensures
            write_allows(old(self)@, final(self)@, r@, x2apic, value, e@),
    {
        let reserved = r.reserved_bits();
        let kept = value & 0xffff_ffff & !reserved;
        proof {
            lemma_writes(value, reserved);
        }
        match r {
            Reg::Tpr => {
                self.fixed.set_tpr(value as u8);
                Effect::None
            },
            Reg::Eoi => match self.fixed.eoi() {
                Some(vector) => Effect::EoiBroadcast(vector),
                None => Effect::None,
            },
            Reg::Esr => {
                self.esr = self.fixed.take_errors();
                Effect::None
            },
            Reg::Svr => {
                self.fixed.set_svr(kept as u32);
                if kept & 1u64 << 8u64 == 0 {
                    let l = self.lvt;
                    self.lvt = [
                        l[0] | 0x1_0000,
                        l[1] | 0x1_0000,
                        l[2] | 0x1_0000,
                        l[3] | 0x1_0000,
                        l[4] | 0x1_0000,
                        l[5] | 0x1_0000,
                    ];
                    assert(self@.lvt =~= masked_lvt(old(self)@.lvt));
                }
                Effect::None
            },
            Reg::Lvt(entry) => {
                let slot = lvt_slot(entry);
                let (writable_bits, status_bits) = lvt_bits(entry);
                proof {
                    lemma_lvt_bits();
                    lemma_low_bits(value, writable_bits);
                }
                let status = self.lvt[slot] as u64 & status_bits;
                let written = ((value & writable_bits) | status) as u32;
                self.lvt[slot] = if self.fixed.software_enabled() {
                    written
                } else {
                    written | 0x1_0000
                };
                assert(self@.lvt =~= old(self)@.lvt.update(
                    lvt_index(entry@),
                    self.lvt@[slot as int],
                ));
                Effect::None
            },
            Reg::Ldr => {
                self.ldr = (value & 0xff00_0000) as u32;
                Effect::None
            },
            Reg::Dfr => {
                self.dfr = (value & 0xf000_0000) as u32;
                Effect::None
            },
            Reg::Icr => {
                let icr = if x2apic {
                    value
                } else {
                    (self.icr & 0xffff_ffff_0000_0000) | (kept & !0x1000)
                };
                self.icr = icr;
                Effect::Ipi(icr)
            },
            Reg::IcrHigh => {
                self.icr = (self.icr & 0xffff_ffff) | ((value & 0xff00_0000) << 32u64);
                Effect::None
            },
            Reg::SelfIpi => {
                let vector = value as u8;
                if vector < 16 {
                    self.fixed.record_error(0x20);
                }
                self.fixed.receive(vector, false);
                Effect::None
            },
            Reg::InitialCount | Reg::Dcr => Effect::Timer(r, kept as u32),
            Reg::Id
            | Reg::Version
            | Reg::Ppr
            | Reg::Isr(_)
            | Reg::Tmr(_)
            | Reg::Irr(_)
            | Reg::CurrentCount => Effect::None,
        }
    }

    /// RDMSR of `msr` in x2APIC mode: `None` if it raises #GP, and otherwise the value read.
    pub fn rdmsr(&self, msr: u32) -> (r: Option<u64>)
        ensures
            r is None <==> rdmsr_faults(VERSION, msr),
            r matches Some(value) ==> read_allows(
                self@,
                x2apic_reg(VERSION, msr).unwrap(),
                true,
                value,
            ),
    {
        let reg = Reg::rdmsr(msr)?;
        Some(self.read(reg, true))
    }

    /// WRMSR of `value` to `msr` in x2APIC mode: `None` if it raises #GP, which changes nothing,
    /// and otherwise the write's effect.
    pub fn wrmsr(&mut self, msr: u32, value: u64) -> (r: Option<Effect>)
        ensures
            r is None <==> wrmsr_faults(VERSION, msr, value),
            r is None ==> final(self)@ == old(self)@,
            r matches Some(e) ==> write_allows(
                old(self)@,
                final(self)@,
                x2apic_reg(VERSION, msr).unwrap(),
                true,
                value,
                e@,
            ),
    {
        let reg = Reg::wrmsr(msr, value)?;
        Some(self.write(reg, true, value))
    }

    /// A read of index `i` of the xAPIC page, at offset `16 * i`, in xAPIC mode: the register's
    /// value, or 0 at a reserved offset.
    pub fn xapic_read(&self, i: u64) -> (value: u32)
        ensures
            xapic_reg(VERSION, i) matches Some(r) ==> read_allows(self@, r, false, value as u64),
    {
        match Reg::xapic(i) {
            Some(reg) => self.read32(reg, false),
            None => 0,
        }
    }

    /// A write of `value` to index `i` of the xAPIC page in xAPIC mode, and its effect. A write
    /// to a reserved offset changes nothing.
    pub fn xapic_write(&mut self, i: u64, value: u32) -> (e: Effect)
        ensures
            match xapic_reg(VERSION, i) {
                Some(r) => write_allows(old(self)@, final(self)@, r, false, value as u64, e@),
                None => reserved_access_allows(old(self)@, final(self)@) && e is None,
            },
    {
        match Reg::xapic(i) {
            Some(reg) => self.write(reg, false, value as u64),
            None => Effect::None,
        }
    }
}

} // verus!
