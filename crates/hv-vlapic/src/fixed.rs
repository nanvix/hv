// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's fixed interrupts: the IRR, ISR, and TMR, the task and processor priorities,
//! dispatch, and EOIs, verified against hv-hwspec's model of how a local APIC handles them
//! (`hv_hwspec::lapic`).

use vstd::prelude::*;

use crate::vectors::VectorSet;

#[cfg(verus_only)]
use hv_hwspec::lapic::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::{power_up_state, undispatch};

verus! {

/// ESR bit 6, "receive illegal vector" (SDM Vol. 3A §13.5.3).
const RECEIVE_ILLEGAL_VECTOR: u32 = 0x40;

/// The state of a vLAPIC that its fixed interrupts involve. Its view is hv-hwspec's `Lapic`.
pub struct Fixed {
    irr: VectorSet,
    isr: VectorSet,
    tmr: VectorSet,
    tpr: u8,
    svr: u32,
    errors: u32,
}

impl Fixed {
    /// The state after power-up or reset: no interrupt requested or in service, the TPR 0, and
    /// the SVR FFH, which leaves the APIC software-disabled (§13.4.7.1).
    pub fn power_up() -> (r: Self)
        ensures
            r@ == power_up_state(),
    {
        Fixed {
            irr: VectorSet::empty(),
            isr: VectorSet::empty(),
            tmr: VectorSet::empty(),
            tpr: 0,
            svr: 0xff,
            errors: 0,
        }
    }

    /// The state with these vector registers, TPR, SVR, and errors detected since the last ESR
    /// write, as a saved state gives them.
    pub fn from_parts(
        irr: VectorSet,
        isr: VectorSet,
        tmr: VectorSet,
        tpr: u8,
        svr: u32,
        errors: u32,
    ) -> (r: Self)
        ensures
            r@ == (Lapic { irr: irr@, isr: isr@, tmr: tmr@, tpr, svr, errors }),
    {
        Fixed { irr, isr, tmr, tpr, svr, errors }
    }

    /// Whether SVR bit 8 enables the APIC.
    pub fn software_enabled(&self) -> (r: bool)
        ensures
            r == software_enabled(self@),
    {
        self.svr as u64 & 1u64 << 8u64 != 0
    }

    /// Receives a fixed interrupt with `vector`, level-triggered if `level` holds. Vectors 0 to
    /// 15 are illegal and only record an error, and a software-disabled vLAPIC drops the
    /// interrupt, which the model allows.
    pub fn receive(&mut self, vector: u8, level: bool)
        ensures
            receive_fixed(old(self)@, final(self)@, vector, level),
            vector >= 16 && !software_enabled(old(self)@) ==> final(self)@ == old(self)@,
    {
        if vector < 16 {
            self.errors |= RECEIVE_ILLEGAL_VECTOR;
        } else if self.software_enabled() {
            self.irr.insert(vector);
            if level {
                self.tmr.insert(vector);
            } else {
                self.tmr.remove(vector);
            }
        }
    }

    /// The PPR: the TPR when the task-priority class is at least ISRV's, and otherwise ISRV's
    /// class with a zero sub-class. With equal classes, the model allows either sub-class.
    pub fn ppr(&self) -> (r: u8)
        ensures
            ppr_allows(self@, r),
    {
        let isrv = self.isr.highest().unwrap_or_default();
        let r = if self.tpr & 0xf0 >= isrv & 0xf0 {
            self.tpr
        } else {
            isrv & 0xf0
        };
        proof {
            lemma_ppr(self@, isrv, r);
        }
        r
    }

    /// The vector that the vLAPIC dispatches next, once the VP can take an interrupt: the
    /// highest one requested, if its class is above the processor-priority class.
    pub fn pending(&self) -> (r: Option<u8>)
        ensures
            r == pending(self@),
    {
        let ppr = self.ppr();
        match self.irr.highest() {
            Some(v) if v >> 4u8 > ppr >> 4u8 => Some(v),
            _ => None,
        }
    }

    /// Dispatches `vector` to the VP: it moves from the IRR to the ISR.
    pub fn dispatch(&mut self, vector: u8)
        ensures
            final(self)@ == dispatch(old(self)@, vector),
    {
        self.irr.remove(vector);
        self.isr.insert(vector);
    }

    /// Undoes `dispatch(vector)`, for an injection that hv takes back before the VP ran any of its
    /// handler: the vector leaves the ISR, and a legal one is requested again (`spec::undispatch`).
    pub fn undispatch(&mut self, vector: u8)
        ensures
            final(self)@ == undispatch(old(self)@, vector),
    {
        self.isr.remove(vector);
        if vector >= 16 {
            self.irr.insert(vector);
        }
    }

    /// An EOI: ends the interrupt in service with the highest priority, and returns the vector
    /// to broadcast an EOI message for, if that interrupt was level-triggered and SVR bit 12
    /// doesn't suppress broadcasts.
    pub fn eoi(&mut self) -> (r: Option<u8>)
        ensures
            (final(self)@, r) == eoi(old(self)@),
    {
        match self.isr.highest() {
            Some(v) => {
                self.isr.remove(v);
                if self.tmr.contains(v) && self.svr as u64 & 1u64 << 12u64 == 0 {
                    Some(v)
                } else {
                    None
                }
            },
            None => None,
        }
    }

    /// The TPR.
    pub fn tpr(&self) -> (r: u8)
        ensures
            r == self@.tpr,
    {
        self.tpr
    }

    /// Sets the TPR.
    pub fn set_tpr(&mut self, tpr: u8)
        ensures
            final(self)@ == (Lapic { tpr, ..old(self)@ }),
    {
        self.tpr = tpr;
    }

    /// What a MOV from CR8 reads: the task-priority class.
    pub fn cr8(&self) -> (r: u64)
        ensures
            r == cr8_from_tpr(self@.tpr),
    {
        (self.tpr >> 4u8) as u64
    }

    /// A MOV to CR8 of `value`, whose reserved bits 63:4 the caller checked: the TPR's class
    /// becomes `value` and its sub-class 0.
    pub fn set_cr8(&mut self, value: u64)
        ensures
            final(self)@ == (Lapic { tpr: tpr_from_cr8(value), ..old(self)@ }),
    {
        self.tpr = ((value & 0xf) << 4u64) as u8;
    }

    /// The SVR.
    pub fn svr(&self) -> (r: u32)
        ensures
            r == self@.svr,
    {
        self.svr
    }

    /// Sets the SVR, whose reserved bits the caller checked.
    pub fn set_svr(&mut self, svr: u32)
        ensures
            final(self)@ == (Lapic { svr, ..old(self)@ }),
    {
        self.svr = svr;
    }

    /// The errors detected since the ESR was last written, in its format.
    pub fn errors(&self) -> (r: u32)
        ensures
            r == self@.errors,
    {
        self.errors
    }

    /// Records the errors in `bits`, in the ESR's format.
    pub fn record_error(&mut self, bits: u32)
        ensures
            final(self)@ == (Lapic { errors: old(self)@.errors | bits, ..old(self)@ }),
    {
        self.errors |= bits;
    }

    /// Takes the errors detected since the ESR was last written, which an ESR write latches, and
    /// starts collecting them afresh.
    pub fn take_errors(&mut self) -> (r: u32)
        ensures
            r == old(self)@.errors,
            final(self)@ == (Lapic { errors: 0, ..old(self)@ }),
    {
        let r = self.errors;
        self.errors = 0;
        r
    }

    /// The IRR.
    pub fn irr(&self) -> (r: &VectorSet)
        ensures
            r@ == self@.irr,
    {
        &self.irr
    }

    /// The ISR.
    pub fn isr(&self) -> (r: &VectorSet)
        ensures
            r@ == self@.isr,
    {
        &self.isr
    }

    /// The TMR.
    pub fn tmr(&self) -> (r: &VectorSet)
        ensures
            r@ == self@.tmr,
    {
        &self.tmr
    }
}

} // verus!
