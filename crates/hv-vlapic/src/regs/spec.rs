// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers of hv-hwspec's local-APIC model that the vLAPIC's registers stand for.

use vstd::prelude::*;

use hv_hwspec::lapic::regs;

use super::{Lvt, Reg};

verus! {

impl View for Lvt {
    type V = regs::Lvt;

    open spec fn view(&self) -> regs::Lvt {
        match *self {
            Lvt::Timer => regs::Lvt::Timer,
            Lvt::Thermal => regs::Lvt::Thermal,
            Lvt::Perf => regs::Lvt::Perf,
            Lvt::Lint0 => regs::Lvt::Lint0,
            Lvt::Lint1 => regs::Lvt::Lint1,
            Lvt::Error => regs::Lvt::Error,
        }
    }
}

impl View for Reg {
    type V = regs::Reg;

    open spec fn view(&self) -> regs::Reg {
        match *self {
            Reg::Id => regs::Reg::Id,
            Reg::Version => regs::Reg::Version,
            Reg::Tpr => regs::Reg::Tpr,
            Reg::Ppr => regs::Reg::Ppr,
            Reg::Eoi => regs::Reg::Eoi,
            Reg::Ldr => regs::Reg::Ldr,
            Reg::Dfr => regs::Reg::Dfr,
            Reg::Svr => regs::Reg::Svr,
            Reg::Isr(k) => regs::Reg::Isr(k),
            Reg::Tmr(k) => regs::Reg::Tmr(k),
            Reg::Irr(k) => regs::Reg::Irr(k),
            Reg::Esr => regs::Reg::Esr,
            Reg::Lvt(e) => regs::Reg::Lvt(e@),
            Reg::Icr => regs::Reg::Icr,
            Reg::IcrHigh => regs::Reg::IcrHigh,
            Reg::InitialCount => regs::Reg::InitialCount,
            Reg::CurrentCount => regs::Reg::CurrentCount,
            Reg::Dcr => regs::Reg::Dcr,
            Reg::SelfIpi => regs::Reg::SelfIpi,
        }
    }
}

/// The model's register that `r` stands for, if any.
pub open spec fn view_reg(r: Option<Reg>) -> Option<regs::Reg> {
    match r {
        Some(reg) => Some(reg@),
        None => None,
    }
}

/// Whether `r`, if it's an ISR, TMR, or IRR word, is one of the eight that a vector register has,
/// as decoding names them.
pub open spec fn word_in_range(r: Option<Reg>) -> bool {
    match r {
        Some(Reg::Isr(k)) | Some(Reg::Tmr(k)) | Some(Reg::Irr(k)) => k < 8,
        _ => true,
    }
}

} // verus!
