// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local-APIC state that the vLAPIC's registers stand for, and the registers that the vLAPIC
//! chooses where hv-hwspec's models allow several.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{self, Apic, LVT_MASK};

use crate::regs::VERSION;

use super::{Effect, Registers};

verus! {

/// The registers after the change from xAPIC to x2APIC mode (`Registers::to_x2apic`): every
/// register keeps its value but the three that the SDM doesn't preserve, which take their
/// power-up values: the LDR, which x2APIC mode derives from the x2APIC ID; the xAPIC ID, the
/// x2APIC ID's bits 7:0; and ICR bits 63:32. hv-hwspec's `lapic::mode::transition_allows`
/// allows it, and it's the result of a VMM's `ApicBase` write too (docs/abi.md, "Stage B").
pub open spec fn to_x2apic(a: Apic) -> Apic {
    Apic { ldr: 0, xapic_id: a.x2apic_id as u8, icr: a.icr & 0xffff_ffff, ..a }
}

impl View for Effect {
    type V = access::Effect;

    open spec fn view(&self) -> access::Effect {
        match *self {
            Effect::None => access::Effect::None,
            Effect::EoiBroadcast(vector) => access::Effect::EoiBroadcast(vector),
            Effect::Ipi(icr) => access::Effect::Ipi(icr),
            Effect::Timer(r, value) => access::Effect::Timer(r@, value),
        }
    }
}

impl View for Registers {
    type V = Apic;

    /// The registers as they are, with the version that the vLAPIC reports, and the LVT entries
    /// with a masked CMCI entry, which the vLAPIC doesn't have.
    open(super) spec fn view(&self) -> Apic {
        Apic {
            x2apic_id: self.x2apic_id,
            xapic_id: self.x2apic_id as u8,
            version: VERSION,
            ints: self.fixed@,
            esr: self.esr,
            ldr: self.ldr,
            dfr: self.dfr,
            icr: self.icr,
            lvt: Seq::new(
                7,
                |i: int|
                    if i == 0 {
                        LVT_MASK
                    } else {
                        self.lvt@[i - 1]
                    },
            ),
        }
    }
}

} // verus!
