// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local-APIC state that the vLAPIC's registers stand for.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{self, Apic, LVT_MASK};

use crate::regs::VERSION;

use super::{Effect, Registers};

verus! {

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
            xapic_id: self.xapic_id,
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
