// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The IA32_APIC_BASE value and the local-APIC state that a VP's vLAPIC stands for.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::msr::apic_mode;

use super::{Destination, Vlapic};
use crate::ipi::spec::explicit_match;

verus! {

impl Destination {
    /// The exact per-receiver VMM match. A bus broadcast is not a pin broadcast.
    pub open spec fn names(self, base: u64, a: Apic) -> bool {
        let mode = apic_mode(base);
        let bus = mode is XApic || mode is X2Apic;
        match self {
            Destination::Pin(id) => id == a.x2apic_id as u64,
            Destination::Physical(id) => bus && explicit_match(a, id, false, mode is X2Apic),
            Destination::Logical(id) => bus && explicit_match(a, id, true, mode is X2Apic),
        }
    }
}

impl View for Vlapic {
    type V = (u64, Apic, u64);

    /// IA32_APIC_BASE as it is, the registers' view, and the timer's deadline.
    open(super) spec fn view(&self) -> (u64, Apic, u64) {
        (self.base, self.regs@, self.deadline)
    }
}

} // verus!
