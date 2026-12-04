// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The IA32_APIC_BASE value and the local-APIC state that a VP's vLAPIC stands for.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;

use super::Vlapic;

verus! {

impl View for Vlapic {
    type V = (u64, Apic, u64);

    /// IA32_APIC_BASE as it is, the registers' view, and the timer's deadline.
    open(super) spec fn view(&self) -> (u64, Apic, u64) {
        (self.base, self.regs@, self.deadline)
    }
}

} // verus!
