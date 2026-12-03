// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local-APIC state that a vLAPIC's fixed-interrupt state stands for.

use vstd::prelude::*;

use hv_hwspec::lapic::Lapic;

use super::Fixed;

verus! {

impl View for Fixed {
    type V = Lapic;

    /// The vector sets' flags, and the TPR, SVR, and errors as they are.
    open(super) spec fn view(&self) -> Lapic {
        Lapic {
            irr: self.irr@,
            isr: self.isr@,
            tmr: self.tmr@,
            tpr: self.tpr,
            svr: self.svr,
            errors: self.errors,
        }
    }
}

} // verus!
