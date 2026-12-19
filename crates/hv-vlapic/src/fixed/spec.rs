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

/// The state after power-up or reset: no interrupt requested or in service, the TPR 0, and the
/// SVR FFH, which leaves the APIC software-disabled (SDM Vol. 3A §13.4.7.1).
pub open spec fn power_up_state() -> Lapic {
    Lapic {
        irr: Seq::new(256, |_v: int| false),
        isr: Seq::new(256, |_v: int| false),
        tmr: Seq::new(256, |_v: int| false),
        tpr: 0,
        svr: 0xff,
        errors: 0,
    }
}

/// `l` once hv takes back its dispatch of vector `v` (hv-hwspec's `dispatch`), as for an injection
/// that an exit's handling displaces before the VP ran any of its handler: `v` leaves the ISR, and
/// is requested again unless it's illegal, below 16, which no IRR holds. A request that arrived
/// meanwhile keeps the IRR flag set, and one delivery serves both, as the IRR coalesces requests.
/// No processor does this; hv-spec's `exit::untake` is the model's step.
pub open spec fn undispatch(l: Lapic, v: u8) -> Lapic {
    Lapic {
        irr: if v >= 16 {
            l.irr.update(v as int, true)
        } else {
            l.irr
        },
        isr: l.isr.update(v as int, false),
        ..l
    }
}

} // verus!
