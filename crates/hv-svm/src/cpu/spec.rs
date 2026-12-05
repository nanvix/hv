// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The trampoline's switch for a run on a processor, from the processor's mitigations.

use hv_intrinsics::svm::Switch;
use vstd::prelude::*;

use super::Mitigations;

verus! {

/// What the trampoline does around a run of a guest, a child's if `child`, whose IA32_SPEC_CTRL is
/// `spec_ctrl`, on a processor with mitigations `m` (`Cpu::switch`): hv's IA32_SPEC_CTRL, if `m`
/// has one, switched with the guest's for every guest, and the other mitigations for children
/// only.
pub open spec fn switch(m: Mitigations, child: bool, spec_ctrl: u64) -> Switch {
    Switch {
        guest_spec_ctrl: spec_ctrl,
        host_spec_ctrl: match m.spec_ctrl {
            Some(value) => value,
            None => 0,
        },
        verw_selector: m.verw_selector,
        spec_ctrl: m.spec_ctrl is Some,
        clear_divider: child && m.clear_divider,
        verw: child && m.verw,
        fill_rsb: child && m.fill_rsb,
        ibpb: child && m.ibpb,
    }
}

} // verus!
