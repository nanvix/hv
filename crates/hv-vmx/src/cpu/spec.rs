// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the entry and exit code does around a run on a processor, from the processor's
//! mitigations.

use hv_intrinsics::vmx::Switch;
use vstd::prelude::*;

use super::Mitigations;

verus! {

/// What the entry and exit code does around a run of a guest, a child's if `child`, whose
/// IA32_SPEC_CTRL is `spec_ctrl`, on a processor with mitigations `m`, where hv's data segment is
/// `ds` (`Cpu::switch`): hv's IA32_SPEC_CTRL, if `m` has one, switched with the guest's for every
/// guest, and the other mitigations for children only.
pub open spec fn switch(m: Mitigations, ds: u16, child: bool, spec_ctrl: u64) -> Switch {
    let (outer, inner) = match m.clear_bhb {
        Some(clear) => clear.loops(),
        None => (0, 0),
    };
    Switch {
        guest_spec_ctrl: spec_ctrl,
        host_spec_ctrl: match m.spec_ctrl {
            Some(value) => value,
            None => 0,
        },
        bhb_outer: outer,
        bhb_inner: inner,
        verw_selector: ds,
        spec_ctrl: m.spec_ctrl is Some,
        flush_l1d: child && m.flush_l1d,
        verw: child && m.verw,
        fill_rsb: child && m.fill_rsb,
        clear_bhb: child && m.clear_bhb is Some,
    }
}

} // verus!
