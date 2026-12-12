// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What leaving a stage B VP that shut down not halted does to its APIC side (`super::unhalt`).

use vstd::prelude::*;

use hv_spec::state::Activity;

use crate::apic::history::LocalView;

verus! {

/// APIC side `v` once its VP, which shut down, is left not halted: a halted side is active, and
/// any other keeps its activity, with everything else as it was.
pub open spec fn unhalted(v: LocalView) -> LocalView {
    LocalView {
        activity: if v.activity is Halted {
            Activity::Active
        } else {
            v.activity
        },
        ..v
    }
}

} // verus!
