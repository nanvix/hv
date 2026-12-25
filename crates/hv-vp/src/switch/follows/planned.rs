// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for the VP's run to its exit (`super`).

use vstd::prelude::*;

use hv_virt::block::ControlBlock;

use super::spec::{Leg, at};
use crate::child::steps::Step;

verus! {

/// A VP's run to its exit, whose `Run` is the exit's, and the end of an exit's handling in stage A: no
/// step.
pub(super) proof fn lemma_no_step<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.step is Ran || leg.step is PicBack && !leg.from.rec.apic,
    ensures
        leg.goes(),
{
    reveal(at);
    reveal(Leg::given);
    reveal(Leg::takes);
    assert(leg.takes(leg.s));
}

} // verus!
