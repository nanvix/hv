// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for a stage B VP's run (`super`). A step that holds the VP's lock starts from the APIC
//! side that the hold found, and leaves the one that it wrote.

use vstd::prelude::*;

use hv_virt::block::ControlBlock;

use super::spec::Leg;
use crate::child::steps::Step;

pub mod exits;
pub mod planned;
pub mod regs;
pub mod work;

use exits::{
    lemma_finished, lemma_forwarded, lemma_passed, lemma_reflected, lemma_served, lemma_shut,
};
use planned::{
    lemma_pic_back, lemma_planned, lemma_probed, lemma_refused, lemma_untaken, lemma_yielded,
};
use work::{lemma_accessed, lemma_halted};

verus! {

/// `super::lemma_goes` for a stage B VP's step but its run to an exit.
pub(super) proof fn lemma_goes<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        !(leg.step is Ran || leg.step is Asked),
    ensures
        leg.goes(),
{
    match leg.step {
        Step::Planned(..) => lemma_planned(leg),
        Step::Untaken(_) => lemma_untaken(leg),
        Step::PicBack(_) => lemma_pic_back(leg),
        Step::Probed(_) => lemma_probed(leg),
        Step::Accessed(_) => lemma_accessed(leg),
        Step::Halted(..) => lemma_halted(leg),
        Step::Passed(_) => lemma_passed(leg),
        Step::Forwarded(..) => lemma_forwarded(leg),
        Step::Shut(_) => lemma_shut(leg),
        Step::Reflected(_) => lemma_reflected(leg),
        Step::Served(_) => lemma_served(leg),
        Step::Finished(_) => lemma_finished(leg),
        Step::Yield(..) => lemma_yielded(leg),
        Step::Refused => lemma_refused(leg),
        Step::Ran(_) | Step::Asked(_) | Step::Given(_) | Step::Halt(..) => {
            reveal(Leg::given);
        },
    }
}

} // verus!
