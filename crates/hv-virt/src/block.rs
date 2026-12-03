// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Control blocks (VMX: the VMCS, with the general registers that hv saves beside it; SVM: the
//! VMCB): one VP's guest state and controls, which hv reads and writes through typed accessors,
//! and where the block stands with the CPUs, which `Processor` changes.

use vstd::prelude::*;

use crate::caps::Intercepts;
use crate::event::{Interruptibility, Plan};
#[cfg(verus_only)]
use crate::guest::spec::Guest;
use crate::guest::{Activity, Reg};

#[cfg(verus_keep_ghost)]
pub mod spec;

#[cfg(verus_only)]
use spec::Placement;

verus! {

/// A VP's control block. The setters don't keep the block valid for an entry: hv checks a block
/// that it changed before it enters it (`Processor::check`).
pub trait ControlBlock {
    /// The guest state and controls.
    spec fn guest(&self) -> Guest;

    spec fn placement(&self) -> Placement;

    fn reg(&self, r: Reg) -> (v: u64)
        requires
            r.wf(),
        ensures
            v == self.guest().reg(r),
            r.fits(v),
    ;

    fn set_reg(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r.fits(v),
        ensures
            final(self).guest() == old(self).guest().with_reg(r, v),
            final(self).placement() == old(self).placement(),
    ;

    fn activity(&self) -> (a: Activity)
        ensures
            a == self.guest().activity,
    ;

    /// Sets the activity. hv sets `WaitForSipi` only when it emulates an INIT, so that setting
    /// also discards what INIT discards and the view doesn't hold (VMX: the pending debug
    /// exceptions, and blocking by SMI and by enclave interruption).
    fn set_activity(&mut self, a: Activity)
        ensures
            final(self).guest() == (Guest { activity: a, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
    ;

    fn interruptibility(&self) -> (i: Interruptibility)
        ensures
            i == self.guest().interruptibility(),
    ;

    /// Sets the blocking that the guest's last instruction leaves (`shadow`), and NMI blocking:
    /// hv clears the shadow when it completes an instruction for the guest.
    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool)
        ensures
            final(self).guest() == (Guest { shadow, nmi_blocked, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
    ;

    /// Sets the injection and the windows of the next entry (`event::plan`).
    fn set_plan(&mut self, p: Plan)
        ensures
            final(self).guest() == old(self).guest().with_plan(p),
            final(self).placement() == old(self).placement(),
    ;

    fn set_intercepts(&mut self, x: Intercepts)
        ensures
            final(self).guest() == (Guest { intercepts: x, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
    ;

    /// Arms the guest timer for `deadline`, in TSC ticks, or disarms it.
    fn set_timer(&mut self, deadline: Option<u64>)
        ensures
            final(self).guest() == (Guest { timer: deadline, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
    ;

    /// Sets the root of the partition's nested tables and the VP's tag.
    fn set_translation(&mut self, nested_root: u64, vp_tag: u64)
        ensures
            final(self).guest() == (Guest { nested_root, vp_tag, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
    ;
}

} // verus!
