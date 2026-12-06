// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the trampoline's switch takes of a block and gives back (`run_msrs`).

use hv_intrinsics::svm::Switch;
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;
use vstd::prelude::*;

use crate::block::{Block, DEBUGCTL_BTF};

verus! {

/// IA32_DEBUGCTL as the trampoline loads it for block `b`'s run: the view's, with BTF clear while
/// a single step is `armed`, since a step with RFLAGS.TF traps after one instruction only with BTF
/// clear (`decode::step`). The guest's own BTF comes back with the block's value at the next entry
/// that isn't armed.
pub open spec fn debugctl(b: Block, armed: bool) -> u64 {
    let d = b.guest().reg(Reg::DebugCtl);
    if armed {
        d & !DEBUGCTL_BTF
    } else {
        d
    }
}

/// The guest's IA32_SPEC_CTRL in the trampoline's switch for block `b`'s run, where hv's is
/// `host`: hv's own where the processor virtualizes the MSR, so that the trampoline leaves it, and
/// VMRUN loads the VP's from the VMCB's SPEC_CTRL field; the VP's beside the VMCB elsewhere.
pub open spec fn guest_spec_ctrl(b: Block, host: u64) -> u64 {
    if b.virtualizes_spec_ctrl() {
        host
    } else {
        b.spec_ctrl_view()
    }
}

/// The VP's IA32_SPEC_CTRL after a #VMEXIT of block `b`'s run through switch `s`: the VMCB's
/// SPEC_CTRL field, where #VMEXIT saved it, if the processor virtualizes the MSR (§15.37.1); else
/// the guest's value that the trampoline saved in `s`, if it switched the MSR; else the block's,
/// which no WRMSR of the guest's changed, since a guest's access to the MSR raises #GP where hv
/// doesn't switch it.
pub open spec fn taken(b: Block, s: Switch) -> u64 {
    if b.virtualizes_spec_ctrl() {
        b.page().save.spec_ctrl
    } else if s.spec_ctrl {
        s.guest_spec_ctrl
    } else {
        b.spec_ctrl_view()
    }
}

} // verus!
