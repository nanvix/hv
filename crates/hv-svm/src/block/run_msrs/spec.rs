// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the trampoline's switch takes of a block and gives back (`run_msrs`).

use hv_intrinsics::svm::Switch;
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use crate::block::{Block, DEBUGCTL_BTF};

verus! {

/// IA32_DEBUGCTL as the trampoline loads it for a run of guest `g`: the view's, with BTF clear while
/// a single step is `armed`, since a step with RFLAGS.TF traps after one instruction only with BTF
/// clear (`decode::step`). The guest's own BTF comes back with the block's value at the next entry
/// that isn't armed.
pub open spec fn debugctl(g: Guest, armed: bool) -> u64 {
    let d = g.reg(Reg::DebugCtl);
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

/// The VP's IA32_DEBUGCTL after a #VMEXIT of block `b`'s run through switch `s`, where the
/// trampoline switched the MSR and read it back into `s`: the block's, with BTF clear where the
/// read-back has it clear, since a #DB that the guest's run delivered cleared it (APM Vol. 2
/// §13.1.6.2). It takes no other bit from the read-back, so the VP's value gains none. A run that
/// the trampoline didn't switch, a step's among them, ran with hv's 0, which no #DB changes, and
/// leaves the block's value (`Block::conclude_switch`).
pub open spec fn debugctl_taken(b: Block, s: Switch) -> u64 {
    b.guest().reg(Reg::DebugCtl) & (s.guest_debugctl | !DEBUGCTL_BTF)
}

} // verus!
