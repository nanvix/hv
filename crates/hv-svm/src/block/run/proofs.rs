// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What two blocks that hold the same state share (`spec::same`): every view that hv-virt, the
//! entry checks, and the events and exit layers read, so that a block put back (`Block::put_back`)
//! reads as it did when its snapshot was taken.

use hv_hwspec::svm::caps::SvmCaps;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::guest::Reg;
use vstd::prelude::*;

use super::spec::same;
use crate::block::Block;
use crate::block::entry::spec::{controls_ok, entered, valid};

verus! {

/// Blocks that hold the same state (`spec::same`) read the same in every view: hv-virt's view and
/// placement, the form of the VMCB's fields, the filter, the entry checks, and what the events and
/// exit layers record.
pub proof fn lemma_same(a: Block, b: Block)
    requires
        same(a, b),
    ensures
        a.page() == b.page(),
        a.guest() == b.guest(),
        a.placement() == b.placement(),
        a.canonical() == b.canonical(),
        forall|c: Caps| #[trigger] a.filter_ok(c) == b.filter_ok(c),
        forall|caps: SvmCaps| #[trigger] entered(caps, a) == entered(caps, b),
        forall|caps: SvmCaps| #[trigger] valid(caps, a) == valid(caps, b),
        forall|caps: SvmCaps| #[trigger] controls_ok(caps, a) == controls_ok(caps, b),
        a.entry_rip() == b.entry_rip(),
        a.spec_kicked() == b.spec_kicked(),
        a.rewind_rip() == b.rewind_rip(),
        a.spec_iret_step() == b.spec_iret_step(),
        a.spec_ctrl_view() == b.spec_ctrl_view(),
        a.spec_ctrl_bits() == b.spec_ctrl_bits(),
        a.virtualizes_spec_ctrl() == b.virtualizes_spec_ctrl(),
        a.asid_flush_requested() == b.asid_flush_requested(),
{
    assert(forall|r: Reg| #[trigger] a.reg_view(r) == b.reg_view(r));
    assert(a.guest().regs =~= b.guest().regs);
}

} // verus!
