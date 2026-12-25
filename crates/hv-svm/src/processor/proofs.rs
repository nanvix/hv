// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv-virt's `Processor` asks of the entry checks on every processor: they split into the
//! checks on a block's controls and those on its view's guest state, and the controls that hv
//! keeps well formed for what the backend offers pass.

use hv_virt::block::ControlBlock;
use hv_virt::block::spec::controls_wf;
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Activity, Reg};
use vstd::prelude::*;

use super::Runner;
use super::spec::{child_kept, usable};
use crate::block::Block;
use crate::block::entry::proofs as entry;
use crate::block::entry::spec::accepts;
use crate::block::events::spec::debug_taken;
use crate::block::run::spec::owned_kept;

verus! {

/// `Processor::lemma_valid_splits` for `r`: the entry checks on a canonical block with no injection
/// are the checks on its controls and those on its view's guest state.
pub proof fn lemma_valid_splits<H>(r: &Runner<H>, block: Block)
    requires
        block.canonical(),
        block.guest().injection is None,
    ensures
        r.spec_valid(&block) == (r.spec_controls_ok(&block) && (usable(r.spec_entry_caps())
            ==> accepts(r.spec_entry_caps(), block.guest().state()))),
{
    if usable(r.spec_entry_caps()) {
        entry::lemma_valid_splits(r.spec_entry_caps(), block);
    }
}

/// `Processor::lemma_controls_ok` for `r`: the controls of a canonical block that hv keeps well
/// formed for what the backend offers on the processor pass there, since the offer's
/// physical-address width is the processor's (`offer::spec::offer`).
pub proof fn lemma_controls_ok<H>(r: &Runner<H>, block: Block)
    requires
        block.canonical(),
        controls_wf(&block, r.spec_offer()),
    ensures
        r.spec_controls_ok(&block),
{
    if usable(r.spec_entry_caps()) {
        entry::lemma_controls_ok(r.spec_entry_caps(), r.spec_offer(), block);
    }
}

/// A block that passes the entry checks on `r`'s processor passes those on its controls there.
pub proof fn lemma_valid_controls<H>(r: &Runner<H>, block: Block)
    requires
        r.spec_valid(&block),
    ensures
        r.spec_controls_ok(&block),
{
    if usable(r.spec_entry_caps()) {
        entry::lemma_valid_controls(r.spec_entry_caps(), block);
    }
}

/// A run that changed only the guest's registers of guest `t`, the SYSCALL MSRs among them, giving
/// `x`, and kept the bits of CR0 and CR4 that hv owns, is one that hv-virt's `ran` allows, the
/// injections aside.
pub proof fn lemma_ran_regs(t: Guest, x: Guest)
    requires
        x == (Guest { regs: x.regs, syscall: x.syscall, ..t }),
        owned_kept(x, t),
    ensures
        ran(Guest { injection: None, ..t }, Guest { injection: None, ..x }),
{
}

/// Taking the guest's pending debug exception (`block::events::spec::debug_taken`) changes only
/// DR6, the pending debug exceptions, and the planned event. So guest `h`, which it leaves of `g`,
/// is one that a run of `g0`'s guest could have left wherever `g` is, the planned events aside,
/// and a child's guest keeps what its run promises.
pub proof fn lemma_debug_taken(g0: Guest, g: Guest, h: Guest)
    requires
        h == debug_taken(g),
    ensures
        ran(g0, Guest { injection: None, ..g }) ==> ran(g0, Guest { injection: None, ..h }),
        forall|child: bool, debugctl: u64, activity: Activity| #[trigger]
            child_kept(child, debugctl, activity, g) ==> child_kept(child, debugctl, activity, h),
{
    assert(h.reg(Reg::Cr0) == g.reg(Reg::Cr0) && h.reg(Reg::Cr4) == g.reg(Reg::Cr4));
    assert(h.reg(Reg::DebugCtl) == g.reg(Reg::DebugCtl));
}

} // verus!
