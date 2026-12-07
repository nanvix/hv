// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv-virt's `Processor` asks of the entry checks on every processor: they split into the
//! checks on a block's controls and those on its view's guest state, and the controls that hv
//! keeps well formed for what the backend offers pass.

use hv_virt::block::ControlBlock;
use hv_virt::block::spec::controls_wf;
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;

use crate::block::Block;
use crate::block::entry::proofs as entry;
use crate::block::entry::spec::accepts;
use crate::block::run::spec::owned_kept;

use super::Runner;
use super::spec::usable;

verus! {

/// `Processor::lemma_valid_splits` for `r`: the entry checks on a canonical block with no injection
/// are the checks on its controls and those on its view's guest state.
pub proof fn lemma_valid_splits<H>(r: &Runner<H>, block: Block)
    requires
        block.canonical(),
        block.guest().injection is None,
    ensures
        r.spec_valid(&block) == (r.spec_controls_ok(&block) && accepts(
            r.spec_entry_caps(),
            block.guest().state(),
        )),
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

/// A run that changed only the guest's registers of guest `t`, giving `x`, and kept the bits of
/// CR0 and CR4 that hv owns, is one that hv-virt's `ran` allows, the injections aside.
pub proof fn lemma_ran_regs(t: Guest, x: Guest)
    requires
        x == (Guest { regs: x.regs, ..t }),
        owned_kept(x, t),
    ensures
        ran(Guest { injection: None, ..t }, Guest { injection: None, ..x }),
{
}

} // verus!
