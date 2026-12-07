// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv-virt's `Processor` asks of the entry checks on every processor: they split into the
//! checks on a block's controls and those on its view's guest state, and the controls that hv
//! keeps well formed for what the backend offers pass.

use hv_virt::block::ControlBlock;
use hv_virt::block::spec::controls_wf;
use vstd::prelude::*;

use crate::block::Block;
use crate::block::entry::proofs as entry;
use crate::block::entry::spec::accepts;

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

} // verus!
