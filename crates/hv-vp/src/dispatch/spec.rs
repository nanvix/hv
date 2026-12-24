// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What DispatchVp's checks of a VP's state decide (`super::invalid`).

use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;
use hv_virt::processor::Processor;

use super::spec_pae_paging;
use crate::child::spec_delivery_ok;
use crate::exits::{MsrRules, msr_values_ok};
use crate::record::Record;

verus! {

/// The switched MSRs of record `rec` hold values that the CPUs with rules `rules` take
/// (`exits::msrs_loadable`), which hv then loads with WRMSR (`child::Host::enter`).
pub open spec fn msrs_take<B>(rec: Record<B>, rules: MsrRules) -> bool {
    msr_values_ok(
        rec.msrs[0],
        rec.msrs[1],
        rec.msrs[2],
        rec.msrs[3],
        rec.msrs[4],
        rec.msrs[5],
        rec.msrs[6],
        rules,
    )
}

/// DispatchVp refuses the VP of record `rec` on `cpu` for its state, with MSR rules `rules`
/// (`super::invalid`): its guest is in 32-bit PAE paging mode (`super::spec_pae_paging`), its
/// control block fails `cpu`'s entry checks, its first delivery is one that VM entry can't make
/// (`child::spec_delivery_ok`), or its switched MSRs hold values that the CPUs wouldn't load
/// (`msrs_take`). It's the check that `record::proofs::lemma_refused` relates to hv-spec's
/// `state_valid`, but for the pending events, which the dispatch checks on their own.
pub open spec fn checks_fail<P: Processor>(
    cpu: &P,
    rec: Record<P::Block>,
    rules: MsrRules,
) -> bool {
    ||| spec_pae_paging(rec.block.guest())
    ||| !cpu.valid(&rec.block)
    ||| !spec_delivery_ok(rec.block.guest().reg(Reg::Cr0), rec.redo, rec.event0)
    ||| !msrs_take(rec, rules)
}

} // verus!
