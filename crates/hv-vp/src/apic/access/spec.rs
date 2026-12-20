// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's accesses to its vLAPIC in hv-spec's terms (`exit::ApicAccess`,
//! `exit::ApicResult`), and what one does to the VP's APIC side (`super::apply`).

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_spec::exit::{ApicAccess, ApicResult, apic_allows, apic_events};
use hv_spec::prim::VpRef;

use super::{Access, Outcome};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::{tied_view, vlapic_regs_wf};

verus! {

/// hv-spec's access for `access`.
pub open spec fn access_view(access: Access) -> ApicAccess {
    match access {
        Access::Read(msr) => ApicAccess::Read { msr: msr as nat },
        Access::Write(msr) => ApicAccess::Write { msr: msr as nat },
        Access::Cr8Read => ApicAccess::Cr8Read,
        Access::Cr8Write => ApicAccess::Cr8Write,
    }
}

/// hv-spec's result for outcome `o`, where the vLAPIC is left with IA32_APIC_BASE `base`, the
/// registers `apic`, and IA32_TSC_DEADLINE `deadline`: a write's result is the vLAPIC that it
/// leaves.
pub open spec fn result_of(o: Outcome, base: u64, apic: Apic, deadline: u64) -> ApicResult {
    match o {
        Outcome::Read(value) => ApicResult::Read { value },
        Outcome::Written(effect) => ApicResult::Written { apic, base, deadline, effect: effect@ },
        _ => ApicResult::Fault,
    }
}

/// Access `access` of stage B VP `vp`, with `operand`, on a VP whose physical-address width is
/// `width`, found the VP's APIC side `found` and left it `after`, both tied, with outcome `o`, as
/// hv-spec's `Exit::Apic` has it: the vLAPIC allows the result (`exit::apic_allows`); a write
/// leaves the vLAPIC as its result says, and the events that a write leaves (`exit::apic_events`);
/// and a read or a fault leaves the side as it was. The found side's vLAPIC is as hv-vlapic's
/// always is (`vlapic_regs_wf`), so that hv-spec's model of the VP reads it
/// (`switch::stage_b::side::lemma_apic_of_b`). It's opaque, so that the run's access
/// (`child::vlapic_access`), which hands it on, doesn't unfold the vLAPIC's model: `super::apply`
/// and `switch::stage_b::access` reveal it.
#[verifier::opaque]
pub open spec fn applies(
    found: LocalView,
    after: LocalView,
    vp: VpRef,
    access: Access,
    operand: u64,
    width: u64,
    o: Outcome,
) -> bool {
    let result = result_of(o, after.base, after.apic, after.deadline);
    &&& tied_view(found)
    &&& vlapic_regs_wf(found)
    &&& tied_view(after)
    &&& !(o is Gone)
    &&& apic_allows(
        found.apic,
        found.base,
        found.deadline,
        width as nat,
        access_view(access),
        operand,
        result,
    )
    &&& o is Written ==> after == LocalView {
        apic: after.apic,
        base: after.base,
        deadline: after.deadline,
        events: apic_events(found.events, result, vp),
        ..found
    }
    &&& !(o is Written) ==> after == found
}

} // verus!
