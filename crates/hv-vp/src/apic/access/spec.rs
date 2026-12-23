// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's accesses to its vLAPIC in hv-spec's terms (`exit::ApicAccess`,
//! `exit::ApicResult`), and what one does to the VP's APIC side (`super::apply`).

use vstd::prelude::*;

use hv_hwspec::insn::mov::{Gpr, Mov};
use hv_hwspec::lapic::access::{Apic, Effect};
use hv_hwspec::lapic::mode::page_interface;
use hv_hwspec::lapic::timer::Count;
use hv_hwspec::msr::apic_mode;
use hv_spec::exit::{ApicAccess, ApicResult, apic_allows, apic_events};
use hv_spec::prim::VpRef;

use super::{Access, Outcome};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::{tied_view, vlapic_regs_wf};
use crate::apic::timer::spec::clock_of;

verus! {

/// The register of the xAPIC page at guest-physical address `gpa` (`super::page_index`): its
/// offset in the page, over 16.
pub open spec fn spec_page_index(gpa: u64) -> u64 {
    (gpa % 4096) / 16
}

/// The guest-physical address of `access` to the xAPIC page, and 0 for any other access.
pub open spec fn page_gpa(access: Access) -> u64 {
    match access {
        Access::PageRead(gpa) => gpa,
        Access::PageWrite(gpa) => gpa,
        _ => 0,
    }
}

/// The xAPIC page of a vLAPIC whose IA32_APIC_BASE is `base` holds guest-physical address `gpa`,
/// and it's the APIC's: the vLAPIC is in xAPIC mode (hv-hwspec's `mode::page_interface`), and
/// `gpa` is in the page that bits 63:12 of `base` give.
pub open spec fn claimed(base: u64, gpa: u64) -> bool {
    page_interface(apic_mode(base)) && gpa / 4096 == base / 4096
}

/// `access` is to the xAPIC page, at a guest-physical address that the vLAPIC whose
/// IA32_APIC_BASE is `base` doesn't claim (`claimed`), so it's the VMM's
/// (`Outcome::Unclaimed`).
pub open spec fn unclaimed(access: Access, base: u64) -> bool {
    match access {
        Access::PageRead(gpa) => !claimed(base, gpa),
        Access::PageWrite(gpa) => !claimed(base, gpa),
        _ => false,
    }
}

/// hv-spec's access for `access`. For the xAPIC page, it's a 4-byte MOV of the register at its
/// address, a load for a read and a store for a write, with no instruction bytes: what the vLAPIC
/// allows of one depends on nothing else (`exit::apic_allows`), so it stands for the MOV that the
/// VP ran.
pub open spec fn access_view(access: Access) -> ApicAccess {
    match access {
        Access::Read(msr) => ApicAccess::Read { msr: msr as nat },
        Access::Write(msr) => ApicAccess::Write { msr: msr as nat },
        Access::Cr8Read => ApicAccess::Cr8Read,
        Access::Cr8Write => ApicAccess::Cr8Write,
        Access::PageRead(gpa) => ApicAccess::Page {
            index: spec_page_index(gpa) as nat,
            mov: Mov::Load { size: 4, dst: Gpr { index: 0, high: false } },
            len: 0,
            insn: Seq::empty(),
        },
        Access::PageWrite(gpa) => ApicAccess::Page {
            index: spec_page_index(gpa) as nat,
            mov: Mov::StoreImm { size: 4, imm: 0 },
            len: 0,
            insn: Seq::empty(),
        },
    }
}

/// hv-spec's result for outcome `o`, where the vLAPIC is left with IA32_APIC_BASE `base`, the
/// registers `apic`, IA32_TSC_DEADLINE `deadline`, and the timer's count `count`: a write's result
/// is the vLAPIC that it leaves.
pub open spec fn result_of(
    o: Outcome,
    base: u64,
    apic: Apic,
    deadline: u64,
    count: Count,
) -> ApicResult {
    match o {
        Outcome::Read(value) => ApicResult::Read { value },
        Outcome::Written(effect) => ApicResult::Written {
            apic,
            base,
            deadline,
            count,
            effect: effect@,
        },
        _ => ApicResult::Fault,
    }
}

/// hv-spec's result for outcome `o` of an access that left APIC side `l` (`result_of`).
pub open spec fn side_result(o: Outcome, l: LocalView) -> ApicResult {
    result_of(o, l.base, l.apic, l.deadline, l.count)
}

/// A write with effect `e`, which leaves the timer's count as `count`, leaves its floor as `after`
/// of `held` (hv-vlapic's `Counter::held`): a count that runs on keeps the floor, and one that the
/// write of the initial count starts has none. So a guest gets an interrupt before the floor only
/// if it starts a new count, which costs it that write. It's opaque, since `serve` only passes it
/// on.
#[verifier::opaque]
pub open spec fn floor_kept(count: Count, e: Effect, held: nat, after: nat) -> bool {
    count.end is Some ==> after == if e matches Effect::Timer(r, _) && r is InitialCount {
        0
    } else {
        held
    }
}

/// Access `access` of stage B VP `vp`, with `operand`, on a VP whose physical-address width is
/// `width`, when the root's TSC is `tsc`, found the VP's APIC side `found` and left it `after`,
/// both tied, with outcome `o`, as hv-spec's `Exit::Apic` has it: the vLAPIC allows the result
/// (`exit::apic_allows`), with the timer's clock where the TSC puts it (`clock_of`); a write leaves
/// the vLAPIC as its result says, and the events that a write leaves (`exit::apic_events`); and a
/// read or a fault leaves the side as it was. An access to the xAPIC page that the vLAPIC doesn't
/// claim (`unclaimed`) isn't the vLAPIC's (`Outcome::Unclaimed`), and leaves the side as it was
/// too. The found side's vLAPIC is as hv-vlapic's always is (`vlapic_regs_wf`), so that hv-spec's
/// model of the VP reads it (`switch::stage_b::side::lemma_apic_of_b`). It's opaque, so that the
/// run's access (`child::vlapic_access`), which hands it on, doesn't unfold the vLAPIC's model:
/// `super::apply` and `switch::stage_b::access` reveal it.
#[verifier::opaque]
pub open spec fn applies(
    found: LocalView,
    after: LocalView,
    vp: VpRef,
    access: Access,
    operand: u64,
    width: u64,
    tsc: u64,
    o: Outcome,
) -> bool {
    let result = side_result(o, after);
    &&& tied_view(found)
    &&& vlapic_regs_wf(found)
    &&& tied_view(after)
    &&& !(o is Gone)
    &&& o is Unclaimed <==> unclaimed(access, found.base)
    &&& !(o is Unclaimed) ==> apic_allows(
        found.apic,
        found.base,
        found.deadline,
        found.count,
        clock_of(found.rate, tsc),
        width as nat,
        access_view(access),
        operand,
        result,
    )
    &&& o is Written ==> after == LocalView {
        apic: after.apic,
        base: after.base,
        deadline: after.deadline,
        count: after.count,
        held: after.held,
        events: apic_events(found.events, result, vp),
        ..found
    } && floor_kept(after.count, result->effect, found.held, after.held)
    &&& !(o is Written) ==> after == found
}

} // verus!
