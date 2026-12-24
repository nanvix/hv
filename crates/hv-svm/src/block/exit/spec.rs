// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each stage of the exit pipeline (`Block::route`) promises of the block that it leaves.

use hv_spec::exit as model;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::event::spec::{cut_len, interruption};
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;

use super::Route;
use crate::block::Block;

verus! {

/// hv-spec's report of an exit, of an instruction of `len` bytes, with VMX's IDT-vectoring
/// information and error code `v`: what `exit::cut_short` and hv-virt's `ExitInfo::reports` read of
/// it. The run path's exits take `v` from EXITINTINFO (`events::spec::exit_vectoring`).
pub open spec fn report(v: (u32, u32), len: u8) -> model::ExitInfo {
    model::ExitInfo {
        reason: 0,
        qualification: 0,
        instruction_length: len as nat,
        instruction_info: 0,
        interruption_info: 0,
        interruption_error_code: 0,
        idt_vectoring_info: v.0 as nat,
        idt_vectoring_error_code: v.1 as nat,
        guest_physical_address: 0,
        guest_linear_address: 0,
    }
}

/// IDT-vectoring information and error code `v` report the delivery of `i` cut short: hv-spec's
/// `exit::cut_short` reads `i` from a report with them (`report`), of any instruction length that
/// a report of it can give (hv-virt's `ExitInfo::reportable`).
pub open spec fn vectors(v: (u32, u32), i: Option<Injection>) -> bool {
    forall|len: u8|
        len <= 15 && (i matches Some(Injection::Software { .. }) ==> len == cut_len(i))
            ==> model::cut_short(#[trigger] report(v, len)) == interruption(i) as int
}

/// Block `new` keeps what every stage of the exit pipeline keeps of block `old`: the placement, the
/// canonical form, and the filter.
pub open spec fn kept(old: Block, new: Block) -> bool {
    &&& new.placement() == old.placement()
    &&& old.canonical() ==> new.canonical()
    &&& forall|c: Caps| #[trigger] new.filter_ok(c) == old.filter_ok(c)
}

/// What route `r` leaves of block `new` after an exit whose run left the view `g`: every route but
/// `PutBack` leaves the view as a run from `g` could (hv-virt's `ran`), but for the plan's next
/// injection, and an exit that it reports is well formed, one that `g` allows, an access to CR0 or
/// CR4 only as the interface says (`Guest::cr_exit_ok`), and leaves no injection planned, as is the
/// case for a step's entry, and NMIs unblocked where it cut an NMI's delivery short, since no
/// handler runs yet. Its instruction length is one that hv-spec's report of it can give
/// (`ExitInfo::reportable`), and the block keeps a report of it (`ControlBlock::exit_report`),
/// which describes it in VMX's form (`Exit::described`).
pub open spec fn routed(g: Guest, new: Block, r: Route) -> bool {
    &&& !(r is PutBack) ==> ran(g, Guest { injection: None, ..new.guest() })
    &&& r matches Route::Report(info) ==> {
        &&& info.wf()
        &&& info.reportable()
        &&& info.reports(new.exit_report())
        &&& info.exit.described(new.exit_report())
        &&& g.allows_exit(info.exit)
        &&& new.guest().cr_exit_ok(info.exit)
        &&& new.guest().injection is None
        &&& info.interrupted == Some(Injection::Nmi) ==> !new.guest().nmi_blocked
    }
    &&& r is Step ==> new.guest().injection is None
}

/// Guest `g` owes an IRET for an NMI: NMIs are blocked, or the plan delivers an NMI, whose
/// delivery blocks them until its handler's IRET.
pub open spec fn nmi_owed(g: Guest) -> bool {
    g.nmi_blocked || g.injection == Some(Injection::Nmi)
}

/// Route `r`, which leaves block `new`, keeps the IRET that an NMI owed (`nmi_owed`) where `owed`:
/// the view still owes it, unless the route puts back the state from before the entry, or reports
/// the NMI's delivery as interrupted, which unblocks NMIs (`routed`). Only an IRET's step ends the
/// blocking (`step::spec::finished`).
pub open spec fn holds_nmi(owed: bool, new: Block, r: Route) -> bool {
    owed && !(r is PutBack) && !(r matches Route::Report(info) && info.interrupted == Some(
        Injection::Nmi,
    )) ==> nmi_owed(new.guest())
}

} // verus!
