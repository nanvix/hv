// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The capabilities of a processor that runs guests, and what `Processor::enter`'s run keeps
//! (`enter`).

use hv_hwspec::svm::caps::{SvmCaps, np};
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::Placement;
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::event::spec::len_fits;
use hv_virt::exit::ExitInfo;
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Activity, Reg};
use vstd::prelude::*;

use super::Runner;
use crate::block::Block;
use crate::block::exit::spec::nmi_owed;
use crate::step::Armed;

verus! {

/// Capabilities `caps` are ones that discovery accepts, as every processor's are (`caps::Caps`'s
/// invariant): nested paging, an ASID for guests, a physical-address width of 36 to 52 bits, a
/// linear one of 48 or 57, and EFER.LMA (bit 10) among the supported EFER bits.
pub open spec fn usable(caps: SvmCaps) -> bool {
    &&& np(caps)
    &&& caps.nasid >= 2
    &&& 36 <= caps.phys_width <= 52
    &&& caps.linear_width == 48 || caps.linear_width == 57
    &&& caps.efer_supported & 0x400 != 0
}

/// Guest `g`, a child's if `child`, keeps what the interface promises of a child's run since a
/// start with IA32_DEBUGCTL `debugctl` and activity `activity`: the MSR has gained no bit, and the
/// guest isn't halted, or waiting for a SIPI, unless it was.
pub open spec fn child_kept(child: bool, debugctl: u64, activity: Activity, g: Guest) -> bool {
    child ==> {
        &&& g.reg(Reg::DebugCtl) & !debugctl == 0
        &&& activity == Activity::Halted || g.activity != Activity::Halted
        &&& activity == Activity::WaitForSipi || g.activity != Activity::WaitForSipi
    }
}

/// Runner `r` holds what it held as `r0` that hv-virt reads, but the tags, and its mitigations.
pub open spec fn same_runner<H>(r0: Runner<H>, r: Runner<H>) -> bool {
    &&& r.id() == r0.id()
    &&& r.spec_offer() == r0.spec_offer()
    &&& r.spec_entry_caps() == r0.spec_entry_caps()
    &&& r.spec_current() == r0.spec_current()
    &&& r.spec_cached() == r0.spec_cached()
    &&& r.spec_linear() == r0.spec_linear()
    &&& r.spec_mitigations() == r0.spec_mitigations()
    &&& forall|x: Block| #[trigger] r.spec_valid(&x) == r0.spec_valid(&x)
    &&& forall|x: Block| #[trigger] r.spec_controls_ok(&x) == r0.spec_controls_ok(&x)
}

/// What `Processor::enter` promises of the runner `r0` and the block `b0` that it entered, which
/// it left as `r` and `b`, with exit `info` (`enter::Runner::run`), but the tags, which `enter`
/// itself adds the block's nested root to. `b` keeps hv-spec's report of the exit, which an exit
/// that the run routed takes from EXITINTINFO (`block::exit::spec::report`), with the exit's own
/// fields in VMX's form (hv-virt's `Exit::encoded`). An NMI that `b0` owed an IRET for
/// (`nmi_owed`) still blocks NMIs in `b`, unless its delivery is reported as interrupted or the run
/// stepped over an IRET (`Runner::spec_iret`).
pub open spec fn ran_on<H>(
    r0: Runner<H>,
    r: Runner<H>,
    b0: Block,
    b: Block,
    info: ExitInfo,
) -> bool {
    &&& same_runner(r0, r)
    &&& b.placement() == (Placement {
        launched: b0.placement().launched || info.exit.entered(),
        ..b0.placement()
    })
    &&& ran(b0.guest(), b.guest())
    &&& !info.exit.entered() ==> {
        &&& b.guest() == (Guest { injection: None, ..b0.guest() })
        &&& info.interrupted == b0.guest().injection
    }
    &&& len_fits(b0.guest().injection) ==> len_fits(info.interrupted)
    &&& info.exit.entered() && info.interrupted == Some(Injection::Nmi) ==> !b.guest().nmi_blocked
    &&& nmi_owed(b0.guest()) && info.interrupted != Some(Injection::Nmi) ==> b.guest().nmi_blocked
        || r.spec_iret()
    &&& child_kept(
        b0.placement().child,
        b0.guest().reg(Reg::DebugCtl),
        b0.guest().activity,
        b.guest(),
    )
    &&& r.spec_valid(&b)
    &&& r.spec_controls_ok(&b) == r0.spec_controls_ok(&b0)
    &&& b0.canonical() ==> b.canonical()
    &&& forall|c: Caps| #[trigger] b.filter_ok(c) == b0.filter_ok(c)
    &&& info.wf()
    &&& info.reportable()
    &&& info.reports(b.exit_report())
    &&& info.exit.described(b.exit_report())
    &&& b0.guest().allows_exit(info.exit)
    &&& b.guest().cr_exit_ok(info.exit)
}

/// What the run keeps at each of its entries of block `b`, from the start of `enter` with runner
/// `r0` and block `b0` (`enter::Runner::run`): the runner, the placement, a valid block that runs
/// of the guest could have left, but for the plan's next injection, none planned under a step
/// (`armed`), one whose length fits where `b0`'s did (hv-virt's `len_fits`), an NMI that `b0`
/// owed an IRET for still owed unless the run stepped over an IRET, and the canonical form and the
/// filter.
pub open spec fn looping<H>(
    r0: Runner<H>,
    r: Runner<H>,
    b0: Block,
    b: Block,
    armed: Option<Armed>,
) -> bool {
    &&& same_runner(r0, r)
    &&& b.placement() == b0.placement()
    &&& r.spec_valid(&b)
    &&& ran(b0.guest(), Guest { injection: None, ..b.guest() })
    &&& armed is Some ==> b.guest().injection is None
    &&& len_fits(b0.guest().injection) ==> len_fits(b.guest().injection)
    &&& nmi_owed(b0.guest()) ==> nmi_owed(b.guest()) || r.spec_iret()
    &&& b0.canonical() ==> b.canonical()
    &&& forall|c: Caps| #[trigger] b.filter_ok(c) == b0.filter_ok(c)
    &&& b0.guest().intercepts.nmi
    &&& r0.spec_valid(&b0)
}

} // verus!
