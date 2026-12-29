// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The capabilities of a processor that runs guests, and what `Processor::enter`'s run keeps
//! (`enter`).

use hv_hwspec::svm::caps::{SvmCaps, np};
use hv_hwspec::svm::exit::{VMEXIT_EXCP0, VMEXIT_INVALID, VMEXIT_SHUTDOWN, save_defined};
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::Placement;
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::event::spec::len_fits;
use hv_virt::exit::{Exit, ExitInfo, GivenUp};
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Activity, Reg};
use vstd::prelude::*;

use super::chain::{At, Chain, last_route};
use super::{Ran, Runner};
use crate::block::Block;
use crate::block::events::Window;
use crate::block::events::spec::{debug_taken, injected_rip, own_debug, window_at_entry};
use crate::block::exit::spec::{nmi_owed, source};
use crate::block::exit::{Broke, End, Route, Routed};
use crate::block::run::regs::{
    carried, ended, finds_debugctl, keeps_debugctl, keeps_left, ran_once, run_of, takes,
};
use crate::block::run::spec::{beside_kept, entered_from, formed, intr_exits, owned_kept};
use crate::cpu::{On, Run, Vmrun};
use crate::exits::decode::Decoded;
use crate::exits::decode::spec::{debug_conditions, decode};
use crate::fetch::Port;
use crate::step::Armed;
use crate::step::spec::{armed as stepping_over, stepping};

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
/// guest is active, or still has that activity.
pub open spec fn child_kept(child: bool, debugctl: u64, activity: Activity, g: Guest) -> bool {
    child ==> {
        &&& g.reg(Reg::DebugCtl) & !debugctl == 0
        &&& g.activity == Activity::Active || g.activity == activity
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
    &&& r.spec_paging() == r0.spec_paging()
    &&& forall|x: Block| #[trigger] r.spec_valid(&x) == r0.spec_valid(&x)
    &&& forall|x: Block| #[trigger] r.spec_controls_ok(&x) == r0.spec_controls_ok(&x)
}

/// What `Processor::enter` promises of the runner `r0` and the block `b0` that it entered, which
/// it left as `r` and `b`, with exit `info` (`enter::Runner::run`), but the tags, which `enter`
/// itself adds the block's nested root to. `b` keeps hv-spec's report of the exit, which an exit
/// that the run routed takes from EXITINTINFO (`block::exit::spec::report`), with the exit's own
/// fields in VMX's form (hv-virt's `Exit::encoded`). An NMI that `b0` owed an IRET for
/// (`nmi_owed`) still blocks NMIs in `b`, unless its delivery is reported as interrupted or the run
/// stepped over an IRET (`Runner::spec_iret`). In each VMRUN that `enter` made, the guest ran on its
/// own registers (`ends`), and hv-svm's own changes to them are exactly the ones that the exits ask
/// for (`Chain::closes`).
pub open spec fn ran_on<H: Port>(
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
    &&& took(b0, b, info)
    &&& ends(r0, r, b0, b, info.exit, routed_last(b, info))
    &&& Chain::of(r0, r, b0).closes(b.guest(), info, b.spec_routed().end, routed_last(b, info))
}

/// The guest ran on its own registers in each VMRUN that `enter` made (T6; `block::run::regs`),
/// from runner `r0` and block `b0` to `r` and `b`, with exit `exit`, which is the last VMRUN's if
/// `reported`: the first found what was due to the guest, each later one what the one before it
/// left, and what the last one left is due next, but for the instructions that hv-svm completed and
/// the page faults that it handed over in between, or for a put-back where hv gives up (`ended`).
/// And the exit that `b` has a record of is the last VMRUN's (`recorded`). An `enter` that the gate held
/// back made none.
pub open spec fn ends<H>(
    r0: Runner<H>,
    r: Runner<H>,
    b0: Block,
    b: Block,
    exit: Exit,
    reported: bool,
) -> bool {
    &&& ended(r.on(), r0.spec_runs(), r.spec_runs(), b0.guest(), b.guest(), exit, reported)
    &&& recorded(r0, r, b)
    &&& exit is Gated ==> r.spec_runs() == r0.spec_runs()
}

/// Route record `t` has the exit of the last run that the processor made since `enter` started with
/// runner `r0`, by its own record of its runs, if it made one (#3027): its code and its information,
/// and the VMCB's control area as a whole, with EXITINTINFO and the interrupt shadow.
pub open spec fn reads_last<H>(r0: Runner<H>, r: Runner<H>, t: Routed) -> bool {
    let e = r.spec_runs().last().exit;
    r.spec_runs().len() > r0.spec_runs().len() ==> {
        &&& t.control == e
        &&& t.code == e.exit_code && t.info1 == e.exit_info1 && t.info2 == e.exit_info2
    }
}

/// The exit that block `b` has a record of at the end of an `enter` that started with runner `r0` is
/// the one of the last VMRUN that it made: the exit that the exit pipeline routed last
/// (`reads_last`), and there was one if the run gave up on it; or, where a VMRUN broke, that one's
/// code. Where that is VMEXIT_INVALID, the processor refused the VMRUN, so that it was no run, and no
/// record has it. This says then that no run followed the exit that the pipeline routed last.
pub open spec fn recorded<H>(r0: Runner<H>, r: Runner<H>, b: Block) -> bool {
    let (t, ran) = (b.spec_routed(), r.spec_runs().len() > r0.spec_runs().len());
    match t.end {
        End::Broken(code, _) if code != VMEXIT_INVALID => ran && r.spec_runs().last().exit.exit_code
            == code,
        End::Refused(_) => ran && reads_last(r0, r, t),
        _ => reads_last(r0, r, t),
    }
}

/// Block `b` holds the exit of run `e`, which processor `on` made, as `Runner::enter_once` hands it
/// on: what the processor reported of the exit (`Run::exit`); what the guest left in each register,
/// on the bits that the register holds (`takes`, `keeps_left`), with hv's forms of the others
/// (`formed`), with the rest of its view as it went in, and with what only the block has of it
/// (`beside_kept`); and the RIP at which it entered, with the one that goes back in its place if
/// the exit cut a software event's delivery short. It leaves open the bits of CR0, DR6, and DR7
/// that read as fixed values, which are as the processor saved them, IA32_DEBUGCTL, which
/// `keeps_debugctl` has, and IA32_SPEC_CTRL where hv doesn't switch it.
pub open spec fn holds_exit(on: On, e: Run, b: Block) -> bool {
    let g = b.guest();
    &&& e.exit == b.page()@.control
    &&& g == (Guest { regs: g.regs, syscall: g.syscall, spec_ctrl: g.spec_ctrl, ..e.guest })
    &&& takes(on, e, g) && keeps_left(e, g)
    &&& beside_kept(e.guest, g)
    &&& formed(b)
    &&& b.entry_rip() == injected_rip(e.guest) && b.rewind_rip() == e.guest.reg(Reg::Rip)
}

/// What one VMRUN of a guest with view `g`, stepped if `armed` (`Runner::enter_once`), adds to the
/// runs that the processor has made (`Cpu::spec_runs`), from runner `r0` to runner `r` and block
/// `b`, by how it ended, `ran`: nothing if the guest didn't run, since the gate held the VMRUN back
/// or its checks refused it, and otherwise its run, in which the guest found what it was due, and,
/// where hv keeps it (`Ran::Exited`), after which `b` holds what it left (`ran_once`), and the exit
/// itself (`holds_exit`). Where the VMRUN broke, `b`'s record has the exit's code.
#[verifier::opaque]
pub open spec fn logged<H>(
    r0: Runner<H>,
    r: Runner<H>,
    g: Guest,
    armed: Option<Armed>,
    b: Block,
    ran: Ran,
) -> bool {
    let (on, before, runs) = (r.on(), r0.spec_runs(), r.spec_runs());
    match ran {
        Ran::Gated => runs == before,
        Ran::Exited => {
            &&& ran_once(on, before, runs, g, Some(b.guest())) && holds_exit(on, runs.last(), b)
            &&& finds_debugctl(runs.last(), armed) && keeps_debugctl(runs.last(), armed, b.guest())
        },
        Ran::Broken(_) => b.spec_routed().end matches End::Broken(code, _) && if code
            == VMEXIT_INVALID {
            runs == before
        } else {
            &&& ran_once(on, before, runs, g, None) && runs.last().exit.exit_code == code
            &&& finds_debugctl(runs.last(), armed)
        },
    }
}

/// What an `enter` carries of that at each of its entries of block `b` on runner `r` (`carried`),
/// from its start with runner `r0` and block `b0`; that `b`'s last route is of the last run's exit
/// (`reads_last`); and that the guest that this route left, which the block's record has
/// (`Routed::guest`), is exactly the one that this exit gives (`Chain::awaits`).
pub open spec fn carries<H: Port>(r0: Runner<H>, r: Runner<H>, b0: Block, b: Block) -> bool {
    &&& carried(r.on(), r0.spec_runs(), r.spec_runs(), b0.guest(), b.guest())
    &&& reads_last(r0, r, b.spec_routed())
    &&& Chain::of(r0, r, b0).awaits(last_route(b), b.spec_routed().guest)
}

/// Exit `info`, with which a run left block `b`, is the exit that the exit pipeline routed last,
/// which was the last VMRUN's (`recorded`), rather than one that hv-svm makes itself (`made`).
pub open spec fn routed_last(b: Block, info: ExitInfo) -> bool {
    b.spec_routed().route == Route::Report(info) && b.spec_routed().end is Routed
}

/// The run from block `b0` that left block `b` reports exit `info` for a reason (#3027): it's
/// the exit that the exit pipeline routed last, in this run, which the VMCB's fields and the
/// instruction at RIP gave (`block::exit::spec::source`), or one that hv-svm makes itself (`made`).
pub open spec fn took(b0: Block, b: Block, info: ExitInfo) -> bool {
    ||| routed_last(b, info) && source(b.spec_routed(), info)
    ||| made(b0, b, info)
}

/// Exit `info` is one that hv-svm makes itself, without a VMRUN's exit of its own, for its reason,
/// with the run from block `b0` having left block `b`:
/// - the NMI window, open at an entry that goes ahead (`enters`), which the run reports without one;
/// - the #DB that an entry would deliver (`at_entry`), which was pending and which the block
///   intercepts (`own_debug`), with its conditions from DR6 as the #DB's detection leaves it
///   (`debug_taken`), as its own intercept would report them;
/// - hv's NMI, where the gate or hv's wiring (`Reentry::reenter`) held back a VMRUN after the
///   guest ran: the exit pipeline routed the guest's last exit back into it (`Route::Again`,
///   `Route::Step`), and the run ended held (`End::Held`);
/// - the gate's hold before the run's first VMRUN (`End::Held`, with no route back into the guest);
/// - an unsupported exit or a triple fault, where the run gives up (`gave_up`).
///
/// The first two are of no instruction, and interrupt no event.
pub open spec fn made(b0: Block, b: Block, info: ExitInfo) -> bool {
    let t = b.spec_routed();
    ||| {
        &&& info.exit is NmiWindow && info.reason == 0 && window_at_entry(b.guest()) is Open
        &&& info.insn_len == 0 && info.interrupted is None
        &&& enters(b0, b)
    }
    ||| {
        &&& info.exit == (Exit::Exception {
            vector: 1,
            error_code: None,
            payload: debug_conditions(b.guest().reg(Reg::Dr6)),
            software: false,
        })
        &&& info.reason == (VMEXIT_EXCP0 + 1) as u32
        &&& info.insn_len == 0 && info.interrupted is None
        &&& at_entry(b0, b) && own_debug(t.guest) is Intercepted
    }
    ||| info.exit is Nmi && info.reason == 0 && reentered(b) && t.end is Held
    ||| info.exit is Gated && info.reason == 0 && t.end is Held && !reentered(b)
    ||| gave_up(b, info)
}

/// A VMRUN that left exit code `code` broke, as the run found it (`why`): the code is
/// VMEXIT_SHUTDOWN or VMEXIT_INVALID, the VP's IA32_SPEC_CTRL that the run left sets a bit outside
/// the block's, or the run changed a bit of CR0 or CR4 that hv owns.
pub open spec fn broke(code: u64, why: Broke) -> bool {
    match why {
        Broke::Code => code == VMEXIT_SHUTDOWN || code == VMEXIT_INVALID,
        Broke::SpecCtrl { taken, bits } => taken & !bits != 0,
        Broke::Owned { cr0, cr4, was_cr0, was_cr4, cr0_mask, cr4_mask } => cr0 & cr0_mask != was_cr0
            & cr0_mask || cr4 & cr4_mask != was_cr4 & cr4_mask,
    }
}

/// The run from block `b0` that left block `b` stopped at an entry, with no exit of the guest's to
/// report and no step to make: it routed none yet (`End::Started`), or the last one back into the
/// guest (`Route::Again`), and got no further (`End::Routed`), and the guest is as the run's start or
/// that route left it (`Routed::guest`), but for a pending #DB, which the run took for the entry
/// (`debug_taken`). A run that dropped an exit since then keeps this only if it puts the guest back
/// to that entry, as an exit can leave any guest that hv-virt's `ran` allows.
pub open spec fn at_entry(b0: Block, b: Block) -> bool {
    let t = b.spec_routed();
    &&& t.end is Started && t.guest == b0.guest() || t.end is Routed && t.route is Again
    &&& b.guest() == debug_taken(t.guest)
}

/// The entry at which the run stopped (`at_entry`) goes ahead: no pending #DB ends the run there
/// instead, as one does that the block intercepts (`own_debug`). It asks the record's guest, which
/// still has the #DB that the run took since.
pub open spec fn enters(b0: Block, b: Block) -> bool {
    at_entry(b0, b) && !(own_debug(b.spec_routed().guest) is Intercepted)
}

/// Guest `h` is guest `g` as step `a` runs it over one instruction (`step::arm`), not the IRET that
/// ends a blocked NMI: the one in the guest's interrupt shadow, for its NMI window
/// (`window_at_entry`), whose bytes hv fetched for it since the last run of processor `at`
/// (`At::fetched`).
pub open spec fn shadow_stepped(at: At, g: Guest, h: Guest, a: Armed) -> bool {
    &&& window_at_entry(g) is Shadow
    &&& h == stepping(g)
    &&& exists|bytes: Seq<u8>| #[trigger]
        at.fetched(g, bytes) && stepping_over(g, bytes, false) == Some(a)
}

/// What goes in at the next VMRUN of the run from block `b0` on processor `at`, block `b`'s guest
/// with step `armed`, is exactly what the run's last route left (`block::exit::spec::taken_back`), or
/// its start:
/// - without a step, the guest at the entry, once a pending #DB is taken (`enters`);
/// - with the exit pipeline's step over an IRET, that step and the guest that the pipeline left
///   (`Route::Step`);
/// - with a step of the run's own, the guest at the entry as it steps (`shadow_stepped`).
pub open spec fn goes_in(at: At, b0: Block, b: Block, armed: Option<Armed>) -> bool {
    let t = b.spec_routed();
    match armed {
        None => enters(b0, b),
        Some(a) => {
            ||| t.end is Routed && t.route == Route::Step(a) && b.guest() == t.guest
            ||| exists|h: Block| #[trigger]
                enters(b0, h) && h.spec_routed() == t && shadow_stepped(at, h.guest(), b.guest(), a)
        },
    }
}

/// By its record `v`, the last VMRUN of runner `r`'s processor entered block `taken`, with a step's
/// intercepts exactly if `armed` (`entered_from`), and block `b` holds the exit that it took, with
/// its code and what it reports (#3027).
pub open spec fn exited_from<H>(
    r: Runner<H>,
    v: Vmrun,
    taken: Block,
    armed: bool,
    b: Block,
) -> bool {
    &&& entered_from(v, taken, armed)
    &&& r.spec_runs().last() == run_of(v)
    &&& v.taken().vmcb.control == b.page()@.control
}

/// Block `b` differs from `taken` only in what a run of its guest may change, after an exit that
/// defines that (`save_defined`): the guest's registers, but for the bits of CR0 and CR4 that hv
/// owns, its syscall MSRs, and its IA32_SPEC_CTRL. That these are what the guest left, `logged`
/// says.
pub open spec fn run_left(taken: Block, b: Block) -> bool {
    &&& save_defined(b.page().control.exit_code)
    &&& b.guest() == (Guest {
        regs: b.guest().regs,
        syscall: b.guest().syscall,
        spec_ctrl: b.guest().spec_ctrl,
        ..taken.guest()
    })
    &&& owned_kept(b.guest(), taken.guest())
    &&& b.placement() == taken.placement()
    &&& taken.canonical() ==> b.canonical()
    &&& forall|c: Caps| #[trigger] b.filter_ok(c) == taken.filter_ok(c)
}

/// The exit pipeline routed the last exit that it took from block `b`'s guest back into the guest
/// (`Route::Again`, `Route::Step`).
pub open spec fn reentered(b: Block) -> bool {
    b.spec_routed().route is Again || b.spec_routed().route is Step
}

/// The run that left block `b` gives up with exit `info` (`enter::Runner::held`), for the reason
/// that it recorded (`End`), which it records only with its evidence:
/// - on the exit that the exit pipeline routed last (`End::Refused`), with that exit's code: the
///   route put it back (`Refusal::Route`), the state that the route left fails the entry checks
///   (`Checks`), a child's guest didn't keep what the interface promises (`Kept`), or the route
///   reported an exit that didn't enter (`NotEntered`);
/// - where a VMRUN broke (`End::Broken`, `broke`), with the code that it left in the VMCB: a
///   triple fault for VMEXIT_SHUTDOWN, and an unsupported exit otherwise;
/// - with reason 0, where the block failed the entry checks once the guest's pending #DB was taken
///   (`End::Debug`): an unsupported exit with VMEXIT_INVALID's code.
pub open spec fn gave_up(b: Block, info: ExitInfo) -> bool {
    let t = b.spec_routed();
    match t.end {
        End::Refused(why) => {
            &&& info.exit == (Exit::Unsupported { reason: t.code as u32 })
            &&& info.reason == t.code as u32
            &&& why is Route ==> t.route is PutBack
            &&& why is NotEntered ==> (t.route matches Route::Report(i) && !i.exit.entered())
            &&& !(why is Reported)
        },
        End::Broken(code, why) => {
            &&& broke(code, why)
            &&& info.reason == code as u32
            &&& code == VMEXIT_SHUTDOWN ==> info.exit is TripleFault
            &&& code != VMEXIT_SHUTDOWN ==> info.exit == (Exit::Unsupported { reason: code as u32 })
        },
        End::Debug => info.reason == 0 && info.exit == (Exit::Unsupported { reason: u32::MAX }),
        _ => false,
    }
}

/// The exit that a run gave up which reports exit `info`, if it's a machine check's, on which hv
/// acts all the same (`Processor::gave_up_on`): `info` has the exit's code (`gave_up`), which hv
/// decodes to a machine check, whatever else the exit reports (`exits::decode`).
pub open spec fn gave_up_on(info: ExitInfo) -> Option<GivenUp> {
    let exit = decode(info.reason as u64, 0, 0, 0);
    if info.exit is Unsupported && exit == Decoded::Exit(Exit::MachineCheck { entry: false }) {
        Some(GivenUp::MachineCheck)
    } else {
        None
    }
}

/// What the run keeps at each of its entries of block `b`, from the start of `enter` with runner
/// `r0` and block `b0` (`enter::Runner::run`): the runner, the placement, a valid block that runs
/// of the guest could have left, but for the plan's next injection, none planned under a step
/// (`armed`), one whose length fits where `b0`'s did (hv-virt's `len_fits`), an NMI that `b0`
/// owed an IRET for still owed unless the run stepped over an IRET, and the canonical form and the
/// filter. Of `b0`, it keeps what `Runner::run` asks: `r0` valid for it, and its guest's NMIs
/// intercepted, with its physical interrupts too where the VP is a child's.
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
    &&& intr_exits(b0.placement().child, b0.guest().intercepts)
    &&& r0.spec_valid(&b0)
}

/// What the run keeps of block `b` where nothing since its last entry is to be kept, so that it can
/// end there (`enter::Runner::held`), from the start of `enter` with runner `r0` and block `b0`:
/// what it keeps at its entries (`looping`), but for the entry checks, with a child's guest as
/// hv-virt's interface promises it (`child_kept`).
pub open spec fn holding<H>(r0: Runner<H>, r: Runner<H>, b0: Block, b: Block) -> bool {
    let (g0, g) = (b0.guest(), b.guest());
    &&& same_runner(r0, r)
    &&& r0.spec_valid(&b0)
    &&& g0.intercepts.nmi
    &&& b.placement() == b0.placement()
    &&& ran(g0, Guest { injection: None, ..g })
    &&& b0.canonical() ==> b.canonical()
    &&& forall|c: Caps| #[trigger] b.filter_ok(c) == b0.filter_ok(c)
    &&& child_kept(b0.placement().child, g0.reg(Reg::DebugCtl), g0.activity, g)
    &&& len_fits(g0.injection) ==> len_fits(g.injection)
    &&& nmi_owed(g0) ==> nmi_owed(g) || r.spec_iret()
}

} // verus!
