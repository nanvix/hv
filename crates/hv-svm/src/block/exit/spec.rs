// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each stage of the exit pipeline (`Block::route`) promises of the block that it leaves.

use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::delivery::interrupt_shadow;
use hv_hwspec::svm::exit::{
    VMEXIT_EXCP0, VMEXIT_INTR, VMEXIT_IOIO, VMEXIT_IRET, VMEXIT_NMI, VMEXIT_SMI,
};
use hv_spec::exit as model;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::event::spec::{cut_len, interruption, len_fits};
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::guest::Reg;
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;

use super::{End, Route, Routed};
use crate::block::Block;
use crate::block::complete::mode;
use crate::block::events::spec::{
    exit_interrupted, exit_nmi_blocked, insn_matches, needs_insn, rewinds, rewound, window_open,
};
use crate::block::run::regs::fault;
use crate::decode as insn;
use crate::exits::Handled;
use crate::exits::cr::Access;
use crate::exits::cr::spec::{access, done as cr_done, operand, regs};
use crate::exits::decode::Decoded;
use crate::exits::decode::spec::decode;
use crate::exits::insn::Step;
use crate::exits::insn::spec::{instruction, next_len, step};
use crate::exits::msr::spec::{done as msr_done, raises};
use crate::step::spec::{armed as stepping_over, finished, outcome, stepping};
use crate::step::{Armed, BS, Finished, TF};

verus! {

/// Whether `Block::route` reads the bytes at the guest's RIP after block `b`'s exit
/// (`Block::needs_bytes`): for a software event whose delivery the exit interrupted
/// (`events::spec::needs_insn`), at an IRET's exit, or for an instruction that hv decodes, but not a
/// one-byte IN or OUT.
pub open spec fn needs_bytes(b: Block) -> bool {
    let (c, g) = (b.page().control, b.guest());
    let next = next_len(mode(g), g.reg(Reg::Rip), c.exit_info2);
    c.exit_code != VMEXIT_EXCP0 + 8 && {
        ||| needs_insn(g, b.entry_rip(), b.page().save.rip, c.exit_int_info)
        ||| c.exit_code == VMEXIT_IRET
        ||| decode(c.exit_code, c.exit_info1, c.exit_info2, g.reg(Reg::Dr6)) is Instruction && !(
        c.exit_code == VMEXIT_IOIO && next == 1)
    }
}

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
/// handler runs yet. An NMI window that it reports is open (`events::spec::window_open`), as hv-vp
/// needs before it injects the NMI. Its instruction length is one that hv-spec's report of it can give
/// (`ExitInfo::reportable`), and the block keeps a report of it (`ControlBlock::exit_report`),
/// which describes it in VMX's form (`Exit::described`). Where the injection that `g` planned
/// fits its length (hv-virt's `len_fits`), so does the event that a report hands back as
/// interrupted, and the one that the plan injects at the next entry.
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
        &&& info.exit is NmiWindow ==> window_open(new.guest())
    }
    &&& r is Step ==> new.guest().injection is None
    &&& len_fits(g.injection) ==> {
        &&& r matches Route::Report(info) ==> len_fits(info.interrupted)
        &&& r is Again ==> len_fits(new.guest().injection)
    }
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

/// Guest `g` holds what the exit left in guest `g0` (`Block::note_exit` and `step::finish`, for an
/// exit that the step doesn't catch): every register but RIP, which goes back where the exit cut a
/// delivery short, RFLAGS.TF and DR6.BS, which the entry's step takes back.
pub open spec fn left(g0: Guest, g: Guest) -> bool {
    &&& forall|r: Reg|
        r != Reg::Rip && r != Reg::Rflags && r != Reg::Dr6 ==> #[trigger] g.reg(r) == g0.reg(r)
    &&& g.reg(Reg::Rflags) & !TF == g0.reg(Reg::Rflags) & !TF
    &&& g.reg(Reg::Dr6) & !BS == g0.reg(Reg::Dr6) & !BS
}

/// The guest that block `b`'s exit with EXITINTINFO `events` leaves, as `Block::note_exit` takes it in:
/// RIP back where the exit cut a delivery short, the interrupt shadow and NMI blocking as the exit
/// left them, and no injection planned.
pub open spec fn noted(b: Block, events: u64) -> Guest {
    let (g, entry_rip, rip) = (b.guest(), b.entry_rip(), b.page().save.rip);
    Guest {
        shadow: interrupt_shadow(b.page().control.interrupt_state),
        nmi_blocked: exit_nmi_blocked(g, entry_rip, rip, events),
        injection: None,
        ..rewound(g, rewinds(g, entry_rip, rip, events), b.rewind_rip())
    }
}

/// The guest from which `Block::route` reads the exit of block `b`, after an entry that stepped it
/// if `armed`: the one that the exit left (`noted`), and, after a step, as the step's end leaves it
/// (`step::spec::finished`).
pub open spec fn exited(b: Block, armed: Option<Armed>) -> Guest {
    let c = b.page().control;
    let g = noted(b, c.exit_int_info);
    match armed {
        Some(a) => finished(g, a, c.exit_code, c.exit_info1, c.exit_info2),
        None => g,
    }
}

/// Guest `h` is the one that hv sees after an exit that it reports, which cut short the delivery of
/// `i`, where the exit left guest `g` (`exited`): the same, but for NMIs, unblocked where that event is
/// an NMI, since its handler doesn't run yet.
#[verifier::opaque]
pub open spec fn reported(g: Guest, i: Option<Injection>, h: Guest) -> bool {
    h == (Guest { nmi_blocked: g.nmi_blocked && i != Some(Injection::Nmi), ..g })
}

/// The page fault that block `b`'s exit reports, by its address, if it's one (`run::regs::fault`).
pub open spec fn page_fault(b: Block) -> Option<u64> {
    fault(b.page().control.exit_code, b.page().control.exit_info2)
}

/// The instruction that the bytes `bytes` at the RIP of block `b`'s guest hold, if they hold one.
pub open spec fn insn_at(b: Block, bytes: Seq<u8>) -> Option<insn::Decoded> {
    match instruction(mode(b.guest()), bytes) {
        Some((insn, len, lock)) => Some(insn::Decoded { insn, len: len as u8, lock }),
        None => None,
    }
}

/// The event whose delivery block `b`'s exit with EXITINTINFO `events` cut short
/// (`events::spec::exit_interrupted`), with the bytes `bytes` at RIP: a software event of the guest's
/// own has the length of the instruction there.
pub open spec fn cut(b: Block, events: u64, bytes: Seq<u8>) -> Option<Injection> {
    exit_interrupted(b.guest(), b.entry_rip(), b.page().save.rip, events, insn_at(b, bytes))
}

/// Where that event needs the instruction for its length (`events::spec::needs_insn`), the bytes
/// `bytes` hold the one that raised it (`events::spec::insn_matches`). hv takes no other exit back,
/// and reports no other: it gives up on one whose bytes hold another instruction, or none.
pub open spec fn raised(b: Block, events: u64, bytes: Seq<u8>) -> bool {
    needs_insn(b.guest(), b.entry_rip(), b.page().save.rip, events) ==> (insn_at(
        b,
        bytes,
    ) matches Some(d) && insn_matches(events, d))
}

/// Where what the step of block `b`'s entry caught goes, if it stepped the guest (`armed`,
/// `step::spec::outcome`), and `Exit` if it didn't.
pub open spec fn ended(b: Block, armed: Option<Armed>) -> Finished {
    let c = b.page().control;
    match armed {
        Some(a) => outcome(noted(b, c.exit_int_info), a, c.exit_code, c.exit_info1),
        None => Finished::Exit,
    }
}

/// Whether block `b`'s exit, after an entry that stepped the guest if `armed`, ends the step
/// (`ended`'s `Exit`): the exit is the guest's, not the step's own.
pub open spec fn stepped(b: Block, armed: Option<Armed>) -> bool {
    ended(b, armed) is Exit
}

/// What `Block::route` reads of the exit with code, EXITINFO1, and EXITINFO2 `exit` that left
/// block `b`, with the bytes `bytes` at RIP, on a processor with capabilities `caps`, after an
/// entry that kicked its own CPU if `kicked`, which it routes `r` (`Routed`): whether the NMI window is
/// open (`events::spec::window_open`), the guest's DR6, which
/// `exits::decode` reads, where `exits::insn` takes an intercepted instruction, what hv makes of
/// the access to a control register that it takes to `exits::cr` (`cr::spec::cr_handled`'s), and
/// ECX, which names the MSR that `exits::msr` takes, and whether its hook raises #GP(0) for it
/// (`msr::spec::raises`). `route` then keeps the guest that it leaves in place of `b`'s (`guest`).
pub open spec fn read(
    b: Block,
    exit: (u64, u64, u64),
    bytes: Seq<u8>,
    caps: SvmCaps,
    kicked: bool,
    r: Route,
) -> Routed {
    let (code, info1, info2) = exit;
    let g = b.guest();
    let s = step(g, code, info1, info2, bytes);
    Routed {
        code,
        info1,
        info2,
        control: b.page()@.control,
        dr6: g.reg(Reg::Dr6),
        kicked,
        window: window_open(g),
        step: s,
        access: match s {
            Step::Cr { insn, size, .. } => access(
                caps,
                regs(g),
                (g.cr0_owned, g.cr4_owned),
                mode(g),
                insn,
                g.reg(Reg::Gpr(operand(insn))),
                size,
            ),
            _ => Access::Refused,
        },
        ecx: g.reg(Reg::Gpr(1)) as u32,
        raised: match s {
            Step::Msr { write, .. } => raises(b, g.reg(Reg::Gpr(1)) as u32, write),
            _ => false,
        },
        guest: g,
        route: r,
        end: End::Routed,
    }
}

/// Result `h` of an intercepted instruction of `len` bytes whose exit has code `code` gives the
/// report `info`: an exit is `h`'s own, of the instruction's length, with `code` as its reason,
/// and an exception that the instruction raises is the interface's exception exit at it, of no
/// length, with the exception's exit code as its reason.
pub open spec fn gave(h: Handled, code: u64, len: u8, info: ExitInfo) -> bool {
    match h {
        Handled::Exit(e) => info.exit == e && info.insn_len == len && info.reason == code as u32,
        Handled::Raise { vector, error_code } => {
            &&& info.exit == (Exit::Exception { vector, error_code, payload: 0, software: false })
            &&& info.insn_len == 0
            &&& info.reason == (VMEXIT_EXCP0 + vector as u64) as u32
        },
        _ => false,
    }
}

/// The exit that report `info` gives is the one that the processor took, as `t` records it
/// (`Routed`), which `exits::decode` decodes, of no length but a software event's that it cut short
/// (`cut_len`), or which completing its instruction gives (`exits::insn`), of the instruction's
/// length (`gave`): by the instruction's step (`exits::insn::spec::step`), the backend's own
/// result, the access to a control register that exits (`cr::spec::access`), the MSR exit for the
/// MSR that ECX names, or #GP(0) where its hook raises that, or VMMCALL's hypercall.
pub open spec fn found(t: Routed, info: ExitInfo) -> bool {
    match decode(t.code, t.info1, t.info2, t.dr6) {
        Decoded::Exit(e) => {
            &&& info.exit == e && info.reason == t.code as u32
            &&& info.insn_len == cut_len(info.interrupted)
        },
        Decoded::Instruction => match t.step {
            Step::Done(h, len) => gave(h, t.code, len, info),
            Step::Cr { len, .. } => t.access matches Access::Exit(e) && gave(
                Handled::Exit(e),
                t.code,
                len,
                info,
            ),
            Step::Msr { write, len } => if t.raised {
                gave(Handled::Raise { vector: 13, error_code: Some(0) }, t.code, len, info)
            } else {
                gave(Handled::Exit(Exit::Msr { msr: t.ecx, write }), t.code, len, info)
            },
            Step::Vmmcall { len } => gave(Handled::Exit(Exit::Hypercall), t.code, len, info),
        },
        Decoded::Again => false,
    }
}

/// The exit that report `info` gives comes from the exit that the processor took, as `t` records
/// it (`Routed`): the one that it decodes to (`found`), or the run path's own NMI window, of no
/// length, where the exit is the NMI after an entry that kicked its own CPU for one, and the window
/// is open.
pub open spec fn source(t: Routed, info: ExitInfo) -> bool {
    ||| found(t, info)
    ||| {
        &&& t.code == VMEXIT_NMI && t.kicked && t.window
        &&& info.exit is NmiWindow && info.reason == t.code as u32 && info.insn_len == 0
    }
}

/// Route `r` takes guest `g` back in, as guest `left`, unchanged but for the event `i` to deliver at
/// the next entry, or none.
pub open spec fn goes_on(g: Guest, i: Option<Injection>, r: Route, left: Guest) -> bool {
    r is Again && left == (Guest { injection: i, ..g })
}

/// hv's run path takes the exit with code `code` itself (`Block::own`), after an entry that kicked
/// its own CPU for an NMI window if `kicked`: the kick's NMI, or IRET's, which hv intercepts while it
/// tracks a blocked NMI.
pub open spec fn own(code: u64, kicked: bool) -> bool {
    code == VMEXIT_NMI && kicked || code == VMEXIT_IRET
}

/// How `r` takes guest `g` back in, as guest `left`, after an exit of hv's own (`own`) with code
/// `code`, which cut short the delivery of `cut`: with that event to deliver again, or, after IRET's
/// exit that cut none short, stepping over the IRET that `bytes` start with (`step::spec::armed`).
pub open spec fn own_back(
    g: Guest,
    code: u64,
    cut: Option<Injection>,
    bytes: Seq<u8>,
    r: Route,
    left: Guest,
) -> bool {
    if code == VMEXIT_IRET && cut is None {
        &&& r matches Route::Step(a) && stepping_over(g, bytes, true) == Some(a)
        &&& left == stepping(g)
    } else {
        goes_on(g, cut, r, left)
    }
}

/// Guest `g` with the event to deliver that its intercepted instruction raises, where hv makes `h`
/// of it: an exception that the block doesn't intercept, or the event of an instruction for which
/// hv's interface has no exit. None for any other `h`.
pub open spec fn planned(g: Guest, h: Handled) -> Option<Guest> {
    match h {
        Handled::Raise { vector, error_code } => if g.allows_exit(
            Exit::Exception { vector, error_code, payload: 0, software: false },
        ) {
            None
        } else {
            Some(Guest { injection: Some(Injection::Exception { vector, error_code }), ..g })
        },
        Handled::Deliver(e) => Some(Guest { injection: Some(e), ..g }),
        _ => None,
    }
}

/// The guest that goes back in after an exit of block `b`'s guest with code, EXITINFO1, and EXITINFO2
/// `exit` for an intercepted instruction, whose bytes at RIP are `bytes`, on a processor with
/// capabilities `caps`: as the backend's completion of the instruction leaves it
/// (`exits::cr::spec::done`, `exits::msr::spec::done`), or with the event that it raises (`planned`).
/// None where hv doesn't finish the instruction itself.
#[verifier::opaque]
pub open spec fn insn_back(
    b: Block,
    exit: (u64, u64, u64),
    bytes: Seq<u8>,
    caps: SvmCaps,
) -> Option<Guest> {
    let g = b.guest();
    let msr = g.reg(Reg::Gpr(1)) as u32;
    match step(g, exit.0, exit.1, exit.2, bytes) {
        Step::Done(h, _) => planned(g, h),
        Step::Cr { insn, len, size } => cr_done(caps, g, insn, len, size),
        Step::Msr { write, len } => if raises(b, msr, write) {
            planned(g, Handled::Raise { vector: 13, error_code: Some(0) })
        } else {
            msr_done(b, msr, write, len)
        },
        Step::Vmmcall { .. } => None,
    }
}

/// How `r` takes block `b`'s guest back in, as guest `left`, after an exit `exit` that the run path
/// leaves to `exits::decode`, which cut short the delivery of `cut`: after an SMI, a child's, which
/// SMM has taken by then, with that event to deliver again, and after an intercepted instruction that
/// hv finishes itself (`insn_back`). After any other exit, it doesn't.
pub open spec fn decoded_back(
    b: Block,
    exit: (u64, u64, u64),
    cut: Option<Injection>,
    bytes: Seq<u8>,
    caps: SvmCaps,
    r: Route,
    left: Guest,
) -> bool {
    match decode(exit.0, exit.1, exit.2, b.guest().reg(Reg::Dr6)) {
        Decoded::Again => exit.0 == VMEXIT_SMI && goes_on(b.guest(), cut, r, left),
        Decoded::Exit(_) => false,
        Decoded::Instruction => r is Again && cut is None && insn_back(b, exit, bytes, caps)
            == Some(left),
    }
}

/// Where `f` takes the exit with code `code` back into guest `g`, only a step of hv's caught it: the
/// step's own #DB, or a physical interrupt that the block doesn't intercept (`Again`), or an exception
/// that it doesn't intercept, which goes to the guest (`Deliver`, `planned`).
pub open spec fn step_caught(g: Guest, code: u64, f: Finished) -> bool {
    match f {
        Finished::Again => code == VMEXIT_EXCP0 + 1 || code == VMEXIT_INTR
            && !g.intercepts.external_interrupt,
        Finished::Deliver(e) => e matches Injection::Exception { vector, error_code } && code
            == VMEXIT_EXCP0 + vector && planned(g, Handled::Raise { vector, error_code }) is Some,
        Finished::Exit => true,
    }
}

/// How `r` takes block `b`'s guest back in, as guest `left`, after an exit with code, EXITINFO1, and
/// EXITINFO2 `exit`, which ended the entry's step as `f` says and cut short the delivery of `cut`, with
/// the bytes `bytes` at RIP, after an entry that kicked its own CPU if `kicked`:
/// - after an exit that only a step of hv's caught (`step_caught`), the guest goes on with the event
///   that the exit cut short, or with the exception that the step caught, to deliver;
/// - after an exit of hv's own, as `own_back` says, and after any other, as `decoded_back` does.
pub open spec fn goes_back(
    b: Block,
    f: Finished,
    exit: (u64, u64, u64),
    kicked: bool,
    cut: Option<Injection>,
    bytes: Seq<u8>,
    caps: SvmCaps,
    r: Route,
    left: Guest,
) -> bool {
    &&& step_caught(b.guest(), exit.0, f)
    &&& match f {
        Finished::Again => goes_on(b.guest(), cut, r, left),
        Finished::Deliver(e) => cut is None && goes_on(b.guest(), Some(e), r, left),
        Finished::Exit => if own(exit.0, kicked) {
            own_back(b.guest(), exit.0, cut, bytes, r, left)
        } else {
            decoded_back(b, exit, cut, bytes, caps, r, left)
        },
    }
}

/// The run may take the exit that block `b0` took, after an entry that stepped the guest if `armed`,
/// back into the guest as `r` instead of reporting it, and `left` is exactly the guest that goes back
/// in (`goes_back`): from block `b`, whose guest is the one that the exit left (`exited`), and with no
/// event to deliver but the one that the exit cut short (`cut`, `raised`), or one that the exit itself
/// gives.
/// It leaves open whether the next entry kicks its own CPU (`Route::Again`'s `kick`), on which only
/// the time of an NMI window's report depends.
#[verifier::opaque]
pub open spec fn taken_back(
    b0: Block,
    armed: Option<Armed>,
    bytes: Seq<u8>,
    caps: SvmCaps,
    r: Route,
    left: Guest,
) -> bool {
    let c = b0.page().control;
    raised(b0, c.exit_int_info, bytes) && exists|b: Block|
        {
            &&& b.guest() == exited(b0, armed)
            &&& b.efer_bits() == b0.efer_bits()
            &&& b.placement() == b0.placement()
            &&& #[trigger] goes_back(
                b,
                ended(b0, armed),
                (c.exit_code, c.exit_info1, c.exit_info2),
                b0.spec_kicked(),
                cut(b0, c.exit_int_info, bytes),
                bytes,
                caps,
                r,
                left,
            )
        }
}

} // verus!
