// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each stage of the exit pipeline (`Block::route`) promises of the block that it leaves.

use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::{VMEXIT_EXCP0, VMEXIT_NMI};
use hv_spec::exit as model;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::event::spec::{cut_len, interruption};
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::guest::Reg;
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;

use super::{Route, Routed};
use crate::block::Block;
use crate::block::complete::mode;
use crate::exits::Handled;
use crate::exits::cr::Access;
use crate::exits::cr::spec::{access, operand, regs};
use crate::exits::decode::Decoded;
use crate::exits::decode::spec::decode;
use crate::exits::insn::Step;
use crate::exits::insn::spec::step;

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

/// What `Block::route` reads of the exit with code, EXITINFO1, and EXITINFO2 `exit` that left
/// guest `g`, with the bytes `bytes` at RIP, on a processor with capabilities `caps`, after an
/// entry that kicked its own CPU if `kicked`, which it routes `r` (`Routed`): the guest's DR6, which
/// `exits::decode` reads, where `exits::insn` takes an intercepted instruction, what hv makes of
/// the access to a control register that it takes to `exits::cr` (`cr::spec::cr_handled`'s), and
/// ECX, which `exits::msr` reads.
pub open spec fn read(
    g: Guest,
    exit: (u64, u64, u64),
    bytes: Seq<u8>,
    caps: SvmCaps,
    kicked: bool,
    r: Route,
) -> Routed {
    let (code, info1, info2) = exit;
    let s = step(g, code, info1, info2, bytes);
    Routed {
        code,
        info1,
        info2,
        dr6: g.reg(Reg::Dr6),
        kicked,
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
        route: r,
    }
}

/// Result `h` of an intercepted instruction whose exit has code `code` gives the report `info`:
/// an exit is `h`'s own, with `code` as its reason, and an exception that the instruction raises is
/// the interface's exception exit at it, with the exception's exit code as its reason.
pub open spec fn gave(h: Handled, code: u64, info: ExitInfo) -> bool {
    match h {
        Handled::Exit(e) => info.exit == e && info.reason == code as u32,
        Handled::Raise { vector, error_code } => {
            &&& info.exit == (Exit::Exception { vector, error_code, payload: 0, software: false })
            &&& info.reason == (VMEXIT_EXCP0 + vector as u64) as u32
        },
        _ => false,
    }
}

/// The exit that report `info` gives is the one that the processor took, as `t` records it
/// (`Routed`), which `exits::decode` decodes, or which completing its instruction gives
/// (`exits::insn`): by the instruction's step (`exits::insn::spec::step`), the backend's own
/// result, the access to a control register that exits (`cr::spec::access`), the MSR exit for the
/// MSR that ECX names, or #GP(0), which its hook raises, or VMMCALL's hypercall.
pub open spec fn found(t: Routed, info: ExitInfo) -> bool {
    match decode(t.code, t.info1, t.info2, t.dr6) {
        Decoded::Exit(e) => info.exit == e && info.reason == t.code as u32,
        Decoded::Instruction => match t.step {
            Step::Done(h, _) => gave(h, t.code, info),
            Step::Cr { .. } => t.access matches Access::Exit(e) && gave(
                Handled::Exit(e),
                t.code,
                info,
            ),
            Step::Msr { write, .. } => {
                ||| gave(Handled::Exit(Exit::Msr { msr: t.ecx, write }), t.code, info)
                ||| gave(Handled::Raise { vector: 13, error_code: Some(0) }, t.code, info)
            },
            Step::Vmmcall { .. } => gave(Handled::Exit(Exit::Hypercall), t.code, info),
        },
        Decoded::Again => false,
    }
}

/// The exit that report `info` gives comes from the exit that the processor took, as `t` records
/// it (`Routed`): the one that it decodes to (`found`), or the run path's own NMI window, where
/// the exit is the NMI after an entry that kicked its own CPU for one.
pub open spec fn source(t: Routed, info: ExitInfo) -> bool {
    ||| found(t, info)
    ||| t.code == VMEXIT_NMI && t.kicked && info.exit is NmiWindow && info.reason == t.code as u32
}

} // verus!
