// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a step does to a block's guest, and where what it caught goes.

use hv_hwspec::insn::{loads_rflags, step_skip};
use hv_hwspec::svm::exit::{
    VMEXIT_EXCP0, VMEXIT_INTR, exception_exit, exception_reports_error_code,
};
use hv_virt::block::ControlBlock;
use hv_virt::caps::{Caps, Intercepts};
use hv_virt::event::Injection;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;
use hv_virt::reflect::DEBUG_CONDITIONS;
use vstd::prelude::*;

use super::{Armed, BS, BTF, Finished, NT, TF};
use crate::block::Block;
use crate::block::complete::mode;
use crate::decode::spec::sysret;
use crate::intercepts::{DB, INTR, RESERVED_VECTORS};

verus! {

/// Whether a step may run the instruction that `bytes` start with in guest `g`, the IRET that ends
/// a blocked NMI if `iret`: one that `insn::step_skip` allows, with the guest's RFLAGS.NT, and not
/// while the guest's own TF and IA32_DEBUGCTL.BTF are both set, but for that IRET. Clearing BTF for
/// a step would add a trap after an instruction that isn't a branch; an IRET is a control
/// transfer, after which the guest's own branch single-step traps anyway (APM Vol. 2 §13.1.6.2).
pub open spec fn may_step(g: Guest, bytes: Seq<u8>, iret: bool) -> bool {
    let rflags = g.reg(Reg::Rflags);
    &&& !step_skip(mode(g), bytes, rflags & NT != 0)
    &&& (iret || !(rflags & TF != 0 && g.reg(Reg::DebugCtl) & BTF != 0))
}

/// The step that `arm` makes of guest `g`, over the instruction that `bytes` start with, the IRET
/// that ends a blocked NMI if `iret`, if it may step it.
pub open spec fn armed(g: Guest, bytes: Seq<u8>, iret: bool) -> Option<Armed> {
    if may_step(g, bytes, iret) {
        Some(
            Armed {
                tf: g.reg(Reg::Rflags) & TF != 0,
                loads_rflags: loads_rflags(mode(g), bytes),
                sysret: sysret(mode(g), bytes),
                iret,
                dr6: g.reg(Reg::Dr6),
            },
        )
    } else {
        None
    }
}

/// Guest `g` as a step enters it: TF set, and DR6.BS clear, so that the step's trap sets it
/// afresh.
pub open spec fn stepping(g: Guest) -> Guest {
    g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) | TF).with_reg(Reg::Dr6, g.reg(Reg::Dr6) & !BS)
}

/// What a step adds to the intercept vectors at 008h and 00Ch if `armed`: every exception but
/// vectors 2 and 9 (`RESERVED_VECTORS`), and physical interrupts. VMRUN's own intercept, at 010h,
/// isn't among them.
pub open spec fn vectors(armed: bool) -> (u32, u32) {
    if armed {
        (!RESERVED_VECTORS, INTR)
    } else {
        (0, 0)
    }
}

/// Block `new` keeps what the run path holds of block `old` beyond the guest's registers: where it
/// stands, its canonical form, its filter, the request for a fresh ASID, which a completion before
/// the step may have left (`Block::flush_asid_on_entry`), the VP's IA32_SPEC_CTRL, its bits, and
/// where it lives, which the register switch reads around each run, the bits of IA32_EFER that the
/// guest may set, by which `exits::msr` checks a WRMSR of it (`Block::efer_bits`), and what the exit
/// pipeline read of the last exit that it routed (`Block::route`).
pub open spec fn kept(old: Block, new: Block) -> bool {
    &&& new.placement() == old.placement()
    &&& old.canonical() ==> new.canonical()
    &&& forall|c: Caps| #[trigger] new.filter_ok(c) == old.filter_ok(c)
    &&& new.asid_flush_requested() == old.asid_flush_requested()
    &&& new.spec_ctrl_view() == old.spec_ctrl_view()
    &&& new.spec_ctrl_bits() == old.spec_ctrl_bits()
    &&& new.virtualizes_spec_ctrl() == old.virtualizes_spec_ctrl()
    &&& new.efer_bits() == old.efer_bits()
    &&& new.spec_routed() == old.spec_routed()
}

/// Whether exit `code`, after which DR6 is `dr6`, is the single-step trap after the stepped
/// instruction: a #DB with BS, which the step cleared.
pub open spec fn completed(code: u64, dr6: u64) -> bool {
    code == VMEXIT_EXCP0 + 1 && dr6 & BS != 0
}

/// RFLAGS `rflags` once step `a` ends, after its instruction if `done`: TF as the instruction
/// loaded it, where it loads RFLAGS, and otherwise the guest's own.
pub open spec fn rflags(a: Armed, done: bool, rflags: u64) -> u64 {
    if done && a.loads_rflags {
        rflags
    } else if a.tf {
        rflags | TF
    } else {
        rflags & !TF
    }
}

/// Whether the trap after step `a`'s instruction, which completed if `done` with RFLAGS `rflags`,
/// is the guest's own too: its TF made it, or the instruction is SYSRET and loaded TF from R11,
/// whose #DB comes "before the target instruction executes" (APM Vol. 2 §13.1.4), as the guest's
/// own would without the step. A TF that IRET or POPF loads traps only after the next instruction.
pub open spec fn owns(a: Armed, done: bool, rflags: u64) -> bool {
    a.tf || (done && a.sysret && rflags & TF != 0)
}

/// DR6 `dr6` once step `a` ends, after its instruction if `done`: BS as the guest had it before
/// the step, unless the trap was the guest's own too (`own`, `owns`).
pub open spec fn dr6(a: Armed, done: bool, own: bool, dr6: u64) -> u64 {
    if done && own {
        dr6
    } else {
        (dr6 & !BS) | (a.dr6 & BS)
    }
}

/// Exception `vector` as the step delivers it, with the error code that its exit reports in
/// EXITINFO1 `info1` (hv-hwspec's `exception_reports_error_code`), and #DF's, which is 0.
pub open spec fn exception(vector: u64, info1: u64) -> Injection {
    let error_code = if exception_reports_error_code(vector) {
        Some(info1 as u32)
    } else if vector == 8 {
        Some(0u32)
    } else {
        None
    };
    Injection::Exception { vector: vector as u8, error_code }
}

/// Where what step `a` caught with exit `code` and EXITINFO1 `info1` goes, for a block that
/// intercepts `x`, the instruction completed if `done`, the trap the guest's own too if `own`
/// (`owns`), with DR6 `dr6` after the step (svm-events-and-paging.md, "A step"):
/// - the step's own trap, with no other condition in DR6, ends it, unless the trap is the guest's
///   own too: the guest runs again;
/// - an exception that the block intercepts is the interface's exception exit, a #DB with the
///   guest's own conditions;
/// - one that only the step intercepts, the guest's own #DB among them, goes to the guest, as the
///   processor would have delivered it, but for these, which `Exit` sends on to `exits::decode`:
///   #BP and #OF are unreachable, since only INT3 and INTO raise them and the step runs neither
///   (`insn::step_skip`), and so is the NMI's vector, which the step doesn't intercept
///   (`vectors`); #TS, which a far CALL through a call gate can still raise in 64-bit code, is
///   `exits::decode`'s unsupported exit, since its exit leaves the error code undefined
///   (§15.12.11);
/// - a physical interrupt that only the step intercepts, at the root, ends the step before its
///   instruction, so that the root takes it when the guest runs again;
/// - any other exit, of an instruction that exits by itself among them, ends the step with that
///   exit.
pub open spec fn caught(
    x: Intercepts,
    a: Armed,
    code: u64,
    info1: u64,
    done: bool,
    own: bool,
    dr6: u64,
) -> Finished {
    if code == VMEXIT_EXCP0 + 1 {
        if done && !own && (dr6 ^ a.dr6) & DEBUG_CONDITIONS == 0 {
            Finished::Again
        } else if x.exceptions & DB != 0 {
            Finished::Exit
        } else {
            Finished::Deliver(exception(1, info1))
        }
    } else if exception_exit(code) {
        let v = (code - VMEXIT_EXCP0) as u64;
        if x.exceptions & (1u32 << v as u32) != 0 || v == 2 || v == 3 || v == 4 || v == 10 {
            Finished::Exit
        } else {
            Finished::Deliver(exception(v, info1))
        }
    } else if code == VMEXIT_INTR && !x.external_interrupt {
        Finished::Again
    } else {
        Finished::Exit
    }
}

/// Where what step `a` caught in guest `g` with exit `code` and EXITINFO1 `info1` goes (`caught`).
pub open spec fn outcome(g: Guest, a: Armed, code: u64, info1: u64) -> Finished {
    let done = completed(code, g.reg(Reg::Dr6));
    let own = owns(a, done, g.reg(Reg::Rflags));
    caught(g.intercepts, a, code, info1, done, own, dr6(a, done, own, g.reg(Reg::Dr6)))
}

/// Guest `g` once step `a` ends with exit `code`, EXITINFO1 `info1`, and EXITINFO2 `info2`: TF and
/// DR6 as `rflags` and `dr6` say, CR2 the address of a page fault that goes to the guest, which
/// its exit reports before CR2 is written (§15.12.15), and an IRET's NMI blocking over if the IRET
/// completed.
pub open spec fn finished(g: Guest, a: Armed, code: u64, info1: u64, info2: u64) -> Guest {
    let done = completed(code, g.reg(Reg::Dr6));
    let own = owns(a, done, g.reg(Reg::Rflags));
    let h = g.with_reg(Reg::Rflags, rflags(a, done, g.reg(Reg::Rflags))).with_reg(
        Reg::Dr6,
        dr6(a, done, own, g.reg(Reg::Dr6)),
    );
    let h = if code == VMEXIT_EXCP0 + 14 && outcome(g, a, code, info1) is Deliver {
        h.with_reg(Reg::Cr2, info2)
    } else {
        h
    };
    if a.iret {
        Guest { nmi_blocked: g.nmi_blocked && !done, ..h }
    } else {
        h
    }
}

/// Guest `g` once step `a` is called off: its own TF and DR6.BS back, and NMIs blocked as they
/// were.
pub open spec fn disarmed(g: Guest, a: Armed) -> Guest {
    g.with_reg(Reg::Rflags, rflags(a, false, g.reg(Reg::Rflags))).with_reg(
        Reg::Dr6,
        dr6(a, false, a.tf, g.reg(Reg::Dr6)),
    )
}

} // verus!
