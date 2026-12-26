// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The single step (V10; docs/architecture/svm-events-and-paging.md, "Events without virtual
//! NMIs"), with which the run path finds the NMI window without virtual NMIs: it steps the guest
//! over the IRET that ends a blocked NMI, or over the one instruction that an interrupt shadow
//! covers, and checks again. A step runs one instruction with RFLAGS.TF set, IA32_DEBUGCTL.BTF
//! clear, and no injection planned, and intercepts every exception, and physical interrupts, so
//! that nothing is delivered with the step's TF in its frame:
//! - `arm` steps only an instruction that `decode::step` allows, and not while the guest's own TF
//!   and BTF are both set, since clearing BTF would add a trap after an instruction that isn't a
//!   branch, but for the IRET that ends a blocked NMI, a control transfer after which the guest's
//!   own branch single-step traps anyway (APM Vol. 2 §13.1.6.2). It sets TF, clears DR6.BS so
//!   that the step's trap sets it afresh, and for an IRET starts the block's IRET step
//!   (`Block::start_iret_step`);
//! - the run path ORs `vectors` into the entry's intercepts, and loads IA32_DEBUGCTL with BTF
//!   clear;
//! - `finish` puts back the guest's own TF, or keeps the one that the instruction loaded if it
//!   loaded RFLAGS and completed, and the guest's own DR6.BS, unless the trap was the guest's own
//!   too: its TF made it, or SYSRET loaded TF, which traps before the instruction after it, where
//!   IRET's and POPF's trap one instruction later (APM Vol. 2 §13.1.4). It ends the IRET step,
//!   which unblocks NMIs only if the IRET completed, and sends what the step caught where it would
//!   have gone without the step (`spec::caught`);
//! - `disarm` calls the step off where its entry didn't run the guest: a gated entry,
//!   VMEXIT_INVALID, or a shutdown, after the run path puts back the block's state.
//!
//! The step lives in the run path's `Armed` value rather than in the block, so it never outlives
//! one `Processor::enter`, and hv's interface never sees it. Each of these keeps what the run path
//! holds of the block beyond the guest's registers (`spec::kept`).
//!
//! Two residuals need a guest that leaves DR6 dirty, which Linux's and Windows' #DB handlers
//! don't: DR6's B0 to B3 are sticky, so a breakpoint that the guest left reported before the
//! step, and that the stepped instruction hits again, reads as the step's own trap; and with a BS
//! left set, a MOV from DR6 in an interrupt shadow reads it clear, and a MOV to DR6 there gets it
//! back.

use hv_hwspec::svm::exit::{VMEXIT_EXCP0, VMEXIT_INTR};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::guest::Reg;
#[cfg(verus_only)]
use hv_virt::guest::spec::ran;
use hv_virt::reflect::DEBUG_CONDITIONS;
use vstd::prelude::*;

use crate::block::Block;
#[cfg(verus_only)]
use crate::block::proofs::lemma_written;
use crate::decode::step::{loads_rflags, skip, sysret};
use crate::intercepts::{DB, INTR, RESERVED_VECTORS};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// RFLAGS.TF (bit 8).
pub const TF: u64 = 0x100;

/// RFLAGS.NT (bit 14), with which an IRET outside 64-bit code returns from a task.
pub const NT: u64 = 0x4000;

/// IA32_DEBUGCTL.BTF (bit 1): TF traps only after branches.
pub const BTF: u64 = 0x2;

/// DR6.BS (bit 14): a single-step trap.
pub const BS: u64 = 0x4000;

/// What the run path holds of an armed step, until it ends (`finish`) or is called off
/// (`disarm`): the guest's own TF, whether the instruction loads RFLAGS itself
/// (`insn::loads_rflags`) and whether it is SYSRET, whose loaded TF traps at once
/// (`decode::spec::sysret`), whether it is the IRET that ends a blocked NMI, and the guest's DR6
/// before the step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Armed {
    pub tf: bool,
    pub loads_rflags: bool,
    pub sysret: bool,
    pub iret: bool,
    pub dr6: u64,
}

/// Where what a step caught goes (`spec::caught`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Finished {
    /// The run path enters the guest again, after a gate check, without the step.
    Again,
    /// The run path delivers the event at its next entry, as the plan's injection.
    Deliver(Injection),
    /// The run path goes on with the exit as without the step (`exits::decode`).
    Exit,
}

/// Arms a step over the instruction whose bytes at the guest's RIP are `bytes`, the IRET that ends
/// a blocked NMI if `iret`, or refuses it, leaving the block as it was (`spec::armed`).
pub fn arm(block: &mut Block, bytes: &[u8], iret: bool) -> (a: Option<Armed>)
    requires
        old(block).guest().injection is None,
        bytes.len() <= 15,
    ensures
        a == spec::armed(old(block).guest(), bytes@, iret),
        final(block).guest() == if a is Some {
            spec::stepping(old(block).guest())
        } else {
            old(block).guest()
        },
        final(block).spec_iret_step() == ((a is Some && iret) || old(block).spec_iret_step()),
        spec::kept(*old(block), *final(block)),
        ran(old(block).guest(), final(block).guest()),
{
    let mode = block.mode();
    let (rflags, dr6) = (block.reg(Reg::Rflags), block.reg(Reg::Dr6));
    let tf = rflags & TF != 0;
    if skip(&mode, bytes, rflags & NT != 0) || !iret && tf && block.reg(Reg::DebugCtl) & BTF != 0 {
        return None;
    }
    let loads = loads_rflags(&mode, bytes);
    let now = sysret(&mode, bytes);
    set(block, Reg::Rflags, rflags | TF);
    set(block, Reg::Dr6, dr6 & !BS);
    if iret {
        block.start_iret_step();
    }
    Some(Armed { tf, loads_rflags: loads, sysret: now, iret, dr6 })
}

/// The intercepts that an armed step adds at 008h and 00Ch (`spec::vectors`): every exception's
/// but those of vectors 2 and 9, which the APM reserves (`RESERVED_VECTORS`), and that of physical
/// interrupts.
pub fn vectors(armed: bool) -> (v: (u32, u32))
    ensures
        v == spec::vectors(armed),
{
    if armed {
        (!RESERVED_VECTORS, INTR)
    } else {
        (0, 0)
    }
}

/// Ends step `armed` after its entry's exit, with code `code`, EXITINFO1 `info1`, and EXITINFO2
/// `info2`, which the run path calls after `Block::note_exit` (`spec::finished`), and tells where
/// what it caught goes (`spec::outcome`).
pub fn finish(block: &mut Block, armed: Armed, code: u64, info1: u64, info2: u64) -> (f: Finished)
    requires
        old(block).guest().injection is None,
    ensures
        f == spec::outcome(old(block).guest(), armed, code, info1),
        final(block).guest() == spec::finished(old(block).guest(), armed, code, info1, info2),
        final(block).spec_iret_step() == (!armed.iret && old(block).spec_iret_step()),
        spec::kept(*old(block), *final(block)),
        ran(old(block).guest(), final(block).guest()),
{
    let (rflags, dr6) = (block.reg(Reg::Rflags), block.reg(Reg::Dr6));
    let done = code == VMEXIT_EXCP0 + 1 && dr6 & BS != 0;
    let own = armed.tf || (done && armed.sysret && rflags & TF != 0);
    let rflags = if done && armed.loads_rflags {
        rflags
    } else if armed.tf {
        rflags | TF
    } else {
        rflags & !TF
    };
    let dr6 = if done && own {
        dr6
    } else {
        (dr6 & !BS) | (armed.dr6 & BS)
    };
    let f = caught(&block.intercepts(), &armed, code, info1, done, own, dr6);
    set(block, Reg::Rflags, rflags);
    set(block, Reg::Dr6, dr6);
    if code == VMEXIT_EXCP0 + 14 && matches!(f, Finished::Deliver(_)) {
        set(block, Reg::Cr2, info2);
    }
    if armed.iret {
        block.end_iret_step(done);
    }
    f
}

/// Calls step `armed` off where its entry didn't run the guest (`spec::disarmed`): the guest's own
/// TF and DR6.BS come back, and an IRET step ends with NMIs still blocked, so that the IRET exits
/// again.
pub fn disarm(block: &mut Block, armed: Armed)
    ensures
        final(block).guest() == spec::disarmed(old(block).guest(), armed),
        final(block).spec_iret_step() == (!armed.iret && old(block).spec_iret_step()),
        spec::kept(*old(block), *final(block)),
        old(block).guest().injection is None ==> ran(old(block).guest(), final(block).guest()),
{
    let (rflags, dr6) = (block.reg(Reg::Rflags), block.reg(Reg::Dr6));
    let rflags = if armed.tf {
        rflags | TF
    } else {
        rflags & !TF
    };
    set(block, Reg::Rflags, rflags);
    set(block, Reg::Dr6, (dr6 & !BS) | (armed.dr6 & BS));
    if armed.iret {
        block.end_iret_step(false);
    }
}

/// Sets guest register `r`, a 64-bit one, to `v`, as `ControlBlock::set_reg` does, keeping the IRET
/// step and what `spec::kept` names (`block::proofs::lemma_written`).
fn set(block: &mut Block, r: Reg, v: u64)
    requires
        r == Reg::Rflags || r == Reg::Dr6 || r == Reg::Cr2,
    ensures
        final(block).guest() == old(block).guest().with_reg(r, v),
        final(block).spec_iret_step() == old(block).spec_iret_step(),
        spec::kept(*old(block), *final(block)),
{
    block.write(r, v);
    proof {
        lemma_written(*old(block), *block, r, v);
    }
}

/// Where what step `a` caught with exit `code` and EXITINFO1 `info1` goes, for a block that
/// intercepts `x`, the instruction completed if `done`, the trap the guest's own too if `own`, with
/// DR6 `dr6` once the step's own BS is gone (`spec::caught`).
// The comparisons spell the ranges as the specification states them.
#[allow(clippy::manual_range_contains)]
fn caught(x: &Intercepts, a: &Armed, code: u64, info1: u64, done: bool, own: bool, dr6: u64) -> (f:
    Finished)
    ensures
        f == spec::caught(*x, *a, code, info1, done, own, dr6),
{
    if code == VMEXIT_EXCP0 + 1 {
        if done && !own && (dr6 ^ a.dr6) & DEBUG_CONDITIONS == 0 {
            Finished::Again
        } else if x.exceptions & DB != 0 {
            Finished::Exit
        } else {
            Finished::Deliver(exception(1, info1))
        }
    } else if VMEXIT_EXCP0 <= code && code < VMEXIT_EXCP0 + 32 {
        let v = code - VMEXIT_EXCP0;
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

/// Exception `vector` as the step delivers it, with the error code from EXITINFO1 `info1` where
/// its exit reports one, and #DF's 0 (`spec::exception`).
// The comparisons spell the ranges as the specification states them.
#[allow(clippy::manual_range_contains)]
fn exception(vector: u64, info1: u64) -> (i: Injection)
    requires
        vector < 32,
    ensures
        i == spec::exception(vector, info1),
{
    let error_code = if (11 <= vector && vector <= 14) || vector == 17 || vector == 21 || vector
        == 30 {
        Some(info1 as u32)
    } else if vector == 8 {
        Some(0)
    } else {
        None
    };
    Injection::Exception { vector: vector as u8, error_code }
}

} // verus!
