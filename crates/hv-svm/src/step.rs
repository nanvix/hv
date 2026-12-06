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
//! - `disarm` calls the step off where its entry didn't run the guest: a gated entry,
//!   VMEXIT_INVALID, or a shutdown, after the run path puts back the block's state.
//!
//! The step lives in the run path's `Armed` value rather than in the block, so it never outlives
//! one `Processor::enter`, and hv's interface never sees it. Each of these keeps what the run path
//! holds of the block beyond the guest's registers (`spec::kept`).

use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;
#[cfg(verus_only)]
use hv_virt::guest::spec::ran;
use vstd::prelude::*;

use crate::block::Block;
#[cfg(verus_only)]
use crate::block::proofs::lemma_written;
use crate::decode::step::{loads_rflags, skip};
use crate::intercepts::{INTR, NMI_VECTOR};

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

/// What the run path holds of an armed step, until it ends or is called off (`disarm`): the
/// guest's own TF, whether the instruction loads RFLAGS itself (`insn::loads_rflags`), whether it
/// is the IRET that ends a blocked NMI, and the guest's DR6 before the step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Armed {
    pub tf: bool,
    pub loads_rflags: bool,
    pub iret: bool,
    pub dr6: u64,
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
    set(block, Reg::Rflags, rflags | TF);
    set(block, Reg::Dr6, dr6 & !BS);
    if iret {
        block.start_iret_step();
    }
    Some(Armed { tf, loads_rflags: loads, iret, dr6 })
}

/// The intercepts that an armed step adds at 008h and 00Ch (`spec::vectors`): every exception
/// but the NMI's vector, which isn't an exception's, and physical interrupts.
pub fn vectors(armed: bool) -> (v: (u32, u32))
    ensures
        v == spec::vectors(armed),
{
    if armed {
        (!NMI_VECTOR, INTR)
    } else {
        (0, 0)
    }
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

} // verus!
