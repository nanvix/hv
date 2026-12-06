// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a step does to a block's guest.

use hv_hwspec::insn::{loads_rflags, step_skip};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use super::{Armed, BS, BTF, NT, TF};
use crate::block::Block;
use crate::block::complete::mode;
use crate::intercepts::{INTR, NMI_VECTOR};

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

/// What a step adds to the intercept vectors at 008h and 00Ch if `armed`: every exception but the
/// NMI's vector, and physical interrupts. VMRUN's own intercept, at 010h, isn't among them.
pub open spec fn vectors(armed: bool) -> (u32, u32) {
    if armed {
        (!NMI_VECTOR, INTR)
    } else {
        (0, 0)
    }
}

/// Block `new` keeps what the run path holds of block `old` beyond the guest's registers: where it
/// stands, its canonical form, its filter, the request for a fresh ASID, which a completion before
/// the step may have left (`Block::flush_asid_on_entry`), and the VP's IA32_SPEC_CTRL, its bits,
/// and where it lives, which the register switch reads around each run.
pub open spec fn kept(old: Block, new: Block) -> bool {
    &&& new.placement() == old.placement()
    &&& old.canonical() ==> new.canonical()
    &&& forall|c: Caps| #[trigger] new.filter_ok(c) == old.filter_ok(c)
    &&& new.asid_flush_requested() == old.asid_flush_requested()
    &&& new.spec_ctrl_view() == old.spec_ctrl_view()
    &&& new.spec_ctrl_bits() == old.spec_ctrl_bits()
    &&& new.virtualizes_spec_ctrl() == old.virtualizes_spec_ctrl()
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

/// DR6 `dr6` once step `a` ends, after its instruction if `done`: BS as the guest had it before
/// the step, unless the trap was the guest's own, by its TF.
pub open spec fn dr6(a: Armed, done: bool, dr6: u64) -> u64 {
    if done && a.tf {
        dr6
    } else {
        (dr6 & !BS) | (a.dr6 & BS)
    }
}

/// Guest `g` once step `a` is called off: its own TF and DR6.BS back, and NMIs blocked as they
/// were.
pub open spec fn disarmed(g: Guest, a: Armed) -> Guest {
    g.with_reg(Reg::Rflags, rflags(a, false, g.reg(Reg::Rflags))).with_reg(
        Reg::Dr6,
        dr6(a, false, g.reg(Reg::Dr6)),
    )
}

} // verus!
