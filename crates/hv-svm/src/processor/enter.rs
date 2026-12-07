// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's `Processor::enter` for SVM (`Runner::run`; docs/architecture/svm-control-blocks.md,
//! "Entry and exit"; svm-events-and-paging.md, "Events without virtual NMIs"): the guest runs,
//! through as many VMRUNs as it takes (`Runner::enter_once`), until an exit that the interface sees.
//!
//! Before each VMRUN but the first, hv's wiring takes the work that it must do before the guest
//! runs again (`Reentry`). The NMI window that the plan asks for is reported without a run where
//! it's open, opened by a step over the instruction in an interrupt shadow, or by a kick of the
//! processor itself where an event other than an NMI is planned. After each exit, the exit pipeline
//! routes it (`Block::route`), with the bytes at the guest's RIP where it asks for them, fetched
//! through hv's wiring (`fetch::fetch`). The run ends:
//! - with an exit that the block allows, once the block passes the entry checks again, and a
//!   child's IA32_DEBUGCTL has gained no bit and the child isn't halted unless it was;
//! - with the gate's hold before anything ran (`Exit::Gated`), or as hv's NMI (`Exit::Nmi`, reason
//!   0) where the gate or the wiring held back a VMRUN after the guest ran: hv's work comes first;
//! - with a triple fault or an unsupported exit, with the block put back as it was before its last
//!   VMRUN, but for its ASID, which it gives up, where the run left nothing to keep, or the routing
//!   or a check refused what it left.
//!
//! The run checks the block before each VMRUN as the interface asks of an entry, and puts it back
//! where it fails. Wherever the run doesn't enter the guest again, the injection that it planned is
//! reported as interrupted, for hv to deliver again, with NMIs unblocked where it's an NMI, whose
//! handler doesn't run yet. A check that fails after the backend's own changes to a valid block,
//! which change nothing that VMRUN's checks read, stops the processor (`cpu::stall`).

use hv_guest::fetch::{Fetched, MAX_INSTRUCTION_LEN};
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::exit::{Exit, ExitInfo};
#[cfg(verus_only)]
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Activity, Reg};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_only)]
use super::spec::{child_kept, ran_on, same_runner};
use super::{Reentry, Runner};
use crate::block::Block;
#[cfg(verus_only)]
use crate::block::exit::proofs::lemma_ran_trans;
use crate::block::run::Snapshot;
#[cfg(verus_only)]
use crate::block::run::spec::holds;
use crate::cpu::stall;
use crate::fetch::{self, Port};
use crate::step::{self, Armed};

verus! {

/// What the run checks at its end of a child's guest against its start (`spec::child_kept`).
struct Start {
    child: bool,
    debugctl: u64,
    halted: bool,
}

impl Start {
    /// What `block` holds at the run's start.
    fn of(block: &Block) -> (s: Start)
        ensures
            s.child == block.placement().child,
            s.debugctl == block.guest().reg(Reg::DebugCtl),
            s.halted == (block.guest().activity == Activity::Halted),
    {
        proof {
            hv_virt::guest::proofs::lemma_regs(Reg::DebugCtl);
        }
        Start {
            child: block.child(),
            debugctl: block.reg(Reg::DebugCtl),
            halted: matches!(block.activity(), Activity::Halted),
        }
    }

    /// Whether `block` keeps what the interface promises of a child's run since the start.
    fn kept(&self, block: &Block) -> (ok: bool)
        ensures
            ok == child_kept(self.child, self.debugctl, self.halted, block.guest()),
    {
        proof {
            hv_virt::guest::proofs::lemma_regs(Reg::DebugCtl);
        }
        !self.child || (block.reg(Reg::DebugCtl) & !self.debugctl == 0 && (self.halted
            || !matches!(block.activity(), Activity::Halted)))
    }
}

impl<H: Port + Reentry> Runner<H> {
    /// The bytes at the guest's RIP, where the exit pipeline asks for them (`Block::needs_bytes`),
    /// as the guest's own fetch could read them through hv's wiring, and none otherwise.
    fn bytes(&self, block: &Block) -> (f: Fetched)
        ensures
            f.len <= MAX_INSTRUCTION_LEN,
    {
        if block.needs_bytes() {
            fetch::fetch(block, &self.wiring, self.paging.features())
        } else {
            Fetched { bytes: [0u8;MAX_INSTRUCTION_LEN], len: 0 }
        }
    }

    /// Arms a step over the instruction in the guest's interrupt shadow, for its NMI window, where a
    /// step may run it (`step::arm`), with the bytes at RIP fetched through hv's wiring.
    fn shadow_step(&self, block: &mut Block) -> (a: Option<Armed>)
        requires
            old(block).guest().injection is None,
            self.spec_valid(old(block)),
        ensures
            final(block).guest().injection is None,
            ran(old(block).guest(), final(block).guest()),
            self.spec_valid(final(block)),
            final(block).placement() == old(block).placement(),
            old(block).canonical() ==> final(block).canonical(),
            forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            final(block).guest().reg(Reg::DebugCtl) == old(block).guest().reg(Reg::DebugCtl),
            final(block).guest().activity == old(block).guest().activity,
    {
        let f = fetch::fetch(block, &self.wiring, self.paging.features());
        let a = step::arm(block, slice_subrange(&f.bytes, 0, f.len), false);
        // A step changes the guest's TF and DR6.BS, which VMRUN's checks don't read.
        if !self.passes(block) {
            stall();
        }
        a
    }

    /// Ends the run with `exit`, hv's NMI, a triple fault, or an unsupported exit, with code `code`,
    /// where nothing since the block's last entry, which `armed` stepped or not, is to be kept:
    /// calls the step off, and reports the planned injection as interrupted, with NMIs unblocked
    /// where it's an NMI.
    fn held(
        &self,
        block: &mut Block,
        armed: Option<Armed>,
        exit: Exit,
        code: u64,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            same_runner(r0, *self),
            r0.spec_valid(&b0),
            b0.guest().intercepts.nmi,
            old(block).placement() == b0.placement(),
            ran(b0.guest(), Guest { injection: None, ..old(block).guest() }),
            b0.canonical() ==> old(block).canonical(),
            forall|c: Caps| #[trigger] old(block).filter_ok(c) == b0.filter_ok(c),
            child_kept(
                b0.placement().child,
                b0.guest().reg(Reg::DebugCtl),
                b0.guest().activity == Activity::Halted,
                old(block).guest(),
            ),
            exit is Nmi || exit is TripleFault || exit is Unsupported,
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        let i = block.take_injection();
        let ghost g1 = block.guest();
        if let Some(a) = armed {
            step::disarm(block, a);
        }
        proof {
            if armed is Some {
                lemma_ran_trans(b0.guest(), g1, block.guest());
            }
        }
        if let Some(Injection::Nmi) = i {
            block.unblock_nmis();
        }
        block.set_launched();
        // The block was valid, and the step and the plan change nothing that VMRUN's checks read
        // but the injection, which an EVENTINJ of 0 leaves out of them.
        if !self.passes(block) {
            stall();
        }
        proof {
            super::proofs::lemma_valid_controls(self, *block);
            super::proofs::lemma_valid_controls(&r0, b0);
        }
        ExitInfo { exit, insn_len: 0, interrupted: i, reason: code as u32 }
    }

    /// Ends the run with the gate's hold before anything ran (`Exit::Gated`): puts back the block
    /// as `first` holds it, from the run's start, and reports the planned injection as
    /// interrupted.
    fn not_run(
        &self,
        block: &mut Block,
        first: &Snapshot,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            same_runner(r0, *self),
            r0.spec_valid(&b0),
            holds(*first, b0),
            old(block).placement() == b0.placement(),
            b0.canonical() ==> old(block).canonical(),
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        block.put_back(first, Ghost(b0));
        proof {
            crate::block::run::proofs::lemma_alike(*block, b0);
        }
        let i = block.take_injection();
        // The block was valid, and the injection is the only change.
        if !self.passes(block) {
            stall();
        }
        proof {
            super::proofs::lemma_valid_controls(self, *block);
            super::proofs::lemma_valid_controls(&r0, b0);
            let d = b0.guest().reg(Reg::DebugCtl);
            assert(d & !d == 0) by (bit_vector);
        }
        ExitInfo { exit: Exit::Gated, insn_len: 0, interrupted: i, reason: 0 }
    }

    /// Puts back the block as snapshot `s` holds it, `taken`, from before its last VMRUN, which
    /// `armed` stepped or not, with a fresh ASID for its next entry (`Block::give_up_asid`), and
    /// ends the run with an unsupported exit with code `code`.
    #[allow(clippy::too_many_arguments, reason = "the snapshot, the step, the code, and ghosts")]
    fn give_up(
        &self,
        block: &mut Block,
        s: &Snapshot,
        Ghost(taken): Ghost<Block>,
        armed: Option<Armed>,
        code: u64,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            same_runner(r0, *self),
            r0.spec_valid(&b0),
            b0.guest().intercepts.nmi,
            holds(*s, taken),
            old(block).placement() == taken.placement(),
            taken.placement() == b0.placement(),
            ran(b0.guest(), Guest { injection: None, ..taken.guest() }),
            b0.canonical() ==> taken.canonical() && old(block).canonical(),
            forall|c: Caps| #[trigger] taken.filter_ok(c) == b0.filter_ok(c),
            child_kept(
                b0.placement().child,
                b0.guest().reg(Reg::DebugCtl),
                b0.guest().activity == Activity::Halted,
                taken.guest(),
            ),
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        // The run may have cached translations, under the ASID that it used, of state that the
        // put-back discards, such as a CR3 that the guest loaded: the block's next entry takes a
        // fresh ASID, which holds none of them. The put-back leaves the ASID alone.
        block.give_up_asid();
        block.put_back(s, Ghost(taken));
        proof {
            crate::block::run::proofs::lemma_alike(*block, taken);
        }
        self.held(
            block,
            armed,
            Exit::Unsupported { reason: code as u32 },
            code,
            Ghost(r0),
            Ghost(b0),
        )
    }
}

} // verus!
