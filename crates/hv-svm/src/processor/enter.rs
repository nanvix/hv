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
//!   VMRUN, where the run left nothing to keep, or the routing or a check refused what it left.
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
use super::spec::{child_kept, looping, ran_on, same_runner};
use super::{Ran, Reentry, Runner};
use crate::block::Block;
use crate::block::events::Window;
use crate::block::exit::Route;
#[cfg(verus_only)]
use crate::block::exit::proofs::{lemma_ran_allows, lemma_ran_trans};
use crate::block::run::Snapshot;
#[cfg(verus_only)]
use crate::block::run::proofs::lemma_same;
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
    /// `armed` stepped or not, and ends the run with an unsupported exit with code `code`.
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

    /// Runs `block`'s guest until an exit that hv-virt's interface sees (`spec::ran_on`), as
    /// `Processor::enter` asks, but for the processor's tags, to which the caller adds the block's
    /// nested root.
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::spinoff_prover]
    pub(super) fn run(&mut self, block: &mut Block) -> (info: ExitInfo)
        requires
            old(self).spec_valid(old(block)),
            old(block).guest().intercepts.nmi,
        ensures
            ran_on(*old(self), *final(self), *old(block), *final(block), info),
    {
        let ghost (r0, b0) = (*self, *block);
        let start = Start::of(block);
        let first = block.snapshot();
        let mut armed: Option<Armed> = None;
        let mut may_kick = true;
        let mut again = false;
        proof {
            let d = b0.guest().reg(Reg::DebugCtl);
            assert(d & !d == 0) by (bit_vector);
        }
        loop
            invariant
                r0 == *old(self),
                b0 == *old(block),
                looping(r0, *self, b0, *block, armed),
                child_kept(start.child, start.debugctl, start.halted, block.guest()),
                start.child == b0.placement().child,
                start.debugctl == b0.guest().reg(Reg::DebugCtl),
                start.halted == (b0.guest().activity == Activity::Halted),
                holds(first, b0),
                !again ==> armed is None,
        {
            if again && !self.wiring.reenter() {
                return self.held(block, armed, Exit::Nmi, 0, Ghost(r0), Ghost(b0));
            }
            let mut kick = false;
            if armed.is_none() {
                match block.window_at_entry() {
                    Window::Open => {
                        block.set_launched();
                        proof {
                            super::proofs::lemma_valid_controls(self, *block);
                            super::proofs::lemma_valid_controls(&r0, b0);
                        }
                        return ExitInfo {
                            exit: Exit::NmiWindow,
                            insn_len: 0,
                            interrupted: None,
                            reason: 0,
                        };
                    },
                    Window::Shadow => {
                        let ghost h = block.guest();
                        armed = self.shadow_step(block);
                        proof {
                            assert(Guest { injection: None, ..h } == h);
                            lemma_ran_trans(b0.guest(), h, block.guest());
                        }
                    },
                    Window::Kick => kick = may_kick,
                    Window::Wait => {},
                }
            }
            let (outcome, s, taken) = self.enter_once(block, armed, kick);
            proof {
                if !(outcome is Exited) {
                    lemma_same(*block, taken@);
                }
            }
            match outcome {
                Ran::Gated => {
                    if !again {
                        return self.not_run(block, &first, Ghost(r0), Ghost(b0));
                    }
                    return self.held(block, armed, Exit::Nmi, 0, Ghost(r0), Ghost(b0));
                },
                Ran::Broken(e) => {
                    let code = block.exit_code();
                    return self.held(block, armed, e, code, Ghost(r0), Ghost(b0));
                },
                Ran::Exited => {},
            }
            let ghost ex = block.guest();
            proof {
                super::proofs::lemma_ran_regs(taken@.guest(), ex);
                lemma_ran_trans(
                    b0.guest(),
                    Guest { injection: None, ..taken@.guest() },
                    Guest { injection: None, ..ex },
                );
            }
            let code = block.exit_code();
            let f = self.bytes(block);
            let route = block.route(
                self.cpu.caps().svm(),
                armed,
                slice_subrange(&f.bytes, 0, f.len),
            );
            proof {
                assert(ran(
                    Guest { injection: None, ..ex },
                    Guest { injection: None, ..block.guest() },
                ));
                lemma_ran_trans(
                    b0.guest(),
                    Guest { injection: None, ..ex },
                    Guest { injection: None, ..block.guest() },
                );
                lemma_ran_allows(b0.guest(), Guest { injection: None, ..ex });
            }
            let ok = self.passes(block) && start.kept(block);
            match route {
                Route::Report(info) => {
                    let entered =
                        !matches!(info.exit, Exit::Gated | Exit::MachineCheck { entry: true });
                    if ok && entered {
                        block.set_launched();
                        proof {
                            super::proofs::lemma_valid_controls(self, *block);
                            super::proofs::lemma_valid_controls(&r0, b0);
                        }
                        return info;
                    }
                },
                Route::Again { kick } => {
                    if ok {
                        armed = None;
                        may_kick = kick;
                        again = true;
                        continue;
                    }
                },
                Route::Step(a) => {
                    if ok {
                        armed = Some(a);
                        may_kick = false;
                        again = true;
                        continue;
                    }
                },
                Route::PutBack => {},
            }
            return self.give_up(block, &s, taken, armed, code, Ghost(r0), Ghost(b0));
        }
    }
}

} // verus!
