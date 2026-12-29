// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The processor as the backend runs guests on it (`Runner`, hv-virt's `Processor` for SVM): a
//! processor with SVM enabled (`cpu::Cpu`), with what hv's wiring gives its runs. It loads,
//! clears, and checks SVM control blocks (`block::Block`), and drops the translations that the
//! processor caches.
//!
//! `valid` is the entry checks on the VMCB that an entry composes from the block, for the
//! processor's capabilities (`block::entry::spec::valid`, T8). SVM has no current VMCB, and a
//! processor holds nothing of a block between its runs but the block's ASID, which each entry takes
//! again from the processor's pool (`asid::Pool::assign`): hv sets no VMCB clean bit
//! (`ControlBlock::canonical`), so each VMRUN loads the whole VMCB. So loading a block only records
//! where it runs, and clearing it only that it runs nowhere.
//!
//! What hv-virt reads of the processor's capabilities is what the backend offers on it
//! (`offer::spec::offer`): hv runs guests only on the processors whose SVM capabilities are the
//! bootstrap processor's (`caps::Caps::same`), which all offer the same.
//!
//! `cached` is ghost state that tracks the nested roots under which the processor may cache
//! translations, exactly as hv-virt says: none once hv has the processor here (`Runner::new`), then
//! each block's root that an entry adds, until a flush removes what it names. A flush goes through
//! the processor's ASIDs at once (`cpu::Cpu::flush`): it retires those that stand for what it
//! names, so that no VMRUN uses them again before the processor flushes every ASID. `linear` does
//! the same for the VP tags under which it may cache guest-linear translations.
//!
//! Each of an entry's VMRUNs (`Runner::enter_once`; svm-control-blocks.md, "Entry and exit") clears
//! GIF before it takes the processor's flush request and the block's ASID, so that the NMI with
//! which another CPU asks for a flush of every ASID waits for that VMRUN's #VMEXIT, and nothing
//! between the two waits on anything or returns: the trampoline sets GIF again on every path. It
//! puts the block back as it was before the VMRUN where the run left nothing to keep.

use core::sync::atomic::AtomicU32;
#[cfg(verus_only)]
use hv_hwspec::linear;
#[cfg(verus_only)]
use hv_hwspec::regs::Reg as HwReg;
use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_only)]
use hv_hwspec::svm::caps::spec_ctrl_virt;
#[cfg(verus_only)]
use hv_hwspec::svm::exit::save_defined;
use hv_hwspec::svm::exit::{VMEXIT_EXCP0, VMEXIT_INVALID, VMEXIT_SHUTDOWN};
use hv_intrinsics::svm::{Entry, Kick, Switch};
#[cfg(verus_only)]
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::block::spec::{IA32_XSS, Placement};
use hv_virt::caps as virt;
use hv_virt::exit::{Exit, ExitInfo, GivenUp};
#[cfg(verus_only)]
use hv_virt::flush::spec::{flushed, linear_flushed};
use hv_virt::flush::{Flush, Loan, Refreshed};
#[cfg(verus_only)]
use hv_virt::guest::Reg;
#[cfg(verus_only)]
use hv_virt::guest::spec::Guest;
#[cfg(verus_only)]
use hv_virt::guest::spec::GuestState;
use hv_virt::held::Held;
#[cfg(verus_only)]
use hv_virt::held::keeps;
use hv_virt::processor::Processor;
use vstd::prelude::*;

use crate::asid::Assigned;
#[cfg(verus_only)]
use crate::asid::{Pool, Slot};
use crate::bits::bit;
use crate::block::Block;
#[cfg(verus_only)]
use crate::block::DEBUGCTL_BTF;
#[cfg(verus_only)]
use crate::block::entry::spec::{accepts, apic_unvirtualized, controls_ok, entered, valid};
#[cfg(verus_only)]
use crate::block::events::spec::injected_rip;
#[cfg(verus_keep_ghost)]
use crate::block::exit::Broke;
use crate::block::exit::End;
#[cfg(verus_only)]
use crate::block::exit::spec::found;
#[cfg(verus_only)]
use crate::block::exit::{Route, Routed};
#[cfg(verus_only)]
use crate::block::run::proofs::{
    lemma_entered_from, lemma_interrupts_exit, lemma_prepared, lemma_same_of, lemma_switched,
};
#[cfg(verus_only)]
use crate::block::run::regs::proofs::lemma_settles_but;
#[cfg(verus_only)]
use crate::block::run::regs::{self, handed, settles};
#[cfg(verus_only)]
use crate::block::run::spec::{
    adjusted_kept, formed, holds, interrupts_exit, intr_exits, owned_kept, same, switched,
};
use crate::block::run::{Prepared, Snapshot};
#[cfg(verus_only)]
use crate::block::run_msrs::spec::debugctl_taken;
use crate::caps::Caps;
use crate::cpu::{Cpu, Mitigations, Paging, Permit, Vmrun};
#[cfg(verus_only)]
use crate::cpu::{On, Run, Setting};
#[cfg(verus_only)]
use crate::fetch;
use crate::fetch::Port;
use crate::step::{self, Armed};
#[cfg(verus_only)]
use chain::{At, Chain};
use refused::Refused;

#[cfg(verus_keep_ghost)]
pub mod chain;
mod enter;
#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod refused;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A processor with SVM enabled, as the backend runs guests on it: the processor, hv's wiring for
/// its runs, the block that hv loaded last, the nested roots under which the processor may cache
/// translations, and what its VMRUNs take of hv (`Cpu::vmrun_guest`).
pub struct Runner<H> {
    pub(crate) cpu: Cpu,
    /// What hv's wiring gives the processor's runs, which hv may change between them.
    pub wiring: H,
    /// The physical address of the VMCB of the block that hv loaded last, until hv clears it.
    pub(crate) current: Option<u64>,
    /// The nested roots under which the processor may cache translations (`Processor::cached`).
    pub(crate) tags: Ghost<Set<u64>>,
    /// The VP tags under which the processor may cache guest-linear translations
    /// (`Processor::linear`).
    pub(crate) vp_tags: Ghost<Set<u64>>,
    /// The processor's last entry stepped its guest over an IRET (`Processor::iret_ran`).
    pub(crate) iret: Ghost<bool>,
    /// The machine check's exit that the processor's last entry gave up (`Processor::given_up`).
    pub(crate) given_up: Option<GivenUp>,
    /// The processor's gate, if it has one: its entries enter a guest only while it holds 0.
    pub(crate) gate: Option<&'static AtomicU32>,
    /// The processor's kick of itself for an NMI window, if hv gives one.
    pub(crate) kick: Option<Kick<'static>>,
    /// The processor's paging features, through which a guest's instruction fetch translates.
    pub(crate) paging: Paging,
}

impl<H: Port> Runner<H> {
    /// The processor by now, with what it fetches through hv's wiring (`fetch::spec::fetches`).
    pub open(crate) spec fn at(&self) -> At {
        At {
            on: self.on(),
            fetches: fetch::spec::fetches::<H>(self.spec_paging(), self.id()),
            runs: self.spec_runs().len(),
        }
    }
}

/// What hv's wiring does around the entries that `Processor::enter` makes again by itself, after an
/// exit that it took without returning to hv: before each of them, the work that hv must do before
/// the guest runs again, such as its TLB shootdown's for the partition, and whether the guest may
/// run again (`reenter`). Where it may not, `enter` returns as hv's NMI (`Exit::Nmi`, reason 0).
/// And where the run ends unsupported after an exit that its pipeline took, what it knows of the
/// exit (`refused`).
pub trait Reentry {
    /// Before a VMRUN that the run makes again by itself, of a block with the nested root that the
    /// run entered with: the processor's check that what it caches under that root is current, which
    /// that VMRUN uses up, or none where the guest may not run again. The check borrows the CPU's
    /// slot (hv-virt's `CheckSlot`) until then, by `loan`, which the run has of its caller's check,
    /// as are the root and the CPU.
    fn reenter<'b>(&mut self, loan: &'b mut Loan<'_>) -> (check: Option<Tracked<Refreshed<'b>>>)
        ensures
            final(loan).root() == old(loan).root(),
            final(loan).cpu() == old(loan).cpu(),
            check matches Some(c) ==> c@.root() == old(loan).root() && c@.cpu() == old(loan).cpu(),
    ;

    /// Hears of an exit with which the run ends unsupported, `r`: one that it gives up on, right
    /// before it puts the block back, which leaves hv's glue nothing of the exit to read, or one that
    /// its pipeline reports as unsupported.
    fn refused(&self, r: &Refused);
}

/// How one of an entry's VMRUNs ended (`Runner::enter_once`).
pub enum Ran {
    /// The gate held the entry back, so nothing ran, and the block is as it was before.
    Gated,
    /// The guest ran until an exit that defines the save area, which the block holds in hv's
    /// forms (`Block::settle`).
    Exited,
    /// The run left nothing to keep, and the block is as it was before but for its ASID, which it
    /// gave up (`Block::give_up_asid`): its exit is a triple fault for a shutdown, and unsupported
    /// for a VMRUN that its checks refused, or for a run that broke the bound on the VP's
    /// IA32_SPEC_CTRL or a bit of CR0 or CR4 that hv owns.
    Broken(Exit),
}

impl<H> Runner<H> {
    /// `Processor::cpu`: hv's index of the processor.
    pub open(crate) spec fn id(&self) -> nat {
        self.cpu.id()
    }

    /// `Processor::caps`: what the backend offers on the processor.
    pub open(crate) spec fn spec_offer(&self) -> virt::Caps {
        crate::offer::spec::offer(self.cpu.spec_caps()@, self.cpu.spec_caps().spec_native())
    }

    /// `Processor::entry_caps`: the processor's SVM capabilities, which every processor that runs
    /// guests shares with the bootstrap processor.
    pub open(crate) spec fn spec_entry_caps(&self) -> SvmCaps {
        self.cpu.spec_caps()@
    }

    /// The processor, as far as its guests' runs depend on it (`Cpu::on`).
    pub open(crate) spec fn on(&self) -> On {
        self.cpu.on()
    }

    /// `Processor::current`.
    pub open(crate) spec fn spec_current(&self) -> Option<u64> {
        self.current
    }

    /// `Processor::cached`.
    pub open(crate) spec fn spec_cached(&self) -> Set<u64> {
        self.tags@
    }

    /// `Processor::linear`.
    pub open(crate) spec fn spec_linear(&self) -> Set<u64> {
        self.vp_tags@
    }

    /// `Processor::gave_up_on`.
    pub open(crate) spec fn spec_gave_up_on(&self) -> Option<GivenUp> {
        self.given_up
    }

    /// `Processor::iret_ran`.
    pub open(crate) spec fn spec_iret(&self) -> bool {
        self.iret@
    }

    /// The runs of guests that the processor has made (`Cpu::spec_runs`).
    pub open(crate) spec fn spec_runs(&self) -> Seq<Run> {
        self.cpu.spec_runs()
    }

    /// The processor's SVM capabilities (`Cpu::spec_caps`).
    pub open(crate) spec fn spec_caps(&self) -> Caps {
        self.cpu.spec_caps()
    }

    /// The processor's guest ASIDs (`Cpu::spec_asids`).
    pub open(crate) spec fn spec_asids(&self) -> Pool {
        self.cpu.spec_asids()
    }

    /// The physical address of the processor's host save area (`Cpu::spec_hsave`).
    pub open(crate) spec fn spec_hsave(&self) -> u64 {
        self.cpu.spec_hsave()
    }

    /// The mitigations around the processor's guest runs, and how often hv has set them
    /// (`Cpu::spec_mitigations`).
    pub open(crate) spec fn spec_mitigations(&self) -> Setting {
        self.cpu.spec_mitigations()
    }

    /// The processor's paging features (`Paging::spec_features`).
    pub open(crate) spec fn spec_paging(&self) -> linear::Features {
        self.paging.spec_features()
    }

    /// `Processor::valid`: the entry checks on `block` for the processor's capabilities. A
    /// processor's capabilities are always ones that discovery accepts (`spec::usable`), so the
    /// rest are ghost values that are no processor's, for which it holds, as do `controls_ok` and
    /// `accepts` (`proofs::lemma_valid_splits`).
    pub open(crate) spec fn spec_valid(&self, block: &Block) -> bool {
        let caps = self.spec_entry_caps();
        spec::usable(caps) ==> valid(caps, *block)
    }

    /// `Processor::controls_ok`: the entry checks on `block`'s controls for the processor's
    /// capabilities. Like `spec_valid`, it reads them only of capabilities that discovery accepts.
    pub open(crate) spec fn spec_controls_ok(&self, block: &Block) -> bool {
        let caps = self.spec_entry_caps();
        spec::usable(caps) ==> controls_ok(caps, *block)
    }

    /// `Processor::apic_unvirtualized`: the VMCB that `block` enters with here leaves every APIC
    /// feature off (`block::entry::spec::apic_unvirtualized`), as every entry composes it
    /// (`block::entry::proofs::lemma_apic_unvirtualized`).
    pub open(crate) spec fn spec_apic_unvirtualized(&self, block: &Block) -> bool {
        apic_unvirtualized(entered(self.spec_entry_caps(), *block))
    }

    /// Processor `cpu`, with hv's wiring `wiring`, and no block loaded, whose runs return to hv's
    /// state in its host VMCB (`Cpu::save_host`), enter a guest only while its gate `gate` holds 0,
    /// if it has one, and kick it with `kick` for an NMI window, if hv gives one
    /// (`Cpu::vmrun_guest`). Its next VMRUN flushes every ASID (`Pool::flushed`), so that it caches
    /// nothing yet under any nested root, as hv-virt sees it.
    ///
    /// # Safety
    ///
    /// The processor that runs this is `cpu`, and hv makes its runs through the result alone, with
    /// RFLAGS.IF clear. Its host VMCB holds hv's state as `Cpu::save_host` stored it on the
    /// processor, and nothing else writes it. IA32_DEBUGCTL holds 0, which nothing in hv changes.
    /// hv's work for the processor that must come before its next entry sets `gate`. With `kick`,
    /// the local APIC is in x2APIC mode, `kick.apic_id` is its x2APIC ID, and `kick.flag` is the
    /// processor's kick flag.
    ///
    /// Where the processor has IA32_SPEC_CTRL but doesn't move a guest's value itself
    /// (GuestSpecCtrl, CPUID Fn8000_000A_EDX[20]), hv runs a guest through the result only while
    /// the processor's mitigations switch the MSR (`Mitigations::spec_ctrl` holds hv's value,
    /// `cpu::Cpu::set_mitigations`): otherwise a guest's native writes of it would stay in hv and
    /// reach the next guest, as hv-vp's `SpecCtrl::fits` says.
    pub unsafe fn new(
        cpu: Cpu,
        wiring: H,
        gate: Option<&'static AtomicU32>,
        kick: Option<Kick<'static>>,
    ) -> (r: Runner<H>)
        ensures
            r.id() == cpu.spec_asids().spec_cpu(),
            r.spec_entry_caps() == cpu.spec_caps()@,
            r.spec_current() is None,
            r.spec_cached() == Set::<u64>::empty(),
            r.spec_linear() == Set::<u64>::empty(),
            r.spec_asids().flushed(Flush::All),
            r.spec_caps() == cpu.spec_caps(),
            r.spec_hsave() == cpu.spec_hsave(),
            r.spec_mitigations() == cpu.spec_mitigations(),
            r.spec_runs() == cpu.spec_runs(),
    {
        let mut cpu = cpu;
        cpu.flush(Flush::All);
        let paging = Paging::read();
        Runner {
            cpu,
            wiring,
            current: None,
            tags: Ghost(Set::empty()),
            vp_tags: Ghost(Set::empty()),
            iret: Ghost(false),
            given_up: None,
            gate,
            kick,
            paging,
        }
    }

    /// Gives the processor back, once no block is current on it, with the capabilities, index,
    /// host save area, and mitigations that the runner holds: a runner that hv builds for a while
    /// gives back the processor that a later one takes (`new`), whose first VMRUN flushes every
    /// ASID again, so no translation cached under one runner serves the other.
    pub fn into_cpu(self) -> (cpu: Cpu)
        requires
            self.spec_current() is None,
        ensures
            cpu.spec_caps() == self.spec_caps(),
            cpu.spec_asids().spec_cpu() == self.id(),
            cpu.spec_hsave() == self.spec_hsave(),
            cpu.spec_mitigations() == self.spec_mitigations(),
            cpu.spec_runs() == self.spec_runs(),
    {
        self.cpu
    }

    /// `Processor::capabilities`.
    pub fn offer(&self) -> (caps: virt::Caps)
        ensures
            caps == self.spec_offer(),
    {
        self.cpu.caps().offer()
    }

    /// The processor's SVM capabilities (`Cpu::caps`), from which hv's glue picks the bits of the
    /// blocks that run on it (`block::GuestBits`).
    pub fn svm_caps(&self) -> (caps: &Caps)
        ensures
            caps@ == self.spec_entry_caps(),
    {
        self.cpu.caps()
    }

    /// Makes `m` the mitigations around the processor's guest runs (`Cpu::set_mitigations`), as
    /// hv's glue picks them for the processor before its first guest entry. What hv-virt reads of
    /// the processor doesn't change.
    ///
    /// # Safety
    ///
    /// As for `Cpu::set_mitigations`.
    pub unsafe fn set_mitigations(&mut self, m: Mitigations)
        ensures
            final(self).id() == old(self).id(),
            final(self).spec_offer() == old(self).spec_offer(),
            final(self).spec_entry_caps() == old(self).spec_entry_caps(),
            final(self).spec_current() == old(self).spec_current(),
            final(self).spec_cached() == old(self).spec_cached(),
            final(self).spec_linear() == old(self).spec_linear(),
            final(self).spec_caps() == old(self).spec_caps(),
            final(self).spec_hsave() == old(self).spec_hsave(),
            final(self).spec_mitigations() == (Setting {
                mitigations: m,
                times: old(self).spec_mitigations().times + 1,
            }),
            final(self).spec_runs() == old(self).spec_runs(),
            forall|b: Block| #[trigger] final(self).spec_valid(&b) == old(self).spec_valid(&b),
            forall|b: Block| #[trigger]
                final(self).spec_controls_ok(&b) == old(self).spec_controls_ok(&b),
    {
        // SAFETY: as the caller guarantees.
        unsafe { self.cpu.set_mitigations(m) };
    }

    /// `Processor::check`: the entry checks on `block` for the processor's capabilities.
    pub fn passes(&self, block: &Block) -> (ok: bool)
        ensures
            ok == self.spec_valid(block),
    {
        block.check(self.cpu.caps().svm())
    }

    /// `Processor::load`: makes `block` the processor's current block, recording that it runs
    /// here.
    pub fn place(&mut self, block: &mut Block)
        ensures
            final(self).id() == old(self).id(),
            final(self).spec_offer() == old(self).spec_offer(),
            final(self).spec_entry_caps() == old(self).spec_entry_caps(),
            final(self).spec_cached() == old(self).spec_cached(),
            final(self).spec_linear() == old(self).spec_linear(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_runs() == old(self).spec_runs(),
            final(self).spec_current() == Some(old(block).placement().id),
            final(block).guest() == old(block).guest(),
            final(block).placement() == (Placement {
                cpu: Some(old(self).id()),
                ..old(block).placement()
            }),
            final(self).spec_valid(final(block)) == old(self).spec_valid(old(block)),
            final(self).spec_controls_ok(final(block)) == old(self).spec_controls_ok(old(block)),
            final(block).canonical() == old(block).canonical(),
            forall|c: virt::Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            forall|b: Block| #[trigger] final(self).spec_valid(&b) == old(self).spec_valid(&b),
            forall|b: Block| #[trigger]
                final(self).spec_controls_ok(&b) == old(self).spec_controls_ok(&b),
    {
        block.place(Some(self.cpu.index()));
        self.current = Some(block.pa());
    }

    /// `Processor::clear`: records that `block` runs nowhere, so that another processor can load
    /// it, and that it isn't current here any more.
    pub fn release(&mut self, block: &mut Block)
        ensures
            final(self).id() == old(self).id(),
            final(self).spec_offer() == old(self).spec_offer(),
            final(self).spec_entry_caps() == old(self).spec_entry_caps(),
            final(self).spec_cached() == old(self).spec_cached(),
            final(self).spec_linear() == old(self).spec_linear(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_runs() == old(self).spec_runs(),
            final(self).spec_current() == if old(self).spec_current() == Some(
                old(block).placement().id,
            ) {
                None
            } else {
                old(self).spec_current()
            },
            final(block).guest() == old(block).guest(),
            final(block).placement() == (Placement {
                cpu: None,
                launched: false,
                ..old(block).placement()
            }),
            final(self).spec_valid(final(block)) == old(self).spec_valid(old(block)),
            final(self).spec_controls_ok(final(block)) == old(self).spec_controls_ok(old(block)),
            final(block).canonical() == old(block).canonical(),
            forall|c: virt::Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            forall|b: Block| #[trigger] final(self).spec_valid(&b) == old(self).spec_valid(&b),
            forall|b: Block| #[trigger]
                final(self).spec_controls_ok(&b) == old(self).spec_controls_ok(&b),
    {
        let pa = block.pa();
        block.place(None);
        if self.current == Some(pa) {
            self.current = None;
        }
    }

    /// `Processor::flush`: retires the processor's ASIDs that stand for what `f` names, at once
    /// (`cpu::Cpu::flush`). It ensures that too (`Pool::flushed`), so that the record of what the
    /// processor caches drops no tag without them.
    pub fn retire(&mut self, f: Flush)
        ensures
            final(self).id() == old(self).id(),
            final(self).spec_offer() == old(self).spec_offer(),
            final(self).spec_entry_caps() == old(self).spec_entry_caps(),
            final(self).spec_current() == old(self).spec_current(),
            final(self).spec_cached() == flushed(old(self).spec_cached(), f),
            final(self).spec_linear() == linear_flushed(old(self).spec_linear(), f),
            final(self).spec_asids().flushed(f),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_runs() == old(self).spec_runs(),
            forall|b: Block| #[trigger] final(self).spec_valid(&b) == old(self).spec_valid(&b),
            forall|b: Block| #[trigger]
                final(self).spec_controls_ok(&b) == old(self).spec_controls_ok(&b),
    {
        self.cpu.flush(f);
        self.tags = Ghost(flushed(self.tags@, f));
        self.vp_tags = Ghost(linear_flushed(self.vp_tags@, f));
    }

    /// What the trampoline does around a run of `block`, with step `armed` (`switched`): what the
    /// processor's mitigations ask (`Cpu::switch`), with the VP's own values
    /// (`Block::prepare_switch`).
    fn switch_for(&self, block: &Block, armed: bool) -> (s: Switch)
        requires
            valid(self.cpu.spec_caps()@, *block),
        ensures
            s == switched(self.cpu, *block, armed),
            s.guest_debugctl & !DEBUGCTL_BTF == 0,
            armed ==> !s.debugctl,
    {
        let mut switch = self.cpu.switch(block.child(), block.spec_ctrl());
        block.prepare_switch(self.cpu.caps().svm(), armed, &mut switch);
        proof {
            reveal(switched);
        }
        switch
    }

    /// Steps 1 and 2 of `enter_once`, on the processor, after check `check`. It returns the block's
    /// ASID, and the VMRUN's permit, which has the check and keeps the ASID. It returns with GIF
    /// clear, so its caller goes on to the VMRUN on every path, too, without waiting on anything
    /// (`Cpu::hold_events`). The entry checks still pass for the block, whose IA32_SPEC_CTRL is now
    /// where the processor keeps it, and the ASID stands for the block's nested root and VP tag in
    /// the processor's pool. Its contract says of both only what composing the entry reads, so that
    /// `prepare_entry`'s proof carries the composed VMCB's terms alone.
    fn begin_entry<'a>(&mut self, block: &mut Block, Tracked(check): Tracked<Refreshed<'a>>) -> (r:
        (Assigned, Tracked<Permit<'a>>))
        requires
            old(self).spec_valid(old(block)),
            old(block).canonical(),
            check.cpu() == old(self).id(),
        ensures
            old(block).flush_due() || old(block).asid_given_up() ==> r.1@.fresh(),
            r.1@.fresh() || old(block).spec_tag().of(old(self).cpu.spec_asids().spec_cpu(), r.0),
            final(block).spec_tag().of(final(self).cpu.spec_asids().spec_cpu(), r.0),
            final(self).id() == old(self).id(),
            final(self).spec_offer() == old(self).spec_offer(),
            final(self).spec_entry_caps() == old(self).spec_entry_caps(),
            final(self).spec_current() == old(self).spec_current(),
            final(self).spec_cached() == old(self).spec_cached(),
            final(self).spec_linear() == old(self).spec_linear(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_paging() == old(self).spec_paging(),
            final(self).cpu.spec_runs() == old(self).cpu.spec_runs(),
            forall|b: Block| #[trigger] final(self).spec_valid(&b) == old(self).spec_valid(&b),
            forall|b: Block| #[trigger]
                final(self).spec_controls_ok(&b) == old(self).spec_controls_ok(&b),
            final(self).kick == old(self).kick,
            final(self).spec_iret() == old(self).spec_iret(),
            final(block).guest() == old(block).guest(),
            final(block).placement() == old(block).placement(),
            final(block).canonical() == old(block).canonical(),
            forall|c: virt::Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            final(block).spec_iret_step() == old(block).spec_iret_step(),
            final(block).spec_routed() == old(block).spec_routed(),
            final(block).spec_ctrl_view() == old(block).spec_ctrl_view(),
            final(block).virtualizes_spec_ctrl() == spec_ctrl_virt(final(self).cpu.spec_caps()@),
            valid(final(self).cpu.spec_caps()@, *final(block)),
            r.1@.check() == check,
            r.1@.cpu() == final(self).cpu.spec_asids().spec_cpu(),
            r.1@.given() == Some(r.0),
            1 <= r.0.asid < final(self).cpu.spec_asids().spec_next(),
            r.0.asid < final(self).cpu.spec_caps()@.nasid,
            final(self).cpu.spec_asids().slot(r.0.asid) == (Slot {
                root: old(block).guest().nested_root,
                vp: old(block).guest().vp_tag,
                retired: false,
            }),
            r.0.tlb_control == final(self).cpu.spec_asids().spec_tlb_control(),
            r.0.generation == final(self).cpu.spec_asids().spec_generation(),
    {
        block.adopt_spec_ctrl(bit(self.cpu.caps().svm().features as u64, 20));
        // SAFETY: the processor has SVM enabled (`cpu::enable`), and every path from here reaches
        // the trampoline's VMRUN without waiting on anything: only the run path's own steps come
        // before it.
        let Tracked(mut permit) = unsafe { self.cpu.hold_events(Tracked(check)) };
        self.cpu.take_flush_request(Tracked(&mut permit));
        let a = block.assign_asid(&mut self.cpu, Tracked(&mut permit));
        (a, Tracked(permit))
    }

    /// Steps 1 to 3 of `enter_once`, up to its VMRUN, with step `armed` and with a kick for an NMI
    /// window where `kicked`, after check `check`. It returns the block's ASID, the snapshot, the
    /// block that it holds, the trampoline's switch, whether the switch takes IA32_DEBUGCTL, and the
    /// VMRUN as prepared (`Prepared::of`), which is all that the VMRUN asks, given a block whose
    /// guest intercepts NMIs, and physical interrupts too if it's a child's
    /// (`spec::interrupts_exit`). Its contract says only what the rest of `enter_once` reads of the
    /// entry, so that `enter_once`'s proof doesn't carry the composed VMCB's terms, which made its
    /// query costly.
    #[allow(clippy::type_complexity, reason = "what the rest of the entry reads of these steps")]
    fn prepare_entry<'a>(
        &mut self,
        block: &mut Block,
        armed: bool,
        kicked: bool,
        Tracked(check): Tracked<Refreshed<'a>>,
    ) -> (r: (Assigned, Snapshot, Ghost<Block>, Switch, bool, Tracked<Prepared<'a>>))
        requires
            old(self).spec_valid(old(block)),
            check.root() == old(block).guest().nested_root,
            old(block).canonical(),
            check.cpu() == old(self).id(),
            interrupts_exit(*old(block)),
        ensures
            old(block).flush_due() || old(block).asid_given_up() ==> r.5@.permit.fresh(),
            r.5@.permit.fresh() || old(block).spec_tag().of(
                old(self).cpu.spec_asids().spec_cpu(),
                r.0,
            ),
            final(block).spec_tag().of(final(self).cpu.spec_asids().spec_cpu(), r.0),
            final(self).id() == old(self).id(),
            final(self).spec_offer() == old(self).spec_offer(),
            final(self).spec_entry_caps() == old(self).spec_entry_caps(),
            final(self).spec_current() == old(self).spec_current(),
            final(self).spec_cached() == old(self).spec_cached(),
            final(self).spec_linear() == old(self).spec_linear(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_paging() == old(self).spec_paging(),
            final(self).spec_runs() == old(self).spec_runs(),
            forall|b: Block| #[trigger] final(self).spec_valid(&b) == old(self).spec_valid(&b),
            forall|b: Block| #[trigger]
                final(self).spec_controls_ok(&b) == old(self).spec_controls_ok(&b),
            final(self).kick == old(self).kick,
            final(self).spec_iret() == old(self).spec_iret(),
            r.2@.guest() == old(block).guest(),
            r.2@.placement() == old(block).placement(),
            old(block).canonical() ==> r.2@.canonical(),
            forall|c: virt::Caps| #[trigger] r.2@.filter_ok(c) == old(block).filter_ok(c),
            final(self).spec_valid(&r.2@),
            r.2@.spec_iret_step() == old(block).spec_iret_step(),
            holds(r.1, r.2@),
            // The VMRUN enters past a software event's instruction, and the block keeps where RIP
            // goes back to if the exit cuts the delivery short.
            final(block).guest() == r.2@.guest().with_reg(Reg::Rip, injected_rip(r.2@.guest())),
            final(block).entry_rip() == injected_rip(r.2@.guest()),
            final(block).rewind_rip() == r.2@.guest().reg(Reg::Rip),
            final(block).placement() == r.2@.placement(),
            r.2@.canonical() ==> final(block).canonical(),
            forall|c: virt::Caps| #[trigger] final(block).filter_ok(c) == r.2@.filter_ok(c),
            final(block).page().reserved_6e8 == r.2@.page().reserved_6e8,
            final(block).spec_iret_step() == r.2@.spec_iret_step(),
            r.2@.spec_routed() == old(block).spec_routed(),
            final(block).spec_routed() == old(block).spec_routed(),
            r.2@.spec_ctrl_view() == old(block).spec_ctrl_view(),
            final(block).spec_ctrl_view() == old(block).spec_ctrl_view(),
            r.4 == r.3.debugctl,
            armed ==> !r.4,
            r.5@.of(final(self).cpu, *final(block), r.3),
            r.5@.taken == r.2@ && r.5@.armed == armed,
            r.5@.permit.given() == Some(r.0),
            r.5@.permit.cpu() == final(self).cpu.spec_asids().spec_cpu(),
    {
        let (a, Tracked(permit)) = self.begin_entry(block, Tracked(check));
        let invlpgb = self.cpu.caps().invlpgb();
        let caps = self.cpu.caps().svm();
        let ghost before = *block;
        block.compose(caps, invlpgb, step::vectors(armed), a.asid, a.tlb_control);
        let snapshot = block.snapshot();
        let ghost taken = *block;
        let switch = self.switch_for(block, armed);
        // `vmrun_guest` says nothing of the switch's flags after the run, so the exit takes back
        // IA32_DEBUGCTL only where this run switched it (`Block::conclude_switch`).
        let debugctl = switch.debugctl;
        block.advance_for_injection(caps);
        block.note_entry(kicked);
        let tracked prepared = Prepared { permit, taken, armed };
        proof {
            reveal(interrupts_exit);
            lemma_switched(self.cpu, taken, *block, armed);
            lemma_prepared(prepared, self.cpu, a, before, *block, switch);
        }
        (a, snapshot, Ghost(taken), switch, debugctl, Tracked(prepared))
    }

    /// Enters `block`'s guest once, as each of `Processor::enter`'s VMRUNs does, with step `armed`
    /// over its first instruction, if any, and kicking the processor itself for an NMI window if
    /// `kick` and hv gave it a kick:
    /// 1. moves the VP's IA32_SPEC_CTRL to where the processor keeps it (`Block::adopt_spec_ctrl`);
    /// 2. clears GIF, then takes the processor's flush request and the block's ASID;
    /// 3. composes the entry, with the step's intercepts and INVLPGB's, takes the snapshot, fills
    ///    the trampoline's switch, and keeps whether it switches IA32_DEBUGCTL, advances RIP past a
    ///    software injection's instruction, and records the entry;
    /// 4. runs the guest (`Block::run`), and reports the VMRUN to the processor's ASIDs if it ran
    ///    past VMRUN's checks;
    /// 5. puts the snapshot back after a gated entry, and ends any other run (`conclude_run`).
    ///
    /// It returns the snapshot from before the VMRUN, which the run path puts back where the exit's
    /// routing asks, and the block that it holds: as the caller left it, but for where the VP's
    /// IA32_SPEC_CTRL lives, its ASID, and the entry's words. After an exit, it returns the VMRUN's
    /// own record, too, by which the VMRUN entered that block, with a step's intercepts exactly
    /// where `armed` is one, and `block` holds that VMRUN's exit (`spec::exited_from`). `check` is
    /// the check that comes before the VMRUN, which uses it up.
    pub fn enter_once(
        &mut self,
        block: &mut Block,
        armed: Option<Armed>,
        kick: bool,
        Tracked(check): Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
    ) -> (r: (Ran, Snapshot, Ghost<Block>, Ghost<Vmrun>))
        requires
            old(self).spec_valid(old(block)),
            old(block).guest().intercepts.nmi,
            intr_exits(old(block).placement().child, old(block).guest().intercepts),
            check.root() == old(block).guest().nested_root,
            old(block).canonical(),
            check.cpu() == old(self).id(),
        ensures
            final(self).id() == old(self).id(),
            final(self).spec_offer() == old(self).spec_offer(),
            final(self).spec_entry_caps() == old(self).spec_entry_caps(),
            final(self).spec_current() == old(self).spec_current(),
            final(self).spec_cached() == old(self).spec_cached(),
            final(self).spec_linear() == old(self).spec_linear(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_paging() == old(self).spec_paging(),
            // What the guest found in the processor's registers, and what the block holds of what it
            // left there (T6).
            spec::logged(*old(self), *final(self), old(block).guest(), armed, *final(block), r.0),
            regs::passes(old(self).spec_runs(), final(self).spec_runs(), old(held)@, final(held)@),
            keeps(old(held)@, final(held)@, (old(block).guest().filter.msr)(IA32_XSS, true)),
            final(self).spec_iret() == old(self).spec_iret(),
            r.2@.guest() == old(block).guest(),
            r.2@.placement() == old(block).placement(),
            old(block).canonical() ==> r.2@.canonical(),
            forall|c: virt::Caps| #[trigger] r.2@.filter_ok(c) == old(block).filter_ok(c),
            final(self).spec_valid(&r.2@),
            r.2@.spec_iret_step() == old(block).spec_iret_step(),
            r.2@.spec_routed() == old(block).spec_routed(),
            r.2@.spec_ctrl_view() == old(block).spec_ctrl_view(),
            r.0 is Exited ==> spec::exited_from(
                *final(self),
                r.3@,
                r.2@,
                armed is Some,
                *final(block),
            ),
            !(r.0 is Exited) ==> same(*final(block), r.2@),
            holds(r.1, r.2@),
            r.0 is Exited ==> {
                &&& spec::run_left(r.2@, *final(block))
                &&& final(block).page().reserved_6e8 == r.2@.page().reserved_6e8
                &&& final(block).spec_iret_step() == r.2@.spec_iret_step()
            },
            r.0 is Exited && armed is Some ==> final(block).guest().reg(Reg::DebugCtl) == old(
                block,
            ).guest().reg(Reg::DebugCtl),
            r.0 matches Ran::Broken(e) ==> e is TripleFault || e is Unsupported,
            r.0 is Gated ==> final(block).spec_routed() == (Routed {
                end: End::Held,
                ..old(block).spec_routed()
            }),
            r.0 matches Ran::Broken(e) ==> {
                &&& (final(block).spec_routed().end matches End::Broken(c, why) && spec::broke(
                    c,
                    why,
                ) && (c == VMEXIT_SHUTDOWN ==> e is TripleFault) && (c != VMEXIT_SHUTDOWN ==> e
                    == Exit::Unsupported { reason: c as u32 }))
            },
            r.0 is Broken ==> final(block).asid_given_up(),
            r.0 is Broken ==> final(block).spec_routed() == (Routed {
                end: final(block).spec_routed().end,
                ..old(block).spec_routed()
            }),
    {
        let kicked = kick && self.kick.is_some();
        proof {
            lemma_interrupts_exit(*block);
        }
        let (a, snapshot, Ghost(taken), mut switch, debugctl, prepared) = self.prepare_entry(
            block,
            armed.is_some(),
            kicked,
            Tracked(check),
        );
        let kick = if kicked {
            self.kick.as_ref()
        } else {
            None
        };
        let ghost cpu = self.cpu;
        let ghost (p, at, s) = (prepared@, *block, switch);
        // SAFETY: SVM is on with this processor's host save area (`cpu::enable`), and hv runs with
        // RFLAGS.IF clear. The block's controls keep its guest within what hv gave it, with NMIs
        // intercepted, and physical interrupts too for a child, and no other processor runs it.
        // They intercept SMIs for a child alone (`entry_vectors`), whose port I/O all exits
        // (hv-vp's `lemma_ports_exit`). The host VMCB holds hv's state (`Cpu::save_host`),
        // IA32_DEBUGCTL holds 0, and the kick is this processor's (`Runner::new`). The processor
        // supports what `set_mitigations` turned on. The block's IA32_DEBUGCTL sets no bit but BTF
        // (`prepare_switch`), and its filter's MSRPM intercepts the guest's writes to the MSR
        // whatever its policy decides (`Filter`'s invariant, `filter::spec::guarded`), and its
        // writes of the x2APIC ICR (`filter::spec::icr_exits`), in frames of hv's guests' filters,
        // at the address that the filter has (`Filter::new`). Its nested root, which `check` is
        // for, holds tables that hv keeps for a guest of its own, since only hv's glue makes a
        // check (`Refreshed`): the root's NPT, a child's, or a smoke test's, and it's a child's
        // only where the block is (`Block::new`). Its ASID and TLB_CONTROL are those that the
        // processor's ASIDs gave it once GIF was clear and the flush request taken (`begin_entry`),
        // so unless TLB_CONTROL is 1, the processor caches under the ASID only what walks of that
        // root filled since it last flushed what they reach, as `asid::proofs` proves against
        // hv-hwspec's model of the SVM TLB, given that hv's flushes of the root's mappings reach
        // these ASIDs (`Pool::flush`, and the shootdowns' flush requests).
        let (e, Tracked(ran)) = unsafe {
            block.run(self.gate, &mut switch, kick, &mut self.cpu, prepared, held)
        };
        proof {
            self.cpu.lemma_ran_since(&cpu);
        }
        if let Entry::Gated = e {
            put_back_at(block, &snapshot, Ghost(taken), Ghost(End::Held));
            assert(spec::logged(*old(self), *self, taken.guest(), armed, *block, Ran::Gated)) by {
                reveal(spec::logged);
            }
            proof {
                regs::proofs::lemma_passes_none(self.spec_runs(), old(held)@, held@);
            }
            return (Ran::Gated, snapshot, Ghost(taken), Ghost(arbitrary()));
        }
        let code = block.exit_code();
        let ghost (v, left) = (ran->0, *block);
        proof {
            lemma_entered_from(p, cpu, at, s, *block, v);
        }
        // A VMRUN that its checks refused isn't counted on to have carried out TLB_CONTROL
        // (hv-hwspec's `svm::tlb::vmrun_tlb`), so the processor's ASIDs hear only of one that
        // passed them, and still owe a flush that they owed (`Cpu::exited`).
        self.cpu.exited(a, code, Tracked(ran.tracked_unwrap()));
        let ended = Self::conclude_run(block, code, &switch, debugctl, &snapshot, Ghost(taken));
        proof {
            let t = taken.guest();
            proofs::lemma_once(*old(self), *self, v, t, armed, at, left, s, switch, *block, ended);
            regs::proofs::lemma_passes_once(
                old(self).spec_runs(),
                self.spec_runs(),
                v,
                old(held)@,
                held@,
            );
        }
        (ended, snapshot, Ghost(taken), Ghost(v))
    }

    /// Step 5 of `enter_once` after a run of `block` that wasn't gated, which exited with code
    /// `code`. The run came from block `taken`, which `snapshot` holds, with the trampoline's
    /// switch `switch`, which took IA32_DEBUGCTL if `debugctl`. It puts the snapshot back where the
    /// run left nothing to keep (`Ran`), and then gives up the block's ASID, since the run may have
    /// cached translations, under it, of state that the put-back discards; otherwise it takes back
    /// the VP's IA32_SPEC_CTRL, and, where step 3 switched IA32_DEBUGCTL, the clear of BTF that a
    /// #DB made there, and settles the save area. A step's run switches nothing
    /// (`Block::prepare_switch`), so its exit leaves the VP's IA32_DEBUGCTL as it was. What hv-svm
    /// changes itself around a run stays as the guest left it (`adjusted_kept`), and so does where
    /// RIP goes back to, and the save area has hv's forms (`formed`).
    ///
    /// Its contract says only what `enter_once` ensures of the block, so that `enter_once`'s query
    /// doesn't carry the terms of these steps.
    fn conclude_run(
        block: &mut Block,
        code: u64,
        switch: &Switch,
        debugctl: bool,
        snapshot: &Snapshot,
        Ghost(taken): Ghost<Block>,
    ) -> (r: Ran)
        requires
            code == old(block).page().control.exit_code,
            save_defined(code) ==> old(block).exited(),
            holds(*snapshot, taken),
            old(block).guest() == (Guest {
                regs: old(block).guest().regs,
                syscall: old(block).guest().syscall,
                spec_ctrl: old(block).guest().spec_ctrl,
                ..taken.guest()
            }),
            old(block).placement() == taken.placement(),
            forall|c: virt::Caps| #[trigger] old(block).filter_ok(c) == taken.filter_ok(c),
            old(block).page().reserved_6e8 == taken.page().reserved_6e8,
            old(block).spec_iret_step() == taken.spec_iret_step(),
        ensures
            !(r is Gated),
            r is Exited ==> {
                &&& code != VMEXIT_INVALID
                &&& save_defined(code)
                &&& final(block).page().control.exit_code == code
                &&& final(block).page()@.control == old(block).page()@.control
                &&& final(block).canonical()
                &&& final(block).guest() == (Guest {
                    regs: final(block).guest().regs,
                    syscall: final(block).guest().syscall,
                    spec_ctrl: final(block).guest().spec_ctrl,
                    ..taken.guest()
                })
                &&& settles(handed(*old(block), *switch), final(block).guest())
                &&& adjusted_kept(*old(block), final(block).guest())
                &&& formed(*final(block))
                &&& final(block).entry_rip() == old(block).entry_rip()
                &&& final(block).rewind_rip() == old(block).rewind_rip()
                &&& owned_kept(final(block).guest(), taken.guest())
                &&& final(block).guest().reg(Reg::DebugCtl) == if debugctl {
                    debugctl_taken(*old(block), *switch)
                } else {
                    old(block).guest().reg(Reg::DebugCtl)
                }
                &&& final(block).placement() == taken.placement()
                &&& forall|c: virt::Caps| #[trigger] final(block).filter_ok(c) == taken.filter_ok(c)
                &&& final(block).page().reserved_6e8 == taken.page().reserved_6e8
                &&& final(block).spec_iret_step() == taken.spec_iret_step()
            },
            r matches Ran::Broken(e) ==> {
                &&& e is TripleFault || e is Unsupported
                &&& same(*final(block), taken)
                &&& final(block).asid_given_up()
                &&& final(block).spec_routed() == (Routed {
                    end: final(block).spec_routed().end,
                    ..old(block).spec_routed()
                })
                &&& (final(block).spec_routed().end matches End::Broken(c, why) && c == code
                    && spec::broke(c, why) && (c == VMEXIT_SHUTDOWN ==> e is TripleFault) && (c
                    != VMEXIT_SHUTDOWN ==> e == Exit::Unsupported { reason: c as u32 }))
            },
    {
        // What the run found of a VMRUN that broke (`spec::broke`).
        let ghost mut why = Broke::Code;
        let broken = if code == VMEXIT_SHUTDOWN {
            Some(Exit::TripleFault)
        } else if code == VMEXIT_INVALID {
            Some(Exit::Unsupported { reason: code as u32 })
        } else {
            let ghost exited = *block;
            let ok = block.conclude_switch(switch, debugctl);
            let ghost back = *block;
            if !ok {
                proof {
                    why =
                    Broke::SpecCtrl {
                        taken: crate::block::run_msrs::spec::taken(exited, *switch),
                        bits: exited.spec_ctrl_bits(),
                    };
                }
                Some(Exit::Unsupported { reason: code as u32 })
            } else if !block.settle(snapshot, Ghost(taken)) {
                proof {
                    let (g, h) = (block.guest(), taken.guest());
                    why =
                    Broke::Owned {
                        cr0: g.reg(Reg::Cr0),
                        cr4: g.reg(Reg::Cr4),
                        was_cr0: h.reg(Reg::Cr0),
                        was_cr4: h.reg(Reg::Cr4),
                        cr0_mask: h.cr0_owned.mask,
                        cr4_mask: h.cr4_owned.mask,
                    };
                }
                Some(Exit::Unsupported { reason: code as u32 })
            } else {
                proof {
                    let h = handed(exited, *switch);
                    lemma_settles_but(back.state(), h, block.guest());
                }
                None
            }
        };
        match broken {
            Some(exit) => {
                // The run may have cached translations, under the ASID that it used, of state that
                // the put-back discards, such as a CR3 that the guest loaded: the block's next
                // entry takes a fresh ASID, which holds none of them.
                block.give_up_asid();
                put_back_at(block, snapshot, Ghost(taken), Ghost(End::Broken(code, why)));
                Ran::Broken(exit)
            },
            None => Ran::Exited,
        }
    }
}

/// The machine check's exit that a run gave up which reports `info` (`spec::gave_up_on`): a run
/// reports each exit that it gives up as unsupported, with the exit's code (`spec::gave_up`).
fn gave_up_on(info: &ExitInfo) -> (r: Option<GivenUp>)
    ensures
        r == spec::gave_up_on(*info),
{
    if matches!(info.exit, Exit::Unsupported { .. }) && info.reason == VMEXIT_EXCP0 as u32 + 18 {
        Some(GivenUp::MachineCheck)
    } else {
        None
    }
}

/// Puts back the block as snapshot `s` holds it, `taken`, where the run ended (`Ran`), and
/// records that end, `e` (`exit::End`). The block's ASID suits the guest before (`asid_suits`), and
/// again after it.
fn put_back_at(block: &mut Block, s: &Snapshot, Ghost(taken): Ghost<Block>, Ghost(e): Ghost<End>)
    requires
        holds(*s, taken),
        old(block).placement() == taken.placement(),
        old(block).page().reserved_6e8 == taken.page().reserved_6e8,
        old(block).exited() || old(block).asid_given_up(),
    ensures
        same(*final(block), taken),
        old(block).asid_given_up() ==> final(block).asid_given_up(),
        final(block).spec_routed() == (Routed { end: e, ..old(block).spec_routed() }),
{
    block.set_end(Ghost(e));
    block.put_back(s, Ghost(taken));
    proof {
        lemma_same_of(*block, taken);
    }
}

impl<H: Port + Reentry> Processor for Runner<H> {
    type Block = Block;

    type EntryCaps = SvmCaps;

    open spec fn cpu(&self) -> nat {
        self.id()
    }

    open spec fn caps(&self) -> virt::Caps {
        self.spec_offer()
    }

    open spec fn entry_caps(&self) -> SvmCaps {
        self.spec_entry_caps()
    }

    open spec fn current(&self) -> Option<u64> {
        self.spec_current()
    }

    open spec fn cached(&self) -> Set<u64> {
        self.spec_cached()
    }

    open spec fn linear(&self) -> Set<u64> {
        self.spec_linear()
    }

    type Run = crate::cpu::Run;

    open spec fn runs(&self) -> Seq<Run> {
        self.spec_runs()
    }

    open spec fn found(e: Run, r: HwReg) -> int {
        (e.found)(r)
    }

    open spec fn left(e: Run, r: HwReg) -> int {
        (e.left)(r)
    }

    type On = crate::cpu::On;

    open spec fn runs_on(&self) -> On {
        self.on()
    }

    open spec fn switches_spec_ctrl(on: On) -> bool {
        on.spec_ctrl
    }

    open spec fn exact(on: On, r: HwReg) -> bool {
        regs::covered(on.spec_ctrl, r)
    }

    open spec fn loads(on: On, g: Guest, r: HwReg) -> bool {
        regs::loadable(on.caps, g, r)
    }

    open spec fn goes_on(on: On, e: Run, f: Run) -> bool {
        regs::continues(on, e, f.guest) && regs::finds(on, f, f.guest)
    }

    open spec fn takes(on: On, e: Run, g: Guest) -> bool {
        regs::continues(on, e, g)
    }

    proof fn lemma_exact(on: On, g: Guest, r: HwReg) {
    }

    open spec fn own(&self, cpu: &Self, before: &Block, after: &Block, info: ExitInfo) -> bool {
        &&& spec::ends(*cpu, *self, *before, *after, info.exit, spec::routed_last(*after, info))
        &&& spec::took(*before, *after, info)
    }

    proof fn lemma_own(&self, cpu: &Self, before: &Block, after: &Block, info: ExitInfo) {
        regs::proofs::lemma_own(
            self.on(),
            cpu.spec_runs(),
            self.spec_runs(),
            before.guest(),
            after.guest(),
            info.exit,
            spec::routed_last(*after, info),
        );
    }

    proof fn lemma_held(on: On, g: Guest, h: Guest, r: HwReg) {
    }

    open spec fn passes(&self, cpu: &Self, before: Held, after: Held) -> bool {
        regs::passes(cpu.spec_runs(), self.spec_runs(), before, after)
    }

    proof fn lemma_passes(&self, cpu: &Self, before: Held, after: Held) {
        reveal(regs::passes);
    }

    open spec fn iret_ran(&self) -> bool {
        self.spec_iret()
    }

    /// A machine check's exit that the last run gave up. Never an NMI's: its #VMEXIT leaves the NMI
    /// pending until STGI, which gives it to hv's handler.
    open spec fn gave_up_on(&self) -> Option<GivenUp> {
        self.spec_gave_up_on()
    }

    fn given_up(&self) -> Option<GivenUp> {
        self.given_up
    }

    open spec fn valid(&self, block: &Block) -> bool {
        self.spec_valid(block)
    }

    /// As the run took the exit (`spec::took`), with a machine check's exit that it gave up kept
    /// (`spec::gave_up_on`): the exit that it reports then has the machine check's exit code.
    open spec fn took(&self, before: &Block, after: &Block, info: ExitInfo) -> bool {
        &&& spec::took(*before, *after, info)
        &&& self.spec_gave_up_on() == spec::gave_up_on(info)
    }

    /// The run's own reasons (`spec::gave_up`), or the exit that the run routed last, which
    /// `exits::decode` or the instruction at RIP gave as unsupported (`found`).
    open spec fn gave_up(&self, before: &Block, after: &Block, info: ExitInfo) -> bool {
        let t = after.spec_routed();
        ||| spec::gave_up(*after, info)
        ||| t.route == Route::Report(info) && t.end is Routed && found(t, info)
    }

    /// The entry checks on the guest state (`block::entry::spec::accepts`), which, like
    /// `spec_valid`, it reads only of capabilities that discovery accepts (`spec::usable`).
    open spec fn accepts(caps: SvmCaps, s: GuestState) -> bool {
        spec::usable(caps) ==> crate::block::entry::spec::accepts(caps, s)
    }

    /// VMRUN's checks read CR3's bits 63:32 outside long mode, conservatively (hv-hwspec's
    /// `svm::vmrun::cr3_ok`, #2563).
    open spec fn cr3_narrow() -> bool {
        true
    }

    proof fn lemma_cr0_switch(&self, s: GuestState, t: GuestState) {
        if spec::usable(self.spec_entry_caps()) {
            crate::block::entry::proofs::lemma_cr0_switch(self.spec_entry_caps(), s, t);
        }
    }

    open spec fn controls_ok(&self, block: &Block) -> bool {
        self.spec_controls_ok(block)
    }

    open spec fn apic_unvirtualized(&self, block: &Block) -> bool {
        self.spec_apic_unvirtualized(block)
    }

    proof fn lemma_valid_splits(&self, block: &Block) {
        proofs::lemma_valid_splits(self, *block);
    }

    proof fn lemma_controls_ok(&self, block: &Block) {
        proofs::lemma_controls_ok(self, *block);
    }

    proof fn lemma_apic_unvirtualized(&self, block: &Block) {
        crate::block::entry::proofs::lemma_apic_unvirtualized(self.spec_entry_caps(), *block);
    }

    fn capabilities(&self) -> (caps: virt::Caps) {
        self.offer()
    }

    fn spec_ctrl_switched(&self) -> (b: bool) {
        self.cpu.mitigations().spec_ctrl.is_some()
    }

    fn check(&self, block: &Block) -> (ok: bool) {
        self.passes(block)
    }

    fn load(&mut self, block: &mut Block)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
    {
        self.place(block)
    }

    fn clear(&mut self, block: &mut Block)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
    {
        self.release(block)
    }

    /// Runs the guest through as many VMRUNs as it takes (`enter::Runner::run`). The processor may
    /// cache translations under the block's nested root and VP tag from the first of them on. The
    /// block keeps hv-spec's report of the exit in VMX's form: for an exit that the run routed,
    /// the IDT-vectoring information that EXITINTINFO gives (`block::events::spec::exit_vectoring`),
    /// and the exit's instruction length, and for any other, the run's own (`ExitInfo::report`).
    ///
    /// In each VMRUN, the guest runs on its own registers (T6): the first finds what's due to the
    /// guest by the block's view, each later one what the one before it left, and what the last one
    /// left is due next, but for what hv-svm changes in between (`spec::ends`). What it changes
    /// there, RIP, RFLAGS, DR6, and IA32_DEBUGCTL included, is exactly what each exit asks for
    /// (`Chain::closes`).
    fn enter(
        &mut self,
        block: &mut Block,
        check: Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
    ) -> (info: ExitInfo)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            spec::ends(
                *old(self),
                *final(self),
                *old(block),
                *final(block),
                info.exit,
                spec::routed_last(*final(block), info),
            ),
            Chain::of(*old(self), *final(self), *old(block)).closes(
                final(block).guest(),
                info,
                final(block).spec_routed().end,
                spec::routed_last(*final(block), info),
            ),
    {
        self.tags = Ghost(self.tags@.insert(block.guest().nested_root));
        self.vp_tags = Ghost(self.vp_tags@.insert(block.guest().vp_tag));
        proof {
            reveal(intr_exits);
        }
        let info = self.run(block, check, held);
        self.given_up = gave_up_on(&info);
        info
    }

    fn flush(&mut self, f: Flush)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_asids().flushed(f),
    {
        self.retire(f)
    }
}

} // verus!
