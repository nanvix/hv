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
//! names, so that no VMRUN uses them again before the processor flushes every ASID.

#[cfg(verus_only)]
use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_only)]
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::block::spec::Placement;
use hv_virt::caps as virt;
use hv_virt::flush::Flush;
#[cfg(verus_only)]
use hv_virt::flush::spec::flushed;
use vstd::prelude::*;

use crate::block::Block;
#[cfg(verus_only)]
use crate::block::entry::spec::{accepts, controls_ok, valid};
use crate::cpu::Cpu;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A processor with SVM enabled, as the backend runs guests on it: the processor, hv's wiring for
/// its runs, the block that hv loaded last, and the nested roots under which the processor may
/// cache translations.
pub struct Runner<H> {
    pub(crate) cpu: Cpu,
    /// What hv's wiring gives the processor's runs, which hv may change between them.
    pub wiring: H,
    /// The physical address of the VMCB of the block that hv loaded last, until hv clears it.
    pub(crate) current: Option<u64>,
    /// The nested roots under which the processor may cache translations (`Processor::cached`).
    pub(crate) tags: Ghost<Set<u64>>,
}

impl<H> Runner<H> {
    /// `Processor::cpu`: hv's index of the processor.
    pub open(crate) spec fn id(&self) -> nat {
        self.cpu.spec_asids().spec_cpu() as nat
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

    /// `Processor::current`.
    pub open(crate) spec fn spec_current(&self) -> Option<u64> {
        self.current
    }

    /// `Processor::cached`.
    pub open(crate) spec fn spec_cached(&self) -> Set<u64> {
        self.tags@
    }

    /// `Processor::valid`: the entry checks on `block` for the processor's capabilities. A
    /// processor's capabilities are always ones that discovery accepts (`spec::usable`), so the
    /// other branch is for ghost values that are no processor's, which the split into
    /// `controls_ok` and `accepts` covers too (`proofs::lemma_valid_splits`).
    pub open(crate) spec fn spec_valid(&self, block: &Block) -> bool {
        let caps = self.spec_entry_caps();
        if spec::usable(caps) {
            valid(caps, *block)
        } else {
            accepts(caps, block.guest().state())
        }
    }

    /// `Processor::controls_ok`: the entry checks on `block`'s controls for the processor's
    /// capabilities. Like `spec_valid`, it reads them only of capabilities that discovery accepts.
    pub open(crate) spec fn spec_controls_ok(&self, block: &Block) -> bool {
        let caps = self.spec_entry_caps();
        spec::usable(caps) ==> controls_ok(caps, *block)
    }

    /// Processor `cpu`, with hv's wiring `wiring`, and no block loaded. Its next VMRUN flushes
    /// every ASID, so that it caches nothing yet under any nested root, as hv-virt sees it.
    pub fn new(cpu: Cpu, wiring: H) -> (r: Runner<H>)
        ensures
            r.id() == cpu.spec_asids().spec_cpu(),
            r.spec_entry_caps() == cpu.spec_caps()@,
            r.spec_current() is None,
            r.spec_cached() == Set::<u64>::empty(),
    {
        let mut cpu = cpu;
        cpu.flush(Flush::All);
        Runner { cpu, wiring, current: None, tags: Ghost(Set::empty()) }
    }

    /// `Processor::capabilities`.
    pub fn offer(&self) -> (caps: virt::Caps)
        ensures
            caps == self.spec_offer(),
    {
        self.cpu.caps().offer()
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
    /// (`cpu::Cpu::flush`).
    pub fn retire(&mut self, f: Flush)
        ensures
            final(self).id() == old(self).id(),
            final(self).spec_offer() == old(self).spec_offer(),
            final(self).spec_entry_caps() == old(self).spec_entry_caps(),
            final(self).spec_current() == old(self).spec_current(),
            final(self).spec_cached() == flushed(old(self).spec_cached(), f),
            forall|b: Block| #[trigger] final(self).spec_valid(&b) == old(self).spec_valid(&b),
            forall|b: Block| #[trigger]
                final(self).spec_controls_ok(&b) == old(self).spec_controls_ok(&b),
    {
        self.cpu.flush(f);
        self.tags = Ghost(flushed(self.tags@, f));
    }
}

} // verus!
