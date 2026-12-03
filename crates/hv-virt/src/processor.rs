// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A CPU's virtualization context (VMX: its VMXON region and current VMCS; SVM: its host save
//! area). It loads, enters, and clears control blocks, and drops the translations that the CPU
//! caches.

use vstd::prelude::*;

use crate::block::ControlBlock;
#[cfg(verus_only)]
use crate::block::spec::Placement;
use crate::caps::Caps;
#[cfg(verus_only)]
use crate::event::Injection;
use crate::exit::ExitInfo;
use crate::flush::Flush;
#[cfg(verus_only)]
use crate::flush::spec::flushed;
#[cfg(verus_only)]
use crate::guest::spec::{Guest, ran};
#[cfg(verus_only)]
use hv_spec::prim::CpuId;

verus! {

/// A CPU, as a backend runs guests on it.
pub trait Processor {
    type Block: ControlBlock;

    spec fn cpu(&self) -> CpuId;

    spec fn caps(&self) -> Caps;

    /// The block that's current on the CPU, by its `Placement::id` (VMX: the current VMCS).
    spec fn current(&self) -> Option<u64>;

    /// The nested-table tags (`Guest::nested_root`) under which the CPU may cache guest-physical
    /// translations, or combined ones (VMX: EPTRTAs, the EPT roots' addresses). Each operation
    /// updates them exactly, so a backend can't leave out a tag that the CPU may use: an entry
    /// adds the block's, and a flush removes what it names.
    spec fn cached(&self) -> Set<u64>;

    /// An entry of `block` on this CPU passes the backend's entry checks (T8; VMX: hv-hwspec's
    /// `vm_entry_checks_pass` for the CPU's capabilities, with VMLAUNCH or VMRESUME as the block's
    /// launch state says). No operation changes it for a block that it leaves alone, so a block
    /// checked once stays checked until something changes it.
    spec fn valid(&self, block: &Self::Block) -> bool;

    fn capabilities(&self) -> (caps: Caps)
        ensures
            caps == self.caps(),
    ;

    /// Checks `block` for an entry on this CPU: the result is exactly the backend's entry checks
    /// (`valid`), so hv refuses an entry only when it would fail them (DispatchVp's invalid-state
    /// status, T7).
    fn check(&self, block: &Self::Block) -> (ok: bool)
        ensures
            ok == self.valid(block),
    ;

    /// Makes `block` current on this CPU (VMX: VMPTRLD), which needs it inactive or active here.
    fn load(&mut self, block: &mut Self::Block)
        requires
            old(block).placement().cpu is None || old(block).placement().cpu == Some(
                old(self).cpu(),
            ),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).caps() == old(self).caps(),
            final(self).cached() == old(self).cached(),
            final(self).current() == Some(old(block).placement().id),
            final(block).guest() == old(block).guest(),
            final(block).placement() == (Placement {
                cpu: Some(old(self).cpu()),
                ..old(block).placement()
            }),
            final(self).valid(final(block)) == old(self).valid(old(block)),
            forall|b: Self::Block| #[trigger] final(self).valid(&b) == old(self).valid(&b),
    ;

    /// Makes `block` inactive, with its state in memory, so that another CPU can load it (VMX:
    /// VMCLEAR; SVM: clearing its clean bits).
    fn clear(&mut self, block: &mut Self::Block)
        requires
            old(block).placement().cpu == Some(old(self).cpu()),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).caps() == old(self).caps(),
            final(self).cached() == old(self).cached(),
            final(self).current() == if old(self).current() == Some(old(block).placement().id) {
                None
            } else {
                old(self).current()
            },
            final(block).guest() == old(block).guest(),
            final(block).placement() == (Placement {
                cpu: None,
                launched: false,
                ..old(block).placement()
            }),
            final(self).valid(final(block)) == old(self).valid(old(block)),
            forall|b: Self::Block| #[trigger] final(self).valid(&b) == old(self).valid(&b),
    ;

    /// Enters the guest of the current block and runs it until it exits (VMX: VMLAUNCH, or
    /// VMRESUME once launched; SVM: VMRUN). Every block has NMI exits on: hv owns physical NMIs,
    /// which carry its kicks to other CPUs, so none may reach a guest's own IDT. A child's block
    /// runs only with the intercepts that a child can't turn off, so no guest can hold the CPU in a
    /// loop of exception deliveries without an exit, and with hv owning the bits of CR0 and CR4
    /// whose effects or state VM transitions don't switch (`Guest::child_owned`). The exit leaves
    /// the block valid, which a backend can make sure of without trusting the hardware: VMX checks
    /// the state that the exit saved and, should a check fail, puts back the guest state from
    /// before the entry and reports an unsupported exit. An exit that interrupts an NMI's delivery
    /// leaves NMIs unblocked, since no handler runs yet: the backend drops the blocking that the
    /// processor set for that delivery (VMX), so that hv can deliver the NMI again. A backend may
    /// hold the entry back when hv has work for the CPU (`Exit::Gated`): then nothing runs, the
    /// block keeps its launch state, and the planned injection comes back as interrupted.
    fn enter(&mut self, block: &mut Self::Block) -> (info: ExitInfo)
        requires
            old(self).current() == Some(old(block).placement().id),
            old(block).placement().cpu == Some(old(self).cpu()),
            old(self).valid(old(block)),
            old(block).guest().activity.enterable(old(self).caps()),
            old(self).caps().allows(old(block).guest().intercepts),
            old(block).guest().intercepts.nmi,
            old(block).placement().child ==> old(block).guest().intercepts.child_safe(),
            old(block).placement().child ==> old(block).guest().child_owned(),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).caps() == old(self).caps(),
            final(self).current() == old(self).current(),
            final(self).cached() == old(self).cached().insert(old(block).guest().nested_root),
            final(block).placement() == (Placement {
                launched: old(block).placement().launched || !(info.exit is Gated),
                ..old(block).placement()
            }),
            ran(old(block).guest(), final(block).guest()),
            info.exit is Gated ==> {
                &&& final(block).guest() == (Guest { injection: None, ..old(block).guest() })
                &&& info.interrupted == old(block).guest().injection
            },
            !(info.exit is Gated) && info.interrupted == Some(Injection::Nmi)
                ==> !final(block).guest().nmi_blocked,
            final(self).valid(final(block)),
            forall|b: Self::Block| #[trigger] final(self).valid(&b) == old(self).valid(&b),
            info.wf(),
            old(block).guest().allows_exit(info.exit),
    ;

    /// Drops the translations that `f` names (VMX: INVEPT or INVVPID; SVM: ASID flushes).
    fn flush(&mut self, f: Flush)
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).caps() == old(self).caps(),
            final(self).current() == old(self).current(),
            final(self).cached() == flushed(old(self).cached(), f),
            forall|b: Self::Block| #[trigger] final(self).valid(&b) == old(self).valid(&b),
    ;
}

} // verus!
