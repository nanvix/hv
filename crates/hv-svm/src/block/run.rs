// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Running a block's guest on the processor that runs this code (V10; docs/architecture/
//! svm-control-blocks.md, "Entry and exit"), and what the run path puts back of a block.
//!
//! `Block::run` enters the guest through hv-intrinsics' VMRUN trampoline, at the block's VMCB. What
//! the run leaves there is what hv-hwspec's model of SVM's world switches allows (`spec::run_frame`):
//! #VMEXIT, or a VMRUN that its checks refuse, writes the state that VMRUN loads and what it
//! reports, and the trampoline's VMSAVE the state that VMLOAD moves. The values are unspecified, so
//! the run path checks them after the exit. The guest's general registers but RAX and RSP, which
//! the VMCB holds, come back in the block.
//!
//! The run path takes a snapshot of the block once it has composed an entry (`Block::snapshot`),
//! and puts it back where the run leaves nothing to keep (`Block::put_back`): a gated entry, which
//! ran nothing; a VMRUN that its checks refused, which may have rewritten the save area; a
//! shutdown, whose save area is undefined; and an exit whose state fails the checks.

use core::sync::atomic::AtomicU32;
use hv_intrinsics::svm::{Entry, Gprs, Kick, Switch, vmrun};
#[cfg(verus_keep_ghost)]
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

use super::{Block, Controls, page_mut};
use crate::vmcb::{Control, Save};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What the run path puts back of a block (`Block::snapshot`): all that the block holds but its
/// VMCB's address and the bytes after the VMCB's state-save area, which neither an entry nor a run
/// changes.
pub struct Snapshot {
    control: Control,
    save: Save,
    gprs: [u64; 16],
    dr: [u64; 4],
    debugctl: u64,
    pending_debug: u8,
    sysenter_cs_high: u16,
    sysenter_esp_high: u32,
    sysenter_eip_high: u32,
    reserved: [u8; 8],
    svme: bool,
    controls: Controls,
}

impl Block {
    /// Runs the block's guest on this processor until its next #VMEXIT (§15.5, §15.6), through
    /// hv-intrinsics' trampoline (`svm::vmrun`), unless `gate` holds a value other than 0, with the
    /// mitigations that `switch` turns on, and kicking this processor itself with `kick`. The VMCB
    /// then holds what `spec::run_frame` allows, and the block the guest's general registers; the
    /// rest of the block stays as it was. A gated entry changes nothing.
    ///
    /// # Safety
    ///
    /// As `vmrun`'s, for the block's VMCB at its physical address: SVM is on with this processor's
    /// host save area, GIF is set, and RFLAGS.IF is clear; the VMCB's controls and state keep the
    /// guest within what it may use, and no other processor uses the VMCB until this returns, with
    /// NMIs intercepted for `kick`; `host` is the physical address of this processor's host VMCB,
    /// which holds hv's state; and the processor supports what `switch` turns on.
    #[verifier::external_body]
    unsafe fn run_raw(
        &mut self,
        host: u64,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        kick: Option<&Kick<'_>>,
    ) -> (e: Entry)
        ensures
            *final(self) == (Block {
                perm: final(self).perm,
                gprs: final(self).gprs,
                ..*old(self)
            }),
            final(self).perm@.ptr() == old(self).perm@.ptr(),
            final(self).perm@.is_init(),
            e is Gated ==> final(self).page() == old(self).page() && final(self).gprs == old(
                self,
            ).gprs,
            e is Exited ==> spec::run_frame(old(self).page(), final(self).page()),
    {
        let mut gprs = Gprs { regs: self.gprs };
        // SAFETY: the caller's, for the block's VMCB at its physical address.
        let e = unsafe { vmrun(&mut gprs, self.pa, host, gate, switch, kick) };
        self.gprs = gprs.regs;
        e
    }

    /// Runs the block's guest on this processor until its next #VMEXIT, as `run_raw` describes:
    /// the VMCB holds what `spec::run_frame` allows, the view's registers change, and nothing else
    /// that hv-virt, the entry checks, or the events layer read does. A gated entry changes
    /// nothing.
    ///
    /// # Safety
    ///
    /// As `run_raw`'s.
    pub unsafe fn run(
        &mut self,
        host: u64,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        kick: Option<&Kick<'_>>,
    ) -> (e: Entry)
        ensures
            final(self).guest() == (Guest { regs: final(self).guest().regs, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            final(self).asid_flush_requested() == old(self).asid_flush_requested(),
            e is Gated ==> final(self).page() == old(self).page() && final(self).guest() == old(
                self,
            ).guest(),
            e is Exited ==> spec::run_frame(old(self).page(), final(self).page()),
    {
        // SAFETY: the caller's.
        let e = unsafe { self.run_raw(host, gate, switch, kick) };
        proof {
            let (b, a) = (old(self).page()@, self.page()@);
            if e is Exited {
                // #VMEXIT keeps the TSC offset, nCR3, and the maps' addresses (`switch_frame`).
                assert(a.control.tsc_offset == b.control.tsc_offset);
                assert(a.control.nested_cr3 == b.control.nested_cr3);
                assert(a.control.iopm_base_pa == b.control.iopm_base_pa);
                assert(a.control.msrpm_base_pa == b.control.msrpm_base_pa);
            } else {
                assert(self.guest().regs =~= old(self).guest().regs);
            }
        }
        e
    }

    /// What the run path puts back of the block (`spec::holds`), taken once it has composed an
    /// entry, before the entry's advance and record.
    pub fn snapshot(&self) -> (s: Snapshot)
        ensures
            spec::holds(s, *self),
    {
        proof {
            use_type_invariant(self);
        }
        let p = ptr_ref(self.vmcb, Tracked(self.perm.borrow()));
        Snapshot {
            control: p.control,
            save: p.save,
            gprs: self.gprs,
            dr: self.dr,
            debugctl: self.debugctl,
            pending_debug: self.pending_debug,
            sysenter_cs_high: self.sysenter_cs_high,
            sysenter_esp_high: self.sysenter_esp_high,
            sysenter_eip_high: self.sysenter_eip_high,
            reserved: self.reserved,
            svme: self.svme,
            controls: self.controls,
        }
    }

    /// Puts back what snapshot `s` holds of block `taken`, which this block was before its entry
    /// and run (`spec::same`): the VMCB's areas, the general registers, and all that the block
    /// holds beside the VMCB.
    pub fn put_back(&mut self, s: &Snapshot, Ghost(taken): Ghost<Block>)
        requires
            spec::holds(*s, taken),
            old(self).placement() == taken.placement(),
            old(self).page().reserved_6e8 == taken.page().reserved_6e8,
        ensures
            spec::same(*final(self), taken),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let p = page_mut(self.vmcb, &mut self.perm);
        p.control = s.control;
        p.save = s.save;
        self.gprs = s.gprs;
        self.dr = s.dr;
        self.debugctl = s.debugctl;
        self.pending_debug = s.pending_debug;
        self.sysenter_cs_high = s.sysenter_cs_high;
        self.sysenter_esp_high = s.sysenter_esp_high;
        self.sysenter_eip_high = s.sysenter_eip_high;
        self.reserved = s.reserved;
        self.svme = s.svme;
        self.controls = s.controls;
    }
}

} // verus!
