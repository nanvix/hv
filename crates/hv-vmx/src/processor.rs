// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's `Processor` for VMX (`cpu::Cpu`): loading, clearing, and entering VMX control blocks
//! (`block::Block`), and invalidating the translations that the processor caches.
//!
//! `valid` is hv-hwspec's `vm_entry_checks_pass` for this processor's capabilities, with the
//! block's guest state, the processor's host state, which `enter` writes to the block before it
//! runs it, and the controls that the block enters with here (T8). Those take what the processor
//! forces on and allows from its own capabilities, and the exits, windows, addresses, and
//! injection that hv-virt chose from the block (`vmcs::adopt`), with the IA-32e mode control that
//! the guest's EFER sets (`view::in_mode`): a block that moves between processors carries no other
//! processor's controls. After an exit, `enter` checks the state that the exit saved: if it ever
//! failed the checks, or fell outside the form that hv-virt's view reads (`Block::is_canonical`),
//! the block keeps the state it entered with and the exit is unsupported, so the block stays
//! valid without trusting the processor. Every exit that `enter` ends unsupported has its reason,
//! which the block keeps (`Gave`, `spec::gave`). A VMX instruction that fails although its
//! operands are sound never returns: the processor stops there. An entry that the processor's gate
//! holds back (`Cpu::set_gate`) runs nothing and reports `Exit::Gated`: the block keeps its launch
//! state, and the injection that the entry planned comes back as the interrupted event, which hv
//! redelivers.
//!
//! The entry checks on a canonical block split into the ones on its controls and the processor's
//! host state (`controls_ok`) and the ones on its guest's view (`accepts`, `spec::accepts`), so
//! that DispatchVp refuses exactly the VP states that the checks reject (T7), and the former pass
//! for every block whose controls hv keeps well formed for the capabilities that every CPU shares
//! (`proofs`).
//!
//! `cached` is ghost state that tracks the EPT roots under which the processor may cache
//! translations, exactly as hv-virt says: each entry adds the block's root, and each flush removes
//! what it names. `linear` does the same for the VPIDs under which it may cache combined ones.

#[cfg(verus_only)]
use hv_hwspec::regs::Reg as HwReg;
use hv_hwspec::vmx::caps::VmxCaps;
#[cfg(verus_only)]
use hv_hwspec::vmx::controls::VmcsControls;
use hv_intrinsics::hardware::machine::Receipt;
#[cfg(verus_only)]
use hv_intrinsics::hardware::{PAGE, Purpose};
use hv_intrinsics::vmx::VmFail;
use hv_spec::exit as model;
#[cfg(verus_only)]
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::block::spec::IA32_XSS;
use hv_virt::caps::Caps as Shared;
#[cfg(verus_only)]
use hv_virt::event::spec::len_fits;
use hv_virt::event::{Injection, cut_len};
#[cfg(verus_only)]
use hv_virt::exit::proofs::lemma_report;
#[cfg(verus_only)]
use hv_virt::exit::spec::fits;
use hv_virt::exit::{Exit, ExitInfo, GivenUp};
use hv_virt::flush::{Flush, Refreshed};
#[cfg(verus_only)]
use hv_virt::guest::Reg;
#[cfg(verus_only)]
use hv_virt::guest::spec::{Guest, GuestState, ran};
use hv_virt::held::Held;
#[cfg(verus_only)]
use hv_virt::held::keeps;
use hv_virt::processor::Processor;
use vstd::prelude::*;

use crate::block::Block;
use crate::checks::{controls, guest, host};
#[cfg(verus_only)]
use crate::cpu::machine_active;
use crate::cpu::{Cpu, Hold, cached, copy_host, stall};
use crate::exits;
use crate::run;
#[cfg(verus_only)]
use crate::run::fields;
#[cfg(verus_only)]
use crate::run::soft_spec::own;
use crate::view;
use crate::vmcs;
#[cfg(verus_only)]
use crate::vmcs::Vmcs;
use crate::vmcs::VmcsRegion;

#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod refused;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The guest's state in a block that a run may change, which `enter` puts back if the guest
/// didn't run, or if an exit ever saved a state that fails the entry checks: the guest state, the
/// general registers, the soft registers, and IA32_SPEC_CTRL.
struct Saved {
    guest: hv_hwspec::vmx::guest::VmcsGuest,
    gprs: [u64; 16],
    rsp: u64,
    sysenter_cs: u32,
    soft: vmcs::Soft,
    spec_ctrl: u64,
}

/// The guest's state in `b` that a run may change.
fn save(b: &Block) -> (s: Saved)
    ensures
        s.guest == b.vmcs.checked.guest && s.gprs == b.vmcs.gprs,
        s.rsp == b.vmcs.unchecked.rsp && s.sysenter_cs == b.vmcs.unchecked.guest_sysenter_cs,
        s.soft == b.vmcs.soft && s.spec_ctrl == b.spec_ctrl,
{
    Saved {
        guest: crate::vmcs::copy_guest(&b.vmcs.checked.guest),
        gprs: b.vmcs.gprs,
        rsp: b.vmcs.unchecked.rsp,
        sysenter_cs: b.vmcs.unchecked.guest_sysenter_cs,
        soft: b.vmcs.soft,
        spec_ctrl: b.spec_ctrl,
    }
}

/// Whether a child's run, from guest state `before` to `after`, kept what hv-virt's `enter`
/// promises of it (`spec::child_kept`): IA32_DEBUGCTL gained no bit, and the processor is in the
/// activity state that it was entered in, or active. A child's HLT, a triple fault, and an INIT
/// signal cause VM exits rather than another state (SDM Vol. 3C §28.1.3, §28.2). That leaves a
/// machine check that the processor can't deliver. hv keeps a child's CR4.MCE set (hv-virt's
/// `CHILD_MCE`), without which the processor would deliver none (Vol. 3A §7.15; Vol. 3C §29.9), so
/// that's one that comes while IA32_MCG_STATUS.MCIP is still set from an earlier one (Vol. 3B
/// §18.3.1.2): the processor then enters the shutdown state, which the next NMI's exit saves
/// (Vol. 3C §30.1, §30.3.4).
fn child_kept(
    before: &hv_hwspec::vmx::guest::VmcsGuest,
    after: &hv_hwspec::vmx::guest::VmcsGuest,
) -> (r: bool)
    ensures
        r == spec::child_kept(*before, *after),
{
    after.debugctl & !before.debugctl == 0 && (after.activity == 0 || after.activity
        == before.activity)
}

/// How `Cpu::enter` ended an entry, as the block records it (`Block::gave`): the exit that VMREADs
/// gave (`spec::took`), the gate's hold, or why the exit is unsupported, each of the reasons that
/// `spec::gave` checks.
pub ghost enum Gave {
    /// The decoder took exit `raw`, which VMREADs gave, as the exit, which may be unsupported
    /// (`exits::decode`), with the guest state that they gave in shadow `v`, which the run left.
    Decoded(run::Exit, vmcs::Vmcs),
    /// The gate held the entry back (`run::NotRun::Gated`).
    Held,
    /// hv refuses access `e` to a control register (`exits::confirm_cr`), which the decoder took
    /// from exit `raw` and shadow `v` (`Decoded`).
    Refused(Exit, run::Exit, vmcs::Vmcs),
    /// `run::run` didn't run shadow `v`, which `enter` prepared (`run::NotRun::Invalid`).
    Invalid(vmcs::Vmcs),
    /// The shadow `v` and IA32_SPEC_CTRL `s` that exit `raw` left, which `take` checked, don't
    /// pass.
    Unfit(vmcs::Vmcs, u64, run::Exit),
    /// A child's run, which ended with exit `raw`, left its guest state `after` from `before`
    /// (`child_kept`).
    Unkept(hv_hwspec::vmx::guest::VmcsGuest, hv_hwspec::vmx::guest::VmcsGuest, run::Exit),
}

/// Clears the VMCS in `region`, which is active nowhere or on the processor whose hold on the
/// hardware is `hold`, there (VMCLEAR): the VMCS is then active nowhere.
///
/// # Safety
///
/// As for `hardware::vmclear`.
unsafe fn clear_region(hold: &mut Hold, region: &mut VmcsRegion) -> (r: Result<(), VmFail>)
    requires
        old(region).spec_cpu() is None || old(region).spec_cpu() == Some(old(hold).index),
    ensures
        final(hold).index == old(hold).index,
        final(region).spec_base() == old(region).spec_base(),
        final(region).spec_cpu() == if r is Ok {
            None
        } else {
            old(region).spec_cpu()
        },
{
    proof {
        use_type_invariant(&*region);
    }
    // SAFETY: as the caller guarantees.
    unsafe { clear_vmcs(hold, region.base, &mut region.cpu, Tracked(region.receipt.borrow_mut())) }
}

/// Makes the VMCS in `region`, which is active nowhere or on the processor whose hold on the
/// hardware is `hold`, active and current there (VMPTRLD).
///
/// # Safety
///
/// As for `hardware::vmptrld`.
unsafe fn load_region(hold: &mut Hold, region: &mut VmcsRegion) -> (r: Result<(), VmFail>)
    requires
        old(region).spec_cpu() is None || old(region).spec_cpu() == Some(old(hold).index),
    ensures
        final(hold).index == old(hold).index,
        final(region).spec_base() == old(region).spec_base(),
        final(region).spec_cpu() == if r is Ok {
            Some(old(hold).index)
        } else {
            old(region).spec_cpu()
        },
{
    proof {
        use_type_invariant(&*region);
    }
    // SAFETY: as the caller guarantees.
    unsafe { load_vmcs(hold, region.base, &mut region.cpu, Tracked(region.receipt.borrow_mut())) }
}

/// `clear_region`'s VMCLEAR, of the VMCS region at `base`, which the hardware owns, as `receipt` says,
/// and which is active where `cpu` says, which this keeps up to date.
///
/// # Safety
///
/// As for `hardware::vmclear`.
unsafe fn clear_vmcs(
    hold: &mut Hold,
    base: u64,
    cpu: &mut Option<u32>,
    Tracked(receipt): Tracked<&mut Receipt>,
) -> (r: Result<(), VmFail>)
    requires
        old(receipt).base() == base,
        old(receipt).region().purpose == Purpose::Vmcs,
        old(receipt).region().size >= PAGE,
        old(receipt).active() == machine_active(*old(cpu)),
        *old(cpu) is None || *old(cpu) == Some(old(hold).index),
    ensures
        final(hold).index == old(hold).index,
        final(receipt).base() == base,
        final(receipt).region() == old(receipt).region(),
        final(receipt).active() == machine_active(*final(cpu)),
        *final(cpu) == if r is Ok {
            None
        } else {
            *old(cpu)
        },
    no_unwind
{
    proof {
        use_type_invariant(&*hold);
    }
    // SAFETY: as the caller guarantees.
    let r = unsafe { hold.core.vmclear(base, Tracked(&mut *receipt)) };
    if let Ok(()) = r {
        *cpu = None;
    }
    r
}

/// `load_region`'s VMPTRLD, of the VMCS region at `base`, which the hardware owns, as `receipt` says, and
/// which is active where `cpu` says, which this keeps up to date.
///
/// # Safety
///
/// As for `hardware::vmptrld`.
unsafe fn load_vmcs(
    hold: &mut Hold,
    base: u64,
    cpu: &mut Option<u32>,
    Tracked(receipt): Tracked<&mut Receipt>,
) -> (r: Result<(), VmFail>)
    requires
        old(receipt).base() == base,
        old(receipt).region().purpose == Purpose::Vmcs,
        old(receipt).region().size >= PAGE,
        old(receipt).active() == machine_active(*old(cpu)),
        *old(cpu) is None || *old(cpu) == Some(old(hold).index),
    ensures
        final(hold).index == old(hold).index,
        final(receipt).base() == base,
        final(receipt).region() == old(receipt).region(),
        final(receipt).active() == machine_active(*final(cpu)),
        *final(cpu) == if r is Ok {
            Some(old(hold).index)
        } else {
            *old(cpu)
        },
    no_unwind
{
    proof {
        use_type_invariant(&*hold);
    }
    let index = hold.index;
    // SAFETY: as the caller guarantees.
    let r = unsafe { hold.core.vmptrld(base, Tracked(&mut *receipt)) };
    if let Ok(()) = r {
        *cpu = Some(index);
    }
    r
}

impl Cpu {
    /// `Processor::cpu`.
    pub open(crate) spec fn id(&self) -> nat {
        self.hold.index as nat
    }

    /// Makes the VMCS in `region`, which is active nowhere or on this processor, active and current
    /// here (VMPTRLD), for runs from a VMCS shadow of the caller's (`run_shadow`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmptrld`.
    pub unsafe fn vmptrld(&mut self, region: &mut VmcsRegion) -> (r: Result<(), VmFail>)
        requires
            old(region).spec_cpu() matches Some(c) ==> c as nat == old(self).id(),
        ensures
            final(self).id() == old(self).id(),
            final(region).spec_base() == old(region).spec_base(),
            final(region).spec_cpu() == if r is Ok {
                Some(old(self).id() as u32)
            } else {
                old(region).spec_cpu()
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        let base = region.base;
        // SAFETY: as the caller guarantees.
        let r = unsafe { load_region(&mut self.hold, region) };
        if r.is_ok() {
            self.current = Some(base);
        }
        r
    }

    /// Clears the VMCS in `region`, which is active nowhere or on this processor, here (VMCLEAR):
    /// the VMCS is then active nowhere, as a block's is when it's made (`Block::new`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmclear`.
    pub unsafe fn vmclear(&mut self, region: &mut VmcsRegion) -> (r: Result<(), VmFail>)
        requires
            old(region).spec_cpu() matches Some(c) ==> c as nat == old(self).id(),
        ensures
            final(self).id() == old(self).id(),
            final(region).spec_base() == old(region).spec_base(),
            final(region).spec_cpu() == if r is Ok {
                None
            } else {
                old(region).spec_cpu()
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        let base = region.base;
        // SAFETY: as the caller guarantees.
        let r = unsafe { clear_region(&mut self.hold, region) };
        if r.is_ok() && self.current == Some(base) {
            self.current = None;
        }
        r
    }

    /// `Processor::gave_up_on`.
    pub open(crate) spec fn spec_gave_up_on(&self) -> Option<GivenUp> {
        match self.refused {
            Some(r) => run::spec::acted_on(r.exit),
            None => None,
        }
    }

    /// `Processor::caps`.
    pub open(crate) spec fn spec_shared(&self) -> Shared {
        self.shared
    }

    /// `Processor::entry_caps`: every VMX capability, which hv requires every CPU to share with
    /// the bootstrap processor, once each has narrowed its IA32_DEBUGCTL bits (`Cpu::share`).
    pub open(crate) spec fn spec_entry_caps(&self) -> VmxCaps {
        self.caps@
    }

    /// `Processor::current`.
    pub open(crate) spec fn spec_current(&self) -> Option<u64> {
        self.current
    }

    /// `Processor::cached`.
    pub open(crate) spec fn spec_cached(&self) -> Set<u64> {
        self.cached@.roots()
    }

    /// `Processor::linear`.
    pub open(crate) spec fn spec_linear(&self) -> Set<u64> {
        self.cached@.vp_tags()
    }

    /// The controls with which `block` enters on this processor (`vmcs::spec::adopted`), with
    /// the IA-32e mode control that the guest's EFER sets (`view::spec::in_mode`), and user wait
    /// and pause only for the root's blocks (`Block::child`).
    pub open(crate) spec fn entry_controls(&self, block: &Block) -> VmcsControls {
        let c = block.vmcs.checked;
        view::spec::in_mode(
            vmcs::spec::adopted(
                self.caps@,
                c.controls,
                block.nested_root,
                block.vp_tag,
                !block.child,
            ),
            c.guest.efer,
        )
    }

    /// The entry checks with the controls that `block` enters with here (`entry_controls`), its
    /// guest state, and this processor's capabilities and host state.
    pub open(crate) spec fn entry_valid(&self, block: &Block) -> bool {
        hv_hwspec::vmx::entry::vm_entry_checks_pass(
            self.caps@,
            hv_hwspec::vmx::entry::Vmcs {
                controls: self.entry_controls(block),
                host: self.host,
                guest: block.vmcs.checked.guest,
            },
            block.launched,
            block.launched,
        )
    }

    /// `Processor::valid`: the entry checks (`entry_valid`). Every `Cpu` keeps its invariant
    /// (`Cpu::inv`), so the other branch is for ghost values that are no CPU's, which the split
    /// into `controls_ok` and `accepts` covers too (`Processor::lemma_valid_splits`).
    pub open(crate) spec fn spec_valid(&self, block: &Block) -> bool {
        if self.inv() {
            self.entry_valid(block)
        } else {
            spec::accepts(self.caps@, block.guest().state())
        }
    }

    /// `Processor::controls_ok`: the checks on the controls that `block` enters with here and on
    /// this processor's host state, without the injection, the windows, and the IA-32e mode
    /// control (`spec::plain`). Like `spec_valid`, it reads them only of a CPU that keeps its
    /// invariant.
    pub open(crate) spec fn spec_controls_ok(&self, block: &Block) -> bool {
        self.inv() ==> spec::controls_pass(
            self.caps@,
            spec::plain(
                vmcs::spec::adopted(
                    self.caps@,
                    block.vmcs.checked.controls,
                    block.nested_root,
                    block.vp_tag,
                    !block.child,
                ),
            ),
            self.host,
        )
    }

    /// `Processor::apic_unvirtualized`: the controls that `block` enters with here leave every
    /// APIC feature off (`spec::apic_unvirtualized`). Like `spec_valid`, it reads them only of a
    /// CPU that keeps its invariant.
    pub open(crate) spec fn spec_apic_unvirtualized(&self, block: &Block) -> bool {
        self.inv() ==> spec::apic_unvirtualized(self.entry_controls(block))
    }

    /// The controls with which `block` enters on this processor (`entry_controls`).
    fn controls_for(&self, block: &Block) -> (c: hv_hwspec::vmx::controls::VmcsControls)
        ensures
            c == self.entry_controls(block),
    {
        let c = vmcs::adopt(
            &self.caps,
            &block.vmcs.checked.controls,
            block.nested_root,
            block.vp_tag,
            !block.child,
        );
        view::in_mode(&c, block.vmcs.checked.guest.efer)
    }

    /// The VM-entry checks for `block` on this processor (`Processor::valid`).
    fn passes(&self, block: &Block) -> (ok: bool)
        ensures
            ok == self.spec_valid(block),
    {
        proof {
            use_type_invariant(self);
        }
        let g = &block.vmcs.checked.guest;
        let c = self.controls_for(block);
        controls::controls_modeled(&c) && guest::guest_modeled(g) && controls::controls_ok(
            &self.caps,
            &c,
            g.cr0,
        ) && host::host_state_ok(&self.caps, &c, &self.host) && guest::guest_state_ok(
            &self.caps,
            &c,
            g,
        )
    }

    /// Writes this processor's host state, and the controls that `block` enters with here
    /// (`entry_controls`), into the block, which leaves its view as it was: `enter`'s first step.
    fn ready(&self, block: &mut Block)
        requires
            self.shared.allows(old(block).guest().intercepts),
        ensures
            final(block).vmcs.checked.host == self.host,
            final(block).vmcs.checked.controls == self.entry_controls(old(block)),
            final(block).vmcs.checked.guest == old(block).vmcs.checked.guest,
            final(block).vmcs.unchecked == (vmcs::Unchecked {
                host_sysenter_cs: self.host_sysenter_cs,
                ..old(block).vmcs.unchecked
            }),
            *final(block) == (Block {
                vmcs: Vmcs {
                    checked: final(block).vmcs.checked,
                    unchecked: final(block).vmcs.unchecked,
                    ..old(block).vmcs
                },
                ..*old(block)
            }),
            final(block).guest() == old(block).guest(),
            final(block).vmcs.checked.controls.io_bitmap_a == old(
                block,
            ).vmcs.checked.controls.io_bitmap_a,
            final(block).vmcs.checked.controls.io_bitmap_b == old(
                block,
            ).vmcs.checked.controls.io_bitmap_b,
            final(block).vmcs.checked.controls.msr_bitmap == old(
                block,
            ).vmcs.checked.controls.msr_bitmap,
    {
        proof {
            use_type_invariant(self);
            assert(crate::offer::spec::offer(
                self.caps@,
                self.caps.spec_keyid_bits(),
                self.caps.spec_hypervisor(),
            ).allows(block.guest().intercepts));
        }
        block.vmcs.checked.host = copy_host(&self.host);
        block.vmcs.unchecked.host_sysenter_cs = self.host_sysenter_cs;
        // The entry takes what this processor forces on and allows, and the IA-32e mode control
        // from the guest's EFER, as `valid` checks them.
        let ghost entered = block.vmcs.checked.controls;
        block.vmcs.checked.controls = self.controls_for(block);
        proof {
            crate::vmcs::proofs::lemma_adopted_view(
                self.caps@,
                entered,
                block.nested_root,
                block.vp_tag,
                !block.child,
                block.vmcs.checked.guest.efer,
                block.vmcs.unchecked.exception_bitmap,
            );
            proofs::lemma_same_regs(*old(block), *block);
        }
    }

    /// Runs the guest of `block`, which `ready` prepared, until its next exit (`run::run`): behind
    /// the processor's gate, with its mitigations, and with the guest's soft registers in it. A VMX
    /// instruction that fails although the shadow passed the checks leaves the VMCS's launch state
    /// unknown, so the processor stops there. `check` is the CPU's check of the tables that the guest
    /// runs on, which this uses up (T4). Of `run::run`'s contract, this one passes on only what
    /// `enter` needs, which keeps `enter`'s proof apart from the rest. The guest's writes of an MSR
    /// exit by its block's filter, whose bitmaps the controls that `ready` wrote name. Those make
    /// its NMIs exit, and its physical interrupts too if it's a child's (T5,
    /// `run::spec::interrupts_exit`).
    fn run(
        &mut self,
        block: &mut Block,
        check: Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
    ) -> (outcome: Result<run::Exit, run::NotRun>)
        requires
            old(self).current == Some(old(block).region.base),
            old(block).vmcs.checked.host == old(self).host,
            old(block).vmcs.checked.controls.eptp == vmcs::spec::ept_pointer(check@.root()),
            old(block).vmcs.checked.controls.io_bitmaps(),
            old(block).vmcs.checked.controls.msr_bitmaps(),
            old(block).filter.named_by(old(block).vmcs.checked.controls),
            run::spec::interrupts_exit(old(block).vmcs.checked.controls, old(block).child),
        ensures
            *final(self) == (Cpu { soft: final(self).soft, hold: final(self).hold, ..*old(self) }),
            final(self).hold.index == old(self).hold.index,
            forall|b: Block| #[trigger] final(self).spec_valid(&b) == old(self).spec_valid(&b),
            forall|b: Block| #[trigger]
                final(self).spec_controls_ok(&b) == old(self).spec_controls_ok(&b),
            !(outcome matches Err(run::NotRun::Failed(_))),
            // VMREADs gave the exit and the guest state.
            outcome matches Ok(e) ==> run::spec::read(e) && run::spec::read_back(
                final(block).vmcs,
                e,
            ),
            outcome matches Err(run::NotRun::Invalid) ==> spec::gave(
                *final(self),
                *old(block),
                arbitrary(),
                Gave::Invalid(old(block).vmcs),
            ),
            spec::run_kept(*old(block), *final(block), outcome),
            spec::ran_once(*old(self), *old(block), *final(self), *final(block), outcome),
            run::soft_spec::switched(
                outcome,
                old(self).soft,
                own(old(block).vmcs, old(block).child),
                final(self).soft,
                own(final(block).vmcs, old(block).child),
            ),
            run::soft_spec::passes(
                old(self).spec_runs(),
                final(self).spec_runs(),
                old(held)@,
                final(held)@,
            ),
            keeps(old(held)@, final(held)@, (old(block).guest().filter.msr)(IA32_XSS, true)),
    {
        proof {
            use_type_invariant(&*self);
            reveal(spec::gave);
        }
        let mut switch = self.switch(block.child, block.spec_ctrl);
        let ghost before = switch;
        // SAFETY: the block's VMCS is current here, its host state is this processor's, its
        // controls confine the guest to what hv gave it, and the processor supports the
        // mitigations that `set_mitigations` turned on. The block is a child's if its EPT is one
        // of hv's children's: hv labels as children's (`Labels`) only the tables of its children's
        // VPs, and makes their blocks as children's (`Block::new`).
        let outcome = unsafe {
            run::run(
                &self.caps,
                &mut self.hold,
                &mut block.vmcs,
                &block.filter,
                self.gate,
                &mut switch,
                &mut self.soft,
                block.child,
                check,
                held,
            )
        };
        block.spec_ctrl = switch.guest_spec_ctrl;
        if matches!(outcome, Err(run::NotRun::Failed(_))) {
            stall();
        }
        proof {
            if (old(block).guest().filter.msr)(IA32_XSS, true) {
                let c = old(block).vmcs.checked.controls;
                proofs::exits::lemma_writes_exit(c, old(block).filter, IA32_XSS);
            }
            proofs::lemma_ran_once(*old(self), *old(block), *self, *block, outcome, before, switch);
            proofs::lemma_passes(
                *old(self),
                *old(block),
                *self,
                *block,
                outcome,
                old(held)@,
                held@,
            );
        }
        outcome
    }

    /// Hands back a block whose entry ran nothing, because the gate held it back or a machine check
    /// failed it: the state that `enter` prepared (`prepared`, whose guest state, general and soft
    /// registers, and IA32_SPEC_CTRL `saved` holds), but for the injection, which stays pending,
    /// and which this takes out of the controls.
    fn hold(&self, block: &mut Block, saved: &Saved, Ghost(prepared): Ghost<Block>)
        requires
            saved.guest == prepared.vmcs.checked.guest,
            saved.gprs == prepared.vmcs.gprs,
            saved.rsp == prepared.vmcs.unchecked.rsp,
            saved.sysenter_cs == prepared.vmcs.unchecked.guest_sysenter_cs,
            saved.soft == prepared.vmcs.soft,
            saved.spec_ctrl == prepared.spec_ctrl,
            old(block).vmcs.unchecked == (vmcs::Unchecked {
                rsp: old(block).vmcs.unchecked.rsp,
                guest_sysenter_cs: old(block).vmcs.unchecked.guest_sysenter_cs,
                ..prepared.vmcs.unchecked
            }),
            old(block).vmcs.checked.controls == prepared.vmcs.checked.controls,
            old(block).vmcs.checked.host == prepared.vmcs.checked.host,
            old(block).filter == prepared.filter,
            old(block).timer == prepared.timer,
            old(block).nested_root == prepared.nested_root,
            old(block).vp_tag == prepared.vp_tag,
        ensures
            final(block).guest() == (hv_virt::guest::spec::Guest {
                injection: None,
                ..prepared.guest()
            }),
            final(block).vmcs.checked == (vmcs::Checked {
                controls: VmcsControls {
                    event: 0,
                    event_error_code: 0,
                    entry_instruction_length: 0,
                    ..prepared.vmcs.checked.controls
                },
                ..prepared.vmcs.checked
            }),
            *final(block) == (Block {
                vmcs: Vmcs {
                    checked: final(block).vmcs.checked,
                    gprs: saved.gprs,
                    unchecked: prepared.vmcs.unchecked,
                    soft: prepared.vmcs.soft,
                    ..old(block).vmcs
                },
                spec_ctrl: prepared.spec_ctrl,
                ..*old(block)
            }),
            self.spec_valid(final(block)),
    {
        block.vmcs.checked.controls.event = 0;
        block.vmcs.checked.controls.event_error_code = 0;
        block.vmcs.checked.controls.entry_instruction_length = 0;
        block.vmcs.checked.guest = crate::vmcs::copy_guest(&saved.guest);
        block.vmcs.gprs = saved.gprs;
        block.vmcs.unchecked.rsp = saved.rsp;
        block.vmcs.unchecked.guest_sysenter_cs = saved.sysenter_cs;
        block.vmcs.soft = saved.soft;
        block.spec_ctrl = saved.spec_ctrl;
        if !self.passes(block) {
            stall();
        }
        proof {
            assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
            proofs::lemma_put_back(prepared, *block, None);
        }
    }

    /// The rest of `enter` once the run is over (`outcome`): hands back the block that `enter`
    /// prepared (`prepared`, whose state that a run may change `saved` holds) if the gate held the
    /// entry back or a machine check failed it, so that the guest didn't run, and leaves the rest
    /// to `finish` otherwise.
    fn conclude(
        &self,
        block: &mut Block,
        outcome: Result<run::Exit, run::NotRun>,
        saved: Saved,
        planned: Option<Injection>,
        Ghost(prepared): Ghost<Block>,
    ) -> (r: (ExitInfo, Ghost<model::ExitInfo>, Ghost<Gave>))
        requires
            !(outcome matches Err(run::NotRun::Failed(_))),
            run::spec::kept(prepared.vmcs, old(block).vmcs),
            outcome matches Ok(exit) && run::nmi_cut_short(exit.idt_vectoring_info) ==> old(
                block,
            ).vmcs.checked.guest.interruptibility & 8 == 0,
            outcome is Ok ==> old(block).vmcs.checked.guest.cr0 & prepared.vmcs.unchecked.cr0_mask
                == prepared.vmcs.checked.guest.cr0 & prepared.vmcs.unchecked.cr0_mask,
            outcome is Ok ==> old(block).vmcs.checked.guest.cr4 & prepared.vmcs.unchecked.cr4_mask
                == prepared.vmcs.checked.guest.cr4 & prepared.vmcs.unchecked.cr4_mask,
            *old(block) == (Block {
                vmcs: old(block).vmcs,
                spec_ctrl: old(block).spec_ctrl,
                ..prepared
            }),
            saved.guest == prepared.vmcs.checked.guest,
            saved.gprs == prepared.vmcs.gprs,
            saved.rsp == prepared.vmcs.unchecked.rsp,
            saved.sysenter_cs == prepared.vmcs.unchecked.guest_sysenter_cs,
            saved.soft == prepared.vmcs.soft,
            saved.spec_ctrl == prepared.spec_ctrl,
            planned == prepared.guest().injection,
            outcome matches Ok(e) ==> run::spec::read(e) && run::spec::read_back(
                old(block).vmcs,
                e,
            ),
            outcome matches Err(run::NotRun::Invalid) ==> spec::gave(
                *self,
                prepared,
                arbitrary(),
                Gave::Invalid(prepared.vmcs),
            ),
        ensures
            spec::took(r.2@, r.1@, r.0, *final(block)),
            spec::reached(r.2@) == (match outcome {
                Ok(exit) => Some(exit),
                Err(_) => None,
            }),
            spec::read_with(r.2@) matches Some(v) ==> v.checked.guest == old(
                block,
            ).vmcs.checked.guest && v.unchecked == old(block).vmcs.unchecked,
            r.0.exit is Unsupported ==> spec::gave(*self, *final(block), r.1@, r.2@),
            r.0.exit is CrAccess ==> fits(final(block).guest(), r.0.exit),
            spec::concluded(prepared, *final(block), r.0),
            spec::spec_ctrl_concluded(
                prepared.spec_ctrl,
                old(block).spec_ctrl,
                outcome,
                final(block).spec_ctrl,
                r.0.exit,
                r.2@,
            ),
            spec::soft_concluded(
                own(prepared.vmcs, prepared.child),
                own(old(block).vmcs, prepared.child),
                outcome,
                own(final(block).vmcs, prepared.child),
                r.0.exit,
                r.2@,
            ),
            spec::fields_concluded(
                prepared.guest(),
                old(block).vmcs,
                outcome,
                final(block).guest(),
                final(block).vmcs,
                r.0.interrupted,
                r.2@,
            ),
            self.spec_valid(final(block)),
            r.0.reports(r.1@),
            r.0.exit.described(r.1@),
    {
        proof {
            reveal(spec::soft_concluded);
            reveal(spec::fields_concluded);
            reveal(spec::took);
        }
        let ghost entered = *block;
        // A machine check failed the entry (basic reason 41 with bit 31): the guest didn't run,
        // the VMCS keeps its launch state, and what the exit saved is stale but for the exit
        // reason (§29.8).
        let checked_out = match outcome {
            Ok(exit) => exit.reason == 0x8000_0029,
            Err(_) => false,
        };
        // Nor does a gated entry run the guest, or deliver anything.
        let gated = matches!(outcome, Err(run::NotRun::Gated));
        if checked_out || gated {
            // The injection that the entry planned is still pending, and goes first at the next
            // entry.
            self.hold(block, &saved, Ghost(prepared));
            let (exit, reason) = if gated {
                (Exit::Gated, 0)
            } else {
                (Exit::MachineCheck { entry: true }, 0x8000_0029)
            };
            let info = ExitInfo { exit, insn_len: cut_len(planned), interrupted: planned, reason };
            let ghost held = match outcome {
                Ok(exit) => Gave::Decoded(exit, entered.vmcs),
                Err(_) => Gave::Held,
            };
            proof {
                let ghost d = prepared.guest().reg(Reg::DebugCtl);
                assert(d & !d == 0) by (bit_vector);
                lemma_report(info);
            }
            return (info, Ghost(info.report()), Ghost(held));
        }
        self.finish(block, outcome, saved, planned, Ghost(prepared))
    }

    /// The rest of `conclude` once the guest ran, or the shadow failed the checks so that it
    /// didn't: decodes the exit and checks the state that it saved (`take`), and hands back the
    /// block with that state if it passes and keeps what a child's run keeps (`child_kept`), or
    /// with the state that `enter` prepared (`prepared`, whose state that a run may change `saved`
    /// holds, and whose injection `planned` is) otherwise (`restore`).
    fn finish(
        &self,
        block: &mut Block,
        outcome: Result<run::Exit, run::NotRun>,
        saved: Saved,
        planned: Option<Injection>,
        Ghost(prepared): Ghost<Block>,
    ) -> (r: (ExitInfo, Ghost<model::ExitInfo>, Ghost<Gave>))
        requires
            !(outcome matches Err(run::NotRun::Failed(_))),
            !(outcome matches Err(run::NotRun::Gated)),
            !(outcome matches Ok(exit) && exit.reason == 0x8000_0029),
            run::spec::kept(prepared.vmcs, old(block).vmcs),
            outcome matches Ok(exit) && run::nmi_cut_short(exit.idt_vectoring_info) ==> old(
                block,
            ).vmcs.checked.guest.interruptibility & 8 == 0,
            outcome is Ok ==> old(block).vmcs.checked.guest.cr0 & prepared.vmcs.unchecked.cr0_mask
                == prepared.vmcs.checked.guest.cr0 & prepared.vmcs.unchecked.cr0_mask,
            outcome is Ok ==> old(block).vmcs.checked.guest.cr4 & prepared.vmcs.unchecked.cr4_mask
                == prepared.vmcs.checked.guest.cr4 & prepared.vmcs.unchecked.cr4_mask,
            *old(block) == (Block {
                vmcs: old(block).vmcs,
                spec_ctrl: old(block).spec_ctrl,
                ..prepared
            }),
            saved.guest == prepared.vmcs.checked.guest,
            saved.gprs == prepared.vmcs.gprs,
            saved.rsp == prepared.vmcs.unchecked.rsp,
            saved.sysenter_cs == prepared.vmcs.unchecked.guest_sysenter_cs,
            saved.soft == prepared.vmcs.soft,
            saved.spec_ctrl == prepared.spec_ctrl,
            planned == prepared.guest().injection,
            outcome matches Ok(e) ==> run::spec::read(e) && run::spec::read_back(
                old(block).vmcs,
                e,
            ),
            outcome matches Err(run::NotRun::Invalid) ==> spec::gave(
                *self,
                prepared,
                arbitrary(),
                Gave::Invalid(prepared.vmcs),
            ),
        ensures
            spec::took(r.2@, r.1@, r.0, *final(block)),
            spec::reached(r.2@) == (match outcome {
                Ok(exit) => Some(exit),
                Err(_) => None,
            }),
            spec::read_with(r.2@) matches Some(v) ==> v.checked.guest == old(
                block,
            ).vmcs.checked.guest && v.unchecked == old(block).vmcs.unchecked,
            r.0.exit is Unsupported ==> spec::gave(*self, *final(block), r.1@, r.2@),
            r.0.exit is CrAccess ==> fits(final(block).guest(), r.0.exit),
            spec::concluded(prepared, *final(block), r.0),
            spec::spec_ctrl_concluded(
                prepared.spec_ctrl,
                old(block).spec_ctrl,
                outcome,
                final(block).spec_ctrl,
                r.0.exit,
                r.2@,
            ),
            spec::soft_concluded(
                own(prepared.vmcs, prepared.child),
                own(old(block).vmcs, prepared.child),
                outcome,
                own(final(block).vmcs, prepared.child),
                r.0.exit,
                r.2@,
            ),
            spec::fields_concluded(
                prepared.guest(),
                old(block).vmcs,
                outcome,
                final(block).guest(),
                final(block).vmcs,
                r.0.interrupted,
                r.2@,
            ),
            self.spec_valid(final(block)),
            r.0.reports(r.1@),
            r.0.exit.described(r.1@),
    {
        proof {
            reveal(spec::soft_concluded);
            reveal(spec::fields_concluded);
            reveal(spec::gave);
        }
        let ghost entered = *block;
        block.vmcs.checked.controls.event = 0;
        block.vmcs.checked.controls.event_error_code = 0;
        block.vmcs.checked.controls.entry_instruction_length = 0;
        block.launched = true;
        proof {
            assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
        }
        let ghost post = *block;
        // The exit reason, which hv's exit statistics count: 0 if no exit reached the processor.
        let mut reason: u32 = 0;
        // hv-spec's report of the exit that reached the processor, if one did.
        let ghost mut report = arbitrary();
        // Why the entry gives up, if it does.
        let ghost mut gave = Gave::Invalid(prepared.vmcs);
        // The exit that reached the processor, if one did.
        let ghost mut raw = arbitrary();
        let decoded = match outcome {
            Ok(exit) => {
                reason = exit.reason;
                proof {
                    report = run::spec::report(exit);
                    gave = Gave::Decoded(exit, post.vmcs);
                    raw = exit;
                    proofs::lemma_read_back_kept(entered.vmcs, post.vmcs, exit);
                }
                let decoded = self.take(&exit, block);
                proof {
                    if decoded is None {
                        gave = Gave::Unfit(block.vmcs, block.spec_ctrl, raw);
                    }
                }
                decoded
            },
            Err(_) => None,
        };
        if let Some(info) = decoded {
            // A child's run gives its IA32_DEBUGCTL no bit, and neither halts it nor shuts it down
            // (hv-virt's `enter`): a state that breaks either goes back, as one that fails the
            // checks does.
            if !block.child || child_kept(&saved.guest, &block.vmcs.checked.guest) {
                proof {
                    proofs::lemma_kept_view(prepared, post);
                    if prepared.child {
                        proofs::lemma_child_kept(prepared, *block);
                    }
                    run::fields::lemma_same(entered.vmcs, post.vmcs);
                    run::fields::lemma_same_trans(entered.vmcs, post.vmcs, block.vmcs);
                }
                return (info, Ghost(report), Ghost(gave));
            }
            proof {
                gave = Gave::Unkept(saved.guest, block.vmcs.checked.guest, raw);
            }
        }
        let ghost taken = *block;
        let info = self.restore(block, saved, planned, reason, Ghost(prepared), Ghost(entered));
        proof {
            lemma_report(info);
            proofs::lemma_put_back(prepared, *block, planned);
            proofs::lemma_took_put_back(gave, info.report(), info, *block);
            if let Gave::Unfit(v, s, _) = gave {
                assert(Block { vmcs: v, spec_ctrl: s, ..*block } == taken);
            }
        }
        (info, Ghost(info.report()), Ghost(gave))
    }

    /// Puts back the state that `enter` prepared (`prepared`, whose state that a run may change
    /// `saved` holds) in a block that `finish` took from `entered`: the shadow failed the checks,
    /// so the guest didn't run, or the state that its exit saved fails them, falls outside the form
    /// that hv-virt's view reads, or breaks what a child's run keeps. All that a run may change
    /// comes back, as `hold` puts it back: the checked guest-state fields, the general registers,
    /// RSP, IA32_SYSENTER_CS, the soft registers (CR2, DR0 to DR3, and DR6), and IA32_SPEC_CTRL.
    /// A child's soft registers are all in its shadow; the root's own stay in the processor, as
    /// the run left them, and its shadow holds only what hv set (`Vmcs::soft`), which comes back.
    /// What the entry itself did stays: the block is launched, hv's writes of soft registers are
    /// loaded (`Vmcs::soft_set`), and the planned injection (`planned`) is out of the controls. The
    /// exit reports that injection as interrupted, for hv to deliver again, with NMIs unblocked
    /// where it's an NMI, whose handler doesn't run yet (`spec::unblocked`), as hv-svm's put-back
    /// does. The exit is unsupported, with reason `u32::MAX`. hv's statistics count `reason`
    /// instead: the processor's exit reason, or 0 where the shadow failed the checks, so that no
    /// exit reached it.
    fn restore(
        &self,
        block: &mut Block,
        saved: Saved,
        planned: Option<Injection>,
        reason: u32,
        Ghost(prepared): Ghost<Block>,
        Ghost(entered): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            run::spec::kept(prepared.vmcs, entered.vmcs),
            entered == (Block { vmcs: entered.vmcs, spec_ctrl: entered.spec_ctrl, ..prepared }),
            *old(block) == (Block {
                vmcs: Vmcs {
                    checked: vmcs::Checked {
                        controls: VmcsControls {
                            event: 0,
                            event_error_code: 0,
                            entry_instruction_length: 0,
                            ..entered.vmcs.checked.controls
                        },
                        guest: old(block).vmcs.checked.guest,
                        ..entered.vmcs.checked
                    },
                    ..entered.vmcs
                },
                launched: true,
                ..entered
            }),
            saved.guest == prepared.vmcs.checked.guest,
            saved.gprs == prepared.vmcs.gprs,
            saved.rsp == prepared.vmcs.unchecked.rsp,
            saved.sysenter_cs == prepared.vmcs.unchecked.guest_sysenter_cs,
            saved.soft == prepared.vmcs.soft,
            saved.spec_ctrl == prepared.spec_ctrl,
            planned == prepared.guest().injection,
        ensures
            *final(block) == (Block {
                vmcs: Vmcs {
                    checked: vmcs::Checked {
                        controls: VmcsControls {
                            event: 0,
                            event_error_code: 0,
                            entry_instruction_length: 0,
                            ..prepared.vmcs.checked.controls
                        },
                        guest: spec::unblocked(prepared.vmcs.checked.guest, planned),
                        ..prepared.vmcs.checked
                    },
                    soft_set: old(block).vmcs.soft_set,
                    launched: old(block).vmcs.launched,
                    ..prepared.vmcs
                },
                launched: true,
                ..prepared
            }),
            info == (ExitInfo {
                exit: Exit::Unsupported { reason: u32::MAX },
                insn_len: hv_virt::event::spec::cut_len(planned),
                interrupted: planned,
                reason,
            }),
            spec::concluded(prepared, *final(block), info),
            self.spec_valid(final(block)),
    {
        block.vmcs.checked.guest = saved.guest;
        if let Some(Injection::Nmi) = planned {
            let intr = block.vmcs.checked.guest.interruptibility;
            block.vmcs.checked.guest.interruptibility = intr & !8;
        }
        block.vmcs.gprs = saved.gprs;
        block.vmcs.unchecked.rsp = saved.rsp;
        block.vmcs.unchecked.guest_sysenter_cs = saved.sysenter_cs;
        block.vmcs.soft = saved.soft;
        block.spec_ctrl = saved.spec_ctrl;
        if !self.passes(block) {
            stall();
        }
        proof {
            proofs::lemma_unblocked(prepared.vmcs.checked.guest, planned);
            proofs::lemma_kept_view(prepared, *block);
            let ghost d = prepared.vmcs.checked.guest.debugctl;
            assert(d & !d == 0) by (bit_vector);
            proofs::lemma_child_kept(prepared, *block);
        }
        ExitInfo {
            exit: Exit::Unsupported { reason: u32::MAX },
            insn_len: cut_len(planned),
            interrupted: planned,
            reason,
        }
    }

    /// Decodes the exit that `raw` describes (`exits::decode`), and puts the guest state that it
    /// saved in the form that hv-virt's view reads (`block::canonicalize`), which leaves the view as
    /// it was: `None` if that state isn't canonical, or fails the entry checks here. VMREADs gave
    /// both, and the exit isn't a machine check that failed the entry.
    fn take(&self, raw: &run::Exit, block: &mut Block) -> (r: Option<ExitInfo>)
        requires
            raw.reason != 0x8000_0029,
            run::spec::read(*raw),
            run::spec::read_back(old(block).vmcs, *raw),
        ensures
            final(block).vmcs.checked.controls == old(block).vmcs.checked.controls,
            final(block).vmcs.checked.host == old(block).vmcs.checked.host,
            *final(block) == (Block {
                vmcs: Vmcs { checked: final(block).vmcs.checked, ..old(block).vmcs },
                ..*old(block)
            }),
            r matches Some(info) ==> {
                &&& final(block).guest() == old(block).guest()
                &&& run::fields::same(old(block).vmcs, final(block).vmcs)
                &&& self.spec_valid(final(block))
                &&& crate::block::spec::canonical_guest(final(block).vmcs.checked.guest)
                &&& info.wf()
                &&& old(block).guest().allows_exit(info.exit)
                &&& info.exit.entered()
                &&& info.interrupted == Some(Injection::Nmi) ==> run::nmi_cut_short(
                    raw.idt_vectoring_info,
                )
                &&& len_fits(info.interrupted)
                &&& info.reports(run::spec::report(*raw))
                &&& info.exit.described(run::spec::report(*raw))
                &&& spec::took(
                    Gave::Decoded(*raw, old(block).vmcs),
                    run::spec::report(*raw),
                    info,
                    *final(block),
                )
                &&& info.exit is Unsupported ==> spec::gave(
                    *self,
                    *final(block),
                    run::spec::report(*raw),
                    Gave::Decoded(*raw, old(block).vmcs),
                )
            },
            r is None ==> !(crate::block::spec::canonical_guest(final(block).vmcs.checked.guest)
                && self.spec_valid(final(block))),
    {
        let info = exits::decode(raw, block);
        let ghost decoded = *block;
        proof {
            reveal(spec::gave);
            reveal(spec::took);
            assert(run::spec::reported(*raw, run::spec::report(*raw)));
        }
        if crate::block::canonicalize(&mut block.vmcs.checked.guest) && self.passes(block) {
            proof {
                assert(block.guest().regs =~= decoded.guest().regs);
                run::fields::lemma_canonicalized(decoded.vmcs, block.vmcs);
                let read = Block { vmcs: decoded.vmcs, ..*block };
                assert(read.guest().regs =~= decoded.guest().regs);
            }
            Some(info)
        } else {
            None
        }
    }

    /// Keeps what `enter` knows of the exit (`ran`) with which it ends unsupported (`r`), which the
    /// decoder took as `info` before `exits::confirm_cr`, for hv's log (`refused`), or `None` where
    /// it ends otherwise, or no exit reached the processor. A put-back reports reason `u32::MAX`.
    fn keep_refused(&mut self, ran: Result<run::Exit, run::NotRun>, info: &ExitInfo, r: &ExitInfo)
        ensures
            *final(self) == (Cpu { refused: final(self).refused, ..*old(self) }),
            final(self).spec_gave_up_on() == (if r.exit is Unsupported {
                match ran {
                    Ok(exit) => run::spec::acted_on(exit),
                    Err(_) => None,
                }
            } else {
                None
            }),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.refused = match (ran, r.exit) {
            (Ok(exit), Exit::Unsupported { reason }) => {
                // Only a put-back reports `u32::MAX`: the processor keeps the exit reason's bit
                // 30 and bits 26:16 clear, so no reason it reports is `u32::MAX`.
                let why = if reason == u32::MAX {
                    refused::Refusal::PutBack
                } else if matches!(info.exit, Exit::CrAccess { .. }) {
                    refused::Refusal::Cr
                } else {
                    refused::Refusal::Reported
                };
                let instruction_info = match run::instruction_info(&self.hold.core) {
                    Ok(v) => Some(v as u32),
                    Err(_) => None,
                };
                Some(refused::Refused { why, exit, instruction_info })
            },
            _ => None,
        };
    }

    /// Keeps hv-spec's report (`report`) of the exit with which `enter` ends (`r`) in `block`, how
    /// the processor took it (`spec::took`), and why it's unsupported, if it is (`spec::gave`): the
    /// reason (`gave`) that `conclude` gave of exit `info`, on this processor before it kept its
    /// refusal (`cpu`), or that hv refuses the access to a control register that `info` is
    /// (`exits::confirm_cr`).
    fn keep_exit(
        &self,
        block: &mut Block,
        report: Ghost<model::ExitInfo>,
        gave: Ghost<Gave>,
        info: &ExitInfo,
        r: &ExitInfo,
        Ghost(cpu): Ghost<Cpu>,
    )
        requires
            *self == (Cpu { refused: self.refused, ..cpu }),
            self.spec_gave_up_on() == spec::gave_up_on(gave@, r.exit),
            info.wf(),
            info.exit is Unsupported ==> spec::gave(cpu, *old(block), report@, gave@),
            info.exit is CrAccess ==> fits(old(block).guest(), info.exit),
            info.exit.described(report@),
            spec::took(gave@, report@, *info, *old(block)),
            *r == *info || (info.exit is CrAccess && !old(block).guest().cr_exit_ok(info.exit) && *r
                == (ExitInfo { exit: Exit::Unsupported { reason: info.reason }, ..*info })),
        ensures
            spec::took(final(block).gave@, final(block).exit_report@, *r, *final(block)),
            spec::said(final(block).gave@, r.exit, self.spec_gave_up_on()),
            spec::same_end(gave@, final(block).gave@),
            *final(block) == (Block {
                exit_report: final(block).exit_report,
                gave: final(block).gave,
                ..*old(block)
            }),
            final(block).exit_report == report,
            r.exit is Unsupported ==> spec::gave(
                *self,
                *final(block),
                final(block).exit_report@,
                final(block).gave@,
            ),
    {
        block.exit_report = report;
        block.gave = gave;
        if matches!(r.exit, Exit::Unsupported { .. })
            && !matches!(info.exit, Exit::Unsupported { .. }) {
            let ghost (raw, v) = match gave@ {
                Gave::Decoded(raw, v) => (raw, v),
                _ => arbitrary(),
            };
            block.gave = Ghost(Gave::Refused(info.exit, raw, v));
        }
        proof {
            proofs::lemma_gave(cpu, *old(block), *self, *block, report@, gave@, *info, *r);
            proofs::lemma_took(*old(block), *block, report@, gave@, *info, *r);
            proofs::lemma_said(*old(block), gave@, report@, *info, r.exit, block.gave@);
        }
    }

    /// Ends an entry with exit `info`, which `conclude` gave after a run with outcome `ran`. hv takes
    /// an access to a control register only if it's one that exits (`exits::confirm_cr`), and
    /// otherwise ends the entry unsupported. The processor keeps what hv's log says of an unsupported
    /// exit (`keep_refused`), and the block hv-spec's report of the exit, `report`, and how the entry
    /// ended, `gave` (`keep_exit`). It's a function of its own, so that `enter`'s query doesn't carry
    /// the terms of these steps, which made it costly.
    fn end_entry(
        &mut self,
        block: &mut Block,
        ran: Result<run::Exit, run::NotRun>,
        info: ExitInfo,
        report: Ghost<model::ExitInfo>,
        gave: Ghost<Gave>,
    ) -> (r: ExitInfo)
        requires
            info.wf(),
            info.reports(report@),
            info.exit.described(report@),
            info.exit is CrAccess ==> fits(old(block).guest(), info.exit),
            info.exit is Unsupported ==> spec::gave(*old(self), *old(block), report@, gave@),
            spec::took(gave@, report@, info, *old(block)),
            spec::reached(gave@) == (match ran {
                Ok(exit) => Some(exit),
                Err(_) => None,
            }),
        ensures
            *final(self) == (Cpu { refused: final(self).refused, ..*old(self) }),
            final(self).spec_gave_up_on() is Some ==> r.exit is Unsupported,
            *final(block) == (Block {
                exit_report: final(block).exit_report,
                gave: final(block).gave,
                ..*old(block)
            }),
            final(block).guest() == old(block).guest(),
            final(block).guest().cr_exit_ok(r.exit),
            r == (ExitInfo { exit: r.exit, ..info }),
            r.exit == info.exit || r.exit is Unsupported && info.exit is CrAccess,
            spec::same_end(gave@, final(block).gave@),
            r.wf(),
            r.reports(final(block).exit_report@),
            r.exit.described(final(block).exit_report@),
            r.exit is Unsupported ==> spec::gave(
                *final(self),
                *final(block),
                final(block).exit_report@,
                final(block).gave@,
            ),
            spec::took(final(block).gave@, final(block).exit_report@, r, *final(block)),
            spec::said(final(block).gave@, r.exit, final(self).spec_gave_up_on()),
    {
        // The decoder checked the controls; an access to CR0 or CR4 must also be one that exits.
        let r = exits::confirm_cr(info, block);
        let ghost cpu = *self;
        self.keep_refused(ran, &info, &r);
        self.keep_exit(block, report, gave, &info, &r, Ghost(cpu));
        proof {
            assert(block.guest().regs =~= old(block).guest().regs);
        }
        r
    }
}

impl Processor for Cpu {
    type Block = Block;

    type EntryCaps = VmxCaps;

    open spec fn cpu(&self) -> nat {
        self.id()
    }

    open spec fn caps(&self) -> Shared {
        self.spec_shared()
    }

    open spec fn entry_caps(&self) -> VmxCaps {
        self.spec_entry_caps()
    }

    open spec fn current(&self) -> Option<u64> {
        self.spec_current()
    }

    /// The EPT roots (EP4TAs) under which the processor may cache guest-physical or combined
    /// translations: none once it's in VMX operation (`cpu::enter`), then each block that it
    /// entered and that no INVEPT dropped since. An EPT root is a block's nested root: a block
    /// whose nested root isn't page-aligned never enters (`vmcs::adopt`).
    open spec fn cached(&self) -> Set<u64> {
        self.spec_cached()
    }

    /// The VP tags under which the processor may cache combined translations: none once it's in
    /// VMX operation (`cpu::enter`, whose INVEPT drops them for every VPID), then each block that
    /// it entered and that no INVVPID or INVEPT all-context dropped since. A block's VPID is its
    /// VP tag, or 0000H, which fails the entry checks, for a tag beyond 16 bits (`vmcs::adopt`).
    /// hv-hwspec's `tlb::proofs::lemma_fill_keeps_within` and its neighbors show the update.
    open spec fn linear(&self) -> Set<u64> {
        self.spec_linear()
    }

    type Run = run::Run;

    open spec fn runs(&self) -> Seq<run::Run> {
        self.spec_runs()
    }

    open spec fn found(e: run::Run, r: HwReg) -> int {
        (e.found)(r)
    }

    open spec fn left(e: run::Run, r: HwReg) -> int {
        (e.left)(r)
    }

    /// Whether hv switches IA32_SPEC_CTRL (`Mitigations::spec_ctrl`).
    type On = bool;

    open spec fn runs_on(&self) -> bool {
        self.spec_mitigations().spec_ctrl is Some
    }

    open spec fn switches_spec_ctrl(on: bool) -> bool {
        on
    }

    open spec fn exact(on: bool, r: HwReg) -> bool {
        fields::exact(on, r)
    }

    /// Always: a VM entry loads what the VMCS holds, and hv-vmx's code what the shadow does.
    open spec fn loads(on: bool, g: Guest, r: HwReg) -> bool {
        true
    }

    /// Never: `enter` makes one run at most.
    open spec fn goes_on(on: bool, e: run::Run, f: run::Run) -> bool {
        false
    }

    open spec fn takes(on: bool, e: run::Run, g: Guest) -> bool {
        fields::takes(on, e, g)
    }

    proof fn lemma_exact(on: bool, g: Guest, r: HwReg) {
    }

    /// `enter`'s own contracts on the registers that hv-vmx's code and the VM transitions switch, with
    /// what each run is of (`spec::entry_ran`).
    open spec fn own(&self, cpu: &Self, before: &Block, after: &Block, info: ExitInfo) -> bool {
        &&& self.runs_on() == cpu.runs_on()
        &&& spec::entry_ran(*cpu, *before, *self, *after, info.exit)
        &&& spec::soft_switched(*cpu, *before, *self, *after, info.exit)
        &&& spec::fields_switched(*cpu, *before, *self, *after, info.interrupted)
        &&& ran(before.guest(), after.guest())
    }

    proof fn lemma_own(&self, cpu: &Self, before: &Block, after: &Block, info: ExitInfo) {
        proofs::lemma_own(self.runs_on(), *cpu, *before, *self, *after, info);
    }

    proof fn lemma_held(on: bool, g: Guest, h: Guest, r: HwReg) {
        proofs::lemma_same_due(g, h, r);
    }

    open spec fn passes(&self, cpu: &Self, before: Held, after: Held) -> bool {
        run::soft_spec::passes(cpu.spec_runs(), self.spec_runs(), before, after)
    }

    proof fn lemma_passes(&self, cpu: &Self, before: Held, after: Held) {
        reveal(run::soft_spec::passes);
    }

    /// Always: a VMX guest runs IRET natively, and the processor tracks NMI blocking itself, which
    /// hv reads from the VMCS's interruptibility state at each exit.
    open spec fn iret_ran(&self) -> bool {
        true
    }

    /// What the exit is that the processor keeps of an entry that ended unsupported (`refused`).
    open spec fn gave_up_on(&self) -> Option<GivenUp> {
        self.spec_gave_up_on()
    }

    fn given_up(&self) -> Option<GivenUp> {
        match &self.refused {
            Some(refused) => exits::acted_on(&refused.exit),
            None => None,
        }
    }

    open spec fn valid(&self, block: &Block) -> bool {
        self.spec_valid(block)
    }

    /// As the block records how `enter` ended the entry (`spec::took`), with an NMI's and a machine
    /// check's exit reported as one, or given up (`spec::said`).
    open spec fn took(&self, before: &Block, after: &Block, info: ExitInfo) -> bool {
        &&& spec::took(after.spec_gave(), after.exit_report(), info, *after)
        &&& spec::said(after.spec_gave(), info.exit, self.spec_gave_up_on())
    }

    /// The reason that the block records (`spec::gave`).
    open spec fn gave_up(&self, before: &Block, after: &Block, info: ExitInfo) -> bool {
        spec::gave(*self, *after, after.exit_report(), after.spec_gave())
    }

    open spec fn apic_unvirtualized(&self, block: &Block) -> bool {
        self.spec_apic_unvirtualized(block)
    }

    proof fn lemma_apic_unvirtualized(&self, block: &Block) {
        if self.inv() {
            proofs::lemma_apic_unvirtualized(self.entry_controls(block));
        }
    }

    open spec fn accepts(caps: VmxCaps, s: GuestState) -> bool {
        spec::accepts(caps, s)
    }

    /// VMX's checks read CR3 alike in every mode (§29.3.1.1).
    open spec fn cr3_narrow() -> bool {
        false
    }

    proof fn lemma_cr0_switch(&self, s: GuestState, t: GuestState) {
        if crate::caps::spec::requirements_met(self.caps@) {
            proofs::lemma_cr0_switch(self.caps@, s, t);
        } else {
            reveal(spec::accepts);
        }
    }

    open spec fn controls_ok(&self, block: &Block) -> bool {
        self.spec_controls_ok(block)
    }

    proof fn lemma_valid_splits(&self, block: &Block) {
        if self.inv() {
            proofs::lemma_valid_splits(self.caps@, self.host, *block);
        }
    }

    proof fn lemma_controls_ok(&self, block: &Block) {
        if self.inv() {
            proofs::lemma_controls_ok(
                self.caps@,
                self.caps.spec_keyid_bits(),
                self.caps.spec_hypervisor(),
                self.shared,
                self.host,
                *block,
            );
        }
    }

    fn capabilities(&self) -> (caps: Shared) {
        self.shared
    }

    fn spec_ctrl_switched(&self) -> (b: bool) {
        self.mitigations.spec_ctrl.is_some()
    }

    fn check(&self, block: &Block) -> (ok: bool) {
        self.passes(block)
    }

    /// A block that isn't active anywhere is cleared first, which a VMCS region needs before its
    /// first VMPTRLD (SDM Vol. 3C §27.11.3) and which leaves it clear, as hv-virt's placement says.
    fn load(&mut self, block: &mut Block)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            spec::soft_kept(*old(self), *old(block), *final(self), *final(block)),
    {
        proof {
            use_type_invariant(&*self);
        }
        let region = block.region.base;
        if block.region.cpu.is_none() {
            // SAFETY: the block's region is a VMCS region of hv's, active nowhere, which the
            // hardware owns (`VmcsRegion::new`).
            if unsafe { clear_region(&mut self.hold, &mut block.region) }.is_err() {
                stall();
            }
            block.vmcs.launched = false;
        }
        // SAFETY: the region is a VMCS region of hv's, inactive or active on this processor.

        if unsafe { load_region(&mut self.hold, &mut block.region) }.is_err() {
            stall();
        }
        self.current = Some(region);
        proof {
            assert(block.guest().regs =~= old(block).guest().regs);
        }
    }

    fn clear(&mut self, block: &mut Block)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            spec::soft_kept(*old(self), *old(block), *final(self), *final(block)),
    {
        proof {
            use_type_invariant(&*self);
        }
        let region = block.region.base;
        // SAFETY: the block's region is a VMCS region of hv's, active on this processor.
        if unsafe { clear_region(&mut self.hold, &mut block.region) }.is_err() {
            stall();
        }
        block.vmcs.launched = false;
        block.launched = false;
        if self.current == Some(region) {
            self.current = None;
        }
        proof {
            assert(block.guest().regs =~= old(block).guest().regs);
        }
    }

    #[verifier::spinoff_prover]
    fn enter(
        &mut self,
        block: &mut Block,
        check: Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
    ) -> (info: ExitInfo)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            spec::entry_ran(*old(self), *old(block), *final(self), *final(block), info.exit),
            spec::fields_switched(
                *old(self),
                *old(block),
                *final(self),
                *final(block),
                info.interrupted,
            ),
            spec::recorded(*old(self), *final(self), *final(block)),
            spec::soft_switched(*old(self), *old(block), *final(self), *final(block), info.exit),
            // An unsupported exit has its reason (`spec::gave`), which the block keeps.
            info.exit is Unsupported ==> spec::gave(
                *final(self),
                *final(block),
                final(block).exit_report(),
                final(block).spec_gave(),
            ),
    {
        proof {
            use_type_invariant(&*self);
            self.cached.borrow_mut().enter(block.guest().nested_root, block.guest().vp_tag);
        }
        let ghost entered = block.vmcs.checked.controls;
        self.ready(block);
        proof {
            proofs::exits::lemma_bitmaps_on(*self, *old(block));
            proofs::exits::lemma_interrupts_exit(*self, *old(block));
        }
        let ghost prepared = *block;
        let saved = save(block);
        let controls = &block.vmcs.checked.controls;
        let planned = view::injection(
            controls.event,
            controls.event_error_code,
            controls.entry_instruction_length,
        );
        let ghost entering = *self;
        let ran = self.run(block, check, held);
        let ghost (left, after) = (*self, *block);
        let (info, report, gave) = self.conclude(block, ran, saved, planned, Ghost(prepared));
        proof {
            proofs::lemma_adopted_again(
                self.caps@,
                entered,
                block.vmcs.checked.controls,
                block.nested_root,
                block.vp_tag,
                !block.child,
                old(block).vmcs.checked.guest.efer,
            );
        }
        let r = self.end_entry(block, ran, info, report, gave);
        proof {
            proofs::lemma_soft_switched(
                *old(self),
                *old(block),
                *self,
                *block,
                prepared,
                after,
                ran,
                info.exit,
                r.exit,
                gave@,
            );
            proofs::lemma_entry_ran(
                *old(self),
                *old(block),
                entering,
                prepared,
                left,
                after,
                *self,
                *block,
                ran,
                info.exit,
                r,
                gave@,
            );
        }
        r
    }

    /// The INVEPT or INVVPID that drops what `f` names (`cached::flush`). A processor on which it
    /// fails stops there.
    fn flush(&mut self, f: Flush)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            cached::executed(f),
            spec::soft_held(*old(self), *final(self)),
    {
        proof {
            use_type_invariant(&*self);
        }
        if cached::flush(&self.hold.core, Tracked(self.cached.borrow_mut()), f).is_err() {
            stall();
        }
    }
}

} // verus!
