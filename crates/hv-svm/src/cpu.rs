// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SVM on the processor that runs this code (§15.4), through hv-intrinsics' trusted wrappers:
//! reading what capability discovery needs, and enabling SVM, with EFER.SVME and the processor's
//! host save area, where VMRUN saves hv's state and #VMEXIT restores it from (§15.30.4), and with
//! VM_CR.R_INIT, which turns an INIT into an exception rather than a reset (§15.30.1), and
//! IA32_DEBUGCTL at 0; and keeping A20 masking off (`disable_a20_masking`). The processor also
//! keeps the mitigations of speculative-execution attacks that hv's policy chose for it, from which
//! it makes each run's `Switch` for the VMRUN trampoline, and its guest ASIDs (`asid`), with the
//! cell through which hv's NMI handler asks it for a flush of every ASID. It executes CLGI, VMSAVE,
//! and VMRUN through its hold on the hardware (hv-intrinsics' `machine::Core`), with the hardware's
//! receipt for its host save area and the claim on its host VMCB.

use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use hv_guest::regs::Features;
#[cfg(verus_keep_ghost)]
use hv_hwspec::linear;
use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_only)]
use hv_hwspec::svm::exit::VMEXIT_INVALID;
use hv_intrinsics::cpu::cpuid;
use hv_intrinsics::hardware::SvmControls;
#[cfg(verus_only)]
use hv_intrinsics::hardware::machine::svm_interrupts_ready;
use hv_intrinsics::hardware::machine::{Claim, Core, Receipt};
#[cfg(verus_only)]
use hv_intrinsics::hardware::{PAGE, Purpose, physical};
use hv_intrinsics::msr;
use hv_intrinsics::svm::{Entry, Gprs, Kick, Switch};
use hv_virt::flush::{Flush, Refreshed};
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use hv_virt::held::Held;
use vstd::prelude::*;
use vstd::raw_ptr::PointsToRaw;

#[cfg(verus_only)]
use crate::asid::Slot;
use crate::asid::{Assigned, Pool, Tag};
use crate::bits::bit;
use crate::caps::{Caps, Missing, Raw, discover};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The MSRs that hv reads or writes here (APM Vol. 2 Appendix A).
const EFER: u32 = 0xc000_0080;

const SYSCFG: u32 = 0xc001_0010;

const VM_CR: u32 = 0xc001_0114;

const IA32_SPEC_CTRL: u32 = 0x48;

const IA32_DEBUGCTL: u32 = 0x1d9;

/// EFER.SVME (bit 12), which enables the SVM instructions (§15.4).
const SVME: u64 = 0x1000;

/// VM_CR.R_INIT (bit 1), which turns an INIT into a security exception, #SX, once GIF is set
/// (§15.30.1, §15.21.8).
const R_INIT: u64 = 0x2;

/// VM_CR.DIS_A20M (bit 2), which disables A20 masking (§15.30.1).
const DIS_A20M: u64 = 0x4;

/// CPUID Fn0000_0001_ECX[31], which a hypervisor sets for its guests, and which hardware leaves
/// clear.
const HYPERVISOR: u32 = 1 << 31;

/// Why a processor can't run guests under SVM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unusable {
    /// It lacks what hv needs from SVM.
    Missing(Missing),
    /// VM_HSAVE_PA wouldn't take the host save area's address: it isn't 4-KByte aligned, or it lies
    /// at or above the maximum physical address (§15.30.4).
    HostSave,
    /// VM_CR.R_INIT doesn't read back set on a processor that no hypervisor runs, so an INIT would
    /// reset it instead of raising #SX (§15.30.1).
    RInit,
}

/// A host save area: a 4-KByte frame that only the processor reads and writes, in a format of its
/// own, once VM_HSAVE_PA points at it.
#[repr(C, align(4096))]
pub struct HostSave(pub [u8; 4096]);

/// The mitigations of speculative-execution attacks around this processor's guest runs, which
/// hv's policy chose for it (`Cpu::set_mitigations`). The ones for children apply only to child
/// blocks: hv trusts the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mitigations {
    /// hv's IA32_SPEC_CTRL, which the processor holds whenever hv runs: every entry loads the
    /// guest's value instead, unless it's the same, and every exit saves the guest's and loads
    /// hv's again. `None` where hv leaves the MSR alone.
    pub spec_ctrl: Option<u64>,
    /// Before a child's entry, divide 0 by 1 (AMD's DIV0 erratum).
    pub clear_divider: bool,
    /// Last before a child's entry, overwrite the processor's buffers (VERW).
    pub verw: bool,
    /// After a child's exit, fill the return stack buffer with entries that lead to speculation
    /// barriers.
    pub fill_rsb: bool,
    /// After a child's exit, flush the indirect branch predictors (IBPB).
    pub ibpb: bool,
    /// The selector that VERW checks: one of hv's GDT's, a writable data segment's for speed.
    pub verw_selector: u16,
}

/// The mitigations that hv set for a processor (`Cpu::set_mitigations`), and how often it has set
/// them. So code that promises to keep this doesn't change the mitigations for a while either, such
/// as for the time of a run, and then put them back (T6).
pub ghost struct Setting {
    pub mitigations: Mitigations,
    pub times: nat,
}

/// A processor with SVM enabled: its hold on the hardware, its capabilities, the physical address
/// of its host save area, with the hardware's receipt for it, and of its host VMCB, with the claim
/// on it, the mitigations around its guest runs, none until hv's policy chooses them, its guest
/// ASIDs, the cell in which hv's NMI handler asks it for a flush of every ASID
/// (`take_flush_request`), whether VM_CR.R_INIT read back set (`r_init`), and its record of the
/// runs of guests that it made, to which each VMRUN itself adds its own (`Block::run_raw`).
pub struct Cpu {
    /// The processor's hold on the hardware (hv-intrinsics' `machine::Core`), through which it
    /// executes CLGI, VMSAVE, and VMRUN.
    // Private, as the receipt, the host VMCB, and the claim are, so that only this module's
    // methods execute those instructions.
    core: Core,
    pub(crate) caps: Caps,
    pub(crate) hsave: u64,
    /// The hardware's receipt for the host save area at `hsave`, which `enable` gave it.
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    hsave_receipt: Tracked<Receipt>,
    /// The physical address of the processor's host VMCB, in which `save_host` stores hv's state.
    host: u64,
    /// The claim on the host VMCB.
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    host_claim: Tracked<Claim>,
    // Private, as its count is, so that nothing outside this module changes either without
    // `set_mitigations`.
    mitigations: Mitigations,
    /// How often hv has set `mitigations` (`Setting::times`).
    times_set: Ghost<nat>,
    /// WRMSR's record of `set_mitigations`' last write of IA32_SPEC_CTRL here, which gave the MSR
    /// the value that `mitigations` has for it, if there's one.
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    written: Tracked<Option<msr::Written>>,
    /// WRMSR's record of `enable`'s write of IA32_DEBUGCTL here, hv's 0.
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    debugctl: Tracked<msr::Written>,
    pub(crate) asids: Pool,
    pub(crate) flush_request: &'static AtomicBool,
    pub(crate) r_init: bool,
    /// The runs of guests that the processor made (`Cpu::spec_runs`). Private too, so that nothing
    /// outside this module changes them but a VMRUN, by its own contract.
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    runs: Ghost<Seq<Run>>,
}

/// The permit for one VMRUN (T4), which the processor's steps before it fill in, each from the one
/// before:
/// - the check that what the processor caches is current (hv-virt's `Refreshed`), and then CLGI,
///   which make the permit (`Cpu::hold_events`);
/// - the take of the processor's request for a flush of every ASID, which the check, or an NMI since,
///   may have stored (`Cpu::take_flush_request`);
/// - what the processor's pool gives for the VMRUN (`Cpu::assign`), which uses up the take, and
///   whether that's a fresh ASID.
///
/// The VMRUN uses up the permit (`Block::run_raw`), so the next one needs all of them again. Until
/// then, the permit keeps the check, and with it the loan of the CPU's slot (hv-virt's `CheckSlot`).
/// It's processor `cpu`'s from its start, so all of its steps are that processor's.
pub tracked struct Permit<'a> {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    check: Refreshed<'a>,
    #[allow(dead_code)]
    ghost cpu: u32,
    #[allow(dead_code)]
    ghost taken: bool,
    #[allow(dead_code)]
    ghost given: Option<Assigned>,
    #[allow(dead_code)]
    ghost fresh: bool,
}

/// A run of a guest, whose exit the processor reported in the VMCB's control area, which is as the exit
/// left it: EXITCODE, EXITINFO1, EXITINFO2, EXITINTINFO, and the interrupt shadow among its fields.
pub type Run = hv_virt::processor::Run<hv_hwspec::svm::vmcb::Control>;

/// The registers of a guest that a processor holds: the ones that SVM's world switches move, and
/// the ones that hv's own code does around them.
pub ghost struct State {
    /// What VMRUN and VMLOAD load and #VMEXIT and VMSAVE save, in the VMCB's format, as hv-hwspec's
    /// `svm::state` writes a processor's guest state.
    pub vmcb: hv_hwspec::svm::vmcb::Vmcb,
    /// The general registers by number, but RAX and RSP, which are the VMCB's.
    pub gprs: Seq<u64>,
    /// DR0 to DR3.
    pub debug: Seq<u64>,
    /// IA32_SPEC_CTRL, where hv switches it. No guest reaches the MSR elsewhere (`On`).
    pub spec_ctrl: u64,
    /// IA32_DEBUGCTL.
    pub debugctl: u64,
}

/// A processor, as far as its guests' runs depend on it: its capabilities, and whether hv switches
/// IA32_SPEC_CTRL there (`Mitigations::spec_ctrl`), without which no guest reaches the MSR.
pub ghost struct On {
    pub caps: SvmCaps,
    pub spec_ctrl: bool,
}

/// A VMRUN that processor `cpu` made (T4), which only the VMRUN itself gives (`Block::run_raw`), and
/// which that processor's ASIDs hear of once (`Cpu::exited`): what it ran with, the code and the
/// EXITINFO2 with which it exited, hv-virt's view of the block that hv composed it from, and what its
/// guest found in the processor's registers as it entered, before any event that the VMRUN injects,
/// and left there as it exited (T6). And, as a whole, what hv handed over for the VMRUN and what it
/// got back, whatever the guest's mode has of it. And what the processor held, as the guest entered
/// and as it exited, in the registers that hv switches itself and hv-svm leaves alone
/// (`block::run::regs::spared`). No two processors are the same `cpu`: that's `enable`'s safety
/// condition, and hv's bring-up gives each its own index (docs/TRUSTED.md, "hv's SVM bring-up").
pub tracked struct Vmrun {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost cpu: u32,
    #[allow(dead_code)]
    ghost with: Assigned,
    #[allow(dead_code)]
    ghost code: u64,
    #[allow(dead_code)]
    ghost info2: u64,
    // Plain builds leave out `hv_virt::guest::spec`.
    #[cfg(verus_keep_ghost)]
    ghost guest: Guest,
    #[allow(dead_code)]
    ghost found: State,
    #[allow(dead_code)]
    ghost left: State,
    #[allow(dead_code)]
    ghost given: State,
    #[allow(dead_code)]
    ghost taken: State,
    #[allow(dead_code)]
    ghost had: Held,
    #[allow(dead_code)]
    ghost has: Held,
}

impl Cpu {
    /// The processor's guest ASIDs are always usable (`Pool::wf`), and ones that it has. And hv wrote
    /// the IA32_SPEC_CTRL that its mitigations have, if any, to the MSR (`set_mitigations`), and 0 to
    /// IA32_DEBUGCTL (`enable`). The hardware owns a page at `hsave` for a host save area, and the
    /// claim is on the host VMCB.
    #[verifier::type_invariant]
    pub closed spec fn inv(&self) -> bool {
        &&& self.asids.wf() && self.asids.spec_last() < self.caps@.nasid
        &&& spec::wrote(self.written@, self.mitigations.spec_ctrl)
        &&& spec::cleared(self.debugctl@)
        &&& self.hsave_receipt@.base() == self.hsave
        &&& self.hsave_receipt@.region().purpose == Purpose::HostSave
        &&& self.hsave_receipt@.region().size >= PAGE
        &&& self.host_claim@.vmcb() == self.host
    }

    /// WRMSR's record of `set_mitigations`' last write of IA32_SPEC_CTRL on the processor, in
    /// specifications.
    pub closed spec fn spec_written(&self) -> Option<msr::Written> {
        self.written@
    }

    /// WRMSR's record of `enable`'s write of IA32_DEBUGCTL on the processor, in specifications.
    pub closed spec fn spec_debugctl(&self) -> msr::Written {
        self.debugctl@
    }

    /// The processor's hold on the hardware, in specifications.
    pub closed spec fn spec_core(&self) -> Core {
        self.core
    }

    /// The processor's SVM capabilities, in specifications.
    pub closed spec fn spec_caps(&self) -> Caps {
        self.caps
    }

    /// The physical address of the processor's host save area, in specifications.
    pub closed spec fn spec_hsave(&self) -> u64 {
        self.hsave
    }

    /// The mitigations around the processor's guest runs, and how often hv has set them, in
    /// specifications.
    pub closed spec fn spec_mitigations(&self) -> Setting {
        Setting { mitigations: self.mitigations, times: self.times_set@ }
    }

    /// The processor, as far as its guests' runs depend on it.
    pub open spec fn on(&self) -> On {
        On {
            caps: self.spec_caps()@,
            spec_ctrl: self.spec_mitigations().mitigations.spec_ctrl is Some,
        }
    }

    /// hv's index of the processor, which no other has (`enable`).
    pub open spec fn id(&self) -> nat {
        self.spec_asids().spec_cpu() as nat
    }

    /// The processor's guest ASIDs, in specifications.
    pub closed spec fn spec_asids(&self) -> Pool {
        self.asids
    }

    /// The runs of guests that the processor has made, in their order (T6): with which view of its
    /// block hv entered each, what the guest found in its registers, and what it left there.
    pub closed spec fn spec_runs(&self) -> Seq<Run> {
        self.runs@
    }

    /// The processor is as `old` was, but for the runs that it has made since (`spec_runs`), and for
    /// its hold on the hardware, which is still this processor's: the same cell for its flush
    /// requests among the rest, in which hv's NMI handler may ask at any time.
    pub closed spec fn ran_since(&self, old: &Cpu) -> bool {
        &&& *self == (Cpu { runs: self.runs, core: self.core, ..*old })
        &&& self.core.cpu() == old.core.cpu()
    }

    /// What `ran_since` says of what hv's contracts read of a processor.
    pub proof fn lemma_ran_since(&self, old: &Cpu)
        requires
            self.ran_since(old),
        ensures
            self.spec_caps() == old.spec_caps(),
            self.spec_hsave() == old.spec_hsave(),
            self.spec_mitigations() == old.spec_mitigations(),
            self.spec_asids() == old.spec_asids(),
    {
    }

    /// hv's index of the processor, which its guest ASIDs are for (`enable`).
    pub fn index(&self) -> (index: u32)
        ensures
            index == self.spec_asids().spec_cpu(),
    {
        self.asids.cpu()
    }

    /// The processor's SVM capabilities.
    pub fn caps(&self) -> (caps: &Caps)
        ensures
            *caps == self.spec_caps(),
    {
        &self.caps
    }

    /// The physical address of the processor's host save area.
    pub fn hsave(&self) -> (pa: u64)
        ensures
            pa == self.spec_hsave(),
    {
        self.hsave
    }

    /// The mitigations around the processor's guest runs.
    pub fn mitigations(&self) -> (m: Mitigations)
        ensures
            m == self.spec_mitigations().mitigations,
    {
        self.mitigations
    }

    /// Whether VM_CR.R_INIT read back set once `enable` wrote it. It can read back clear only under
    /// a hypervisor, which may not model it, as QEMU's TCG doesn't: there, an INIT may reset the
    /// processor instead of raising #SX.
    pub fn r_init(&self) -> bool {
        self.r_init
    }

    /// Makes `m` the mitigations around the processor's guest runs, and loads hv's
    /// IA32_SPEC_CTRL, if `m` has one, which the processor then holds whenever hv runs.
    ///
    /// # Safety
    ///
    /// The processor supports what `m` turns on: IA32_SPEC_CTRL, which accepts `m.spec_ctrl` and
    /// every value that a guest can give it, and IA32_PRED_CMD for `m.ibpb`. Nothing else in hv
    /// changes IA32_SPEC_CTRL while `m.spec_ctrl` holds, or it restores the value that it found,
    /// as hv's NMI handler does. The trampoline runs a guest's value only while GIF holds NMIs
    /// back, so hv's NMI handler finds hv's.
    pub unsafe fn set_mitigations(&mut self, m: Mitigations)
        ensures
            final(self).spec_mitigations() == (Setting {
                mitigations: m,
                times: old(self).spec_mitigations().times + 1,
            }),
            spec::wrote(final(self).spec_written(), m.spec_ctrl),
            final(self).spec_caps() == old(self).spec_caps(),
            final(self).spec_hsave() == old(self).spec_hsave(),
            final(self).spec_asids() == old(self).spec_asids(),
            final(self).spec_runs() == old(self).spec_runs(),
    {
        proof {
            use_type_invariant(&*self);
        }
        if let Some(value) = m.spec_ctrl {
            // SAFETY: the caller guarantees that the MSR exists and accepts the value, which hv
            // runs with.
            let Tracked(w) = unsafe { msr::write(IA32_SPEC_CTRL, value) };
            // The old value goes before its record does.
            self.mitigations.spec_ctrl = None;
            self.written = Tracked(Some(w));
        }
        self.mitigations = m;
        self.times_set = Ghost(self.times_set@ + 1);
    }

    /// Stores hv's state that VMLOAD loads in the processor's host VMCB (VMSAVE), from which the
    /// trampoline loads it back after each #VMEXIT (`Block::run_raw`).
    ///
    /// # Safety
    ///
    /// `Core::vmsave`'s conditions: this processor runs it, so it has SVM enabled (`enable`).
    pub unsafe fn save_host(&self)
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        // SAFETY: the caller's, and the host VMCB is a 4-KByte-aligned page of hv's that only this
        // processor uses, as `enable`'s caller guaranteed.
        unsafe { self.core.vmsave(self.host, Tracked(self.host_claim.borrow())) };
    }

    /// Runs the guest of the VMCB at physical address `vmcb`, one of hv's VMCBs as `claim` says,
    /// whose controls are `controls`, through the trampoline (`Core::vmrun_guest`), with the
    /// processor's host save area, and hv's state loaded back from its host VMCB after the exit.
    /// The controls make the guest's NMIs and its writes of the x2APIC ICR exit, and its physical
    /// interrupts too if it's one of hv's children (`svm_interrupts_ready`). Only the files that
    /// docs/TRUSTED.md lists may use its name ("Restricted names"): hv's run path
    /// (`Block::run_raw`), which adds the guest's run to the processor's runs itself, and hv's SVM
    /// guest test.
    ///
    /// # Safety
    ///
    /// As for `Core::vmrun_guest`: the VMCB's controls are `controls`; hv keeps the tables at their
    /// nested root as one of its guests'; unless the TLB control is 01h, what the processor caches
    /// under the ASID came from walks of those tables since it last flushed them; as VMRUN reads
    /// the VMCB, `child` holds if that root is one of hv's children's, and the word of its MSR
    /// permission map that holds the bit for the guest's writes of the x2APIC ICR holds `icr`, in
    /// a frame of hv's guests' filters (`State::svm_vouched`); and `hardware::vmrun_guest`'s
    /// conditions hold, but for VM_HSAVE_PA and the host VMCB, which this `Cpu` keeps. This
    /// processor runs it, so VM_HSAVE_PA holds its host save area's address (`enable`), and its
    /// host VMCB holds hv's state as `save_host` stored it on this processor, which nothing else
    /// writes.
    #[allow(clippy::too_many_arguments, reason = "VMRUN's operands, and the claim and ghosts")]
    pub unsafe fn vmrun_guest(
        &mut self,
        gprs: &mut Gprs,
        vmcb: u64,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        kick: Option<&Kick<'_>>,
        Tracked(claim): Tracked<&Claim>,
        Ghost(controls): Ghost<SvmControls>,
        Ghost(child): Ghost<bool>,
        Ghost(icr): Ghost<u64>,
    ) -> (e: Entry)
        requires
            claim.vmcb() == vmcb,
            controls.nested,
            controls.asid != 0,
            svm_interrupts_ready(controls, child, icr),
        ensures
            final(self).ran_since(old(self)),
            final(self).spec_runs() == old(self).spec_runs(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let host = self.host;
        // SAFETY: the caller's. VM_HSAVE_PA holds the receipt's base, the host save area's
        // address, which `enable` wrote to it on this processor (`Core::set_host_save`), and the
        // host VMCB is the one at `host`.
        unsafe {
            self.core.vmrun_guest(
                gprs,
                vmcb,
                host,
                gate,
                switch,
                kick,
                Tracked(claim),
                Ghost(controls),
                Tracked(self.hsave_receipt.borrow()),
                Ghost(child),
                Ghost(icr),
            )
        }
    }

    /// Holds NMIs, interrupts, INIT, and SMIs back until the VMRUN (CLGI), once its check has come,
    /// `check`, and returns the VMRUN's permit. An NMI that comes before it may store a flush
    /// request, which the take then sees; one that comes after it waits.
    ///
    /// # Safety
    ///
    /// `Core::clgi`'s conditions: the processor, which runs this, has SVM enabled (`enable`), and
    /// the caller reaches the trampoline's VMRUN on every path from here, without waiting on
    /// anything.
    pub unsafe fn hold_events<'a>(&self, Tracked(check): Tracked<Refreshed<'a>>) -> (permit:
        Tracked<Permit<'a>>)
        requires
            check.cpu() == self.spec_asids().spec_cpu(),
        ensures
            permit@.check() == check,
            permit@.cpu() == self.spec_asids().spec_cpu(),
            !permit@.taken(),
            permit@.given() is None,
    {
        // SAFETY: the caller's.
        unsafe { self.core.clgi() };
        Tracked(
            Permit { check, cpu: self.asids.spec_cpu(), taken: false, given: None, fresh: false },
        )
    }

    /// Takes the request for a flush of every ASID that hv's NMI handler made in the processor's
    /// cell, clearing it, and makes the processor's next VMRUN flush every ASID if there was one
    /// (`Pool::flush` of everything). The entry path takes it with GIF clear, after CLGI and
    /// before `assign`, so a request comes either before it, and that VMRUN flushes, or after it,
    /// from an NMI that GIF holds until the VMRUN. Every guest's controls intercept NMIs, so that
    /// VMRUN runs no guest instruction before the NMI's #VMEXIT, and the next take sees the
    /// request. The VMRUN may still deliver an injected event through the old translations first:
    /// sound because hv's NMI handler acknowledges the shootdown only after that #VMEXIT, once it
    /// has stored to the cell. `permit` is the VMRUN's, which has its check.
    pub fn take_flush_request(&mut self, Tracked(permit): Tracked<&mut Permit<'_>>) -> (requested:
        bool)
        requires
            old(permit).cpu() == old(self).spec_asids().spec_cpu(),
        ensures
            final(self).spec_caps() == old(self).spec_caps(),
            final(self).spec_hsave() == old(self).spec_hsave(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_runs() == old(self).spec_runs(),
            final(self).spec_asids().spec_cpu() == old(self).spec_asids().spec_cpu(),
            final(self).spec_asids().spec_last() == old(self).spec_asids().spec_last(),
            requested ==> final(self).spec_asids().kept(old(self).spec_asids()),
            old(self).spec_asids().owed() ==> final(self).spec_asids().owed(),
            requested ==> final(self).spec_asids().flushed(Flush::All),
            requested ==> final(self).spec_asids().spec_epoch() > old(
                self,
            ).spec_asids().spec_epoch(),
            !requested ==> final(self).spec_asids() == old(self).spec_asids(),
            final(permit).taken(),
            final(permit).check() == old(permit).check(),
            final(permit).cpu() == old(permit).cpu(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let requested = self.flush_request.swap(false, Ordering::AcqRel);
        proof {
            permit.taken = true;
        }
        if requested {
            self.asids.flush(Flush::All);
        }
        requested
    }

    /// The ASID and TLB_CONTROL for the VMRUN of a block that last held `tag`, with nested root
    /// `root` and VP tag `vp`, from the processor's ASIDs (`Pool::assign`), once the processor has
    /// taken its flush request for it. `permit`, the VMRUN's, keeps them, and whether the ASID is a
    /// fresh one, as a block's that has given up its own is.
    pub fn assign(
        &mut self,
        tag: &mut Tag,
        root: u64,
        vp: u64,
        Tracked(permit): Tracked<&mut Permit<'_>>,
    ) -> (r: Assigned)
        requires
            old(permit).taken(),
            old(permit).cpu() == old(self).spec_asids().spec_cpu(),
        ensures
            final(self).spec_caps() == old(self).spec_caps(),
            final(self).spec_hsave() == old(self).spec_hsave(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_runs() == old(self).spec_runs(),
            final(self).spec_asids().spec_cpu() == old(self).spec_asids().spec_cpu(),
            final(self).spec_asids().spec_last() == old(self).spec_asids().spec_last(),
            final(self).spec_asids().kept(old(self).spec_asids()),
            old(self).spec_asids().owed() ==> final(self).spec_asids().owed(),
            old(self).spec_asids().usable(*old(tag), root, vp) ==> r.asid == old(tag).spec_asid(),
            final(permit).fresh() == old(self).spec_asids().fresh(r),
            final(permit).fresh() || old(tag).of(old(self).spec_asids().spec_cpu(), r),
            old(tag).spec_generation() == 0 ==> final(permit).fresh(),
            1 <= r.asid <= final(self).spec_asids().spec_last(),
            r.asid < final(self).spec_asids().spec_next(),
            r.asid < final(self).spec_caps()@.nasid,
            final(self).spec_asids().slot(r.asid) == (Slot { root, vp, retired: false }),
            r.tlb_control == final(self).spec_asids().spec_tlb_control(),
            r.generation == final(self).spec_asids().spec_generation(),
            final(tag).of(final(self).spec_asids().spec_cpu(), r),
            final(tag).spec_suits() == old(tag).spec_suits(),
            !final(self).spec_asids().exhausted() ==> final(self).spec_asids().usable(
                *final(tag),
                root,
                vp,
            ),
            final(permit).given() == Some(r),
            !final(permit).taken(),
            final(permit).check() == old(permit).check(),
            final(permit).cpu() == old(permit).cpu(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = self.asids;
        let r = self.asids.assign(tag, root, vp);
        proof {
            permit.taken = false;
            permit.given = Some(r);
            permit.fresh = before.fresh(r);
        }
        r
    }

    /// The processor ran VMRUN with `r`, which `assign` gave, and the VMRUN exited with `code`
    /// (`Pool::exited`): its ASIDs hear of it only if it passed VMRUN's checks. `ran` is that VMRUN,
    /// so the processor never takes a flush for made that no VMRUN made.
    pub fn exited(&mut self, r: Assigned, code: u64, Tracked(ran): Tracked<Vmrun>)
        requires
            ran.cpu() == old(self).spec_asids().spec_cpu(),
            ran.with() == r,
            ran.code() == code,
        ensures
            final(self).spec_caps() == old(self).spec_caps(),
            final(self).spec_hsave() == old(self).spec_hsave(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_runs() == old(self).spec_runs(),
            final(self).spec_asids().spec_cpu() == old(self).spec_asids().spec_cpu(),
            final(self).spec_asids().spec_last() == old(self).spec_asids().spec_last(),
            final(self).spec_asids().kept(old(self).spec_asids()),
            final(self).spec_asids().spec_generation() == old(self).spec_asids().spec_generation(),
            final(self).spec_asids().spec_epoch() == old(self).spec_asids().spec_epoch(),
            final(self).spec_asids().spec_next() == old(self).spec_asids().spec_next(),
            forall|a: u32| #[trigger]
                final(self).spec_asids().slot(a) == old(self).spec_asids().slot(a),
            final(self).spec_asids().owed() == (old(self).spec_asids().owed() && !(code
                != VMEXIT_INVALID && old(self).spec_asids().acknowledges(r))),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        self.asids.exited(r, code)
    }

    /// Makes the processor's next VMRUN use no ASID that stands for what `f` names, at once
    /// (`Pool::flush`). hv calls this only while the processor runs no guest, and never between an
    /// `assign` and the VMRUN that uses what it gave.
    pub fn flush(&mut self, f: Flush)
        ensures
            final(self).spec_caps() == old(self).spec_caps(),
            final(self).spec_hsave() == old(self).spec_hsave(),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            final(self).spec_runs() == old(self).spec_runs(),
            final(self).spec_asids().spec_cpu() == old(self).spec_asids().spec_cpu(),
            final(self).spec_asids().spec_last() == old(self).spec_asids().spec_last(),
            final(self).spec_asids().kept(old(self).spec_asids()),
            old(self).spec_asids().owed() ==> final(self).spec_asids().owed(),
            final(self).spec_asids().flushed(f),
            f is All ==> final(self).spec_asids().spec_epoch() > old(
                self,
            ).spec_asids().spec_epoch(),
            !(f is All) ==> final(self).spec_asids().owed() == old(self).spec_asids().owed(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        self.asids.flush(f)
    }

    /// What the trampoline does around a run of a guest on this processor, beside switching its
    /// registers (`svm::Switch`): `child` tells whether the guest is a child's, and `spec_ctrl` is
    /// the guest's IA32_SPEC_CTRL. Where the processor moves that value itself at VMRUN and #VMEXIT
    /// (GuestSpecCtrl, CPUID Fn8000_000A_EDX[20]), it lives in the guest's VMCB (save area 2E0h),
    /// and the processor's writes outside a guest reach only hv's copy, so the trampoline gets hv's
    /// value as the guest's too. It then skips the entry's write, but still writes hv's value after
    /// every exit, which re-arms IBRS: AMD's IBRS guards only against branches from before the
    /// write. Elsewhere the value lives beside the VMCB, whose field stays 0 (svm-control-blocks.md,
    /// "Entry and exit"), and `spec_ctrl` must be that value, which the trampoline writes before
    /// VMRUN. A run with it needs only that the processor supports what `set_mitigations` turned
    /// on. It leaves IA32_DEBUGCTL unswitched, for the guest's block to fill in
    /// (`Block::prepare_switch`).
    pub fn switch(&self, child: bool, spec_ctrl: u64) -> (s: Switch)
        ensures
            s == spec::switch(
                self.spec_mitigations().mitigations,
                spec::moves_spec_ctrl(self.spec_caps()@),
                child,
                spec_ctrl,
            ),
            s.spec_ctrl ==> spec::wrote(self.spec_written(), Some(s.host_spec_ctrl)),
    {
        proof {
            use_type_invariant(self);
        }
        let m = self.mitigations;
        let moved = bit(self.caps.svm().features as u64, 20);
        let (host_spec_ctrl, switch_spec_ctrl) = match m.spec_ctrl {
            Some(value) => (value, true),
            None => (0, false),
        };
        Switch {
            guest_spec_ctrl: if moved {
                host_spec_ctrl
            } else {
                spec_ctrl
            },
            host_spec_ctrl,
            guest_debugctl: 0,
            verw_selector: m.verw_selector,
            spec_ctrl: switch_spec_ctrl,
            debugctl: false,
            clear_divider: child && m.clear_divider,
            verw: child && m.verw,
            fill_rsb: child && m.fill_rsb,
            ibpb: child && m.ibpb,
        }
    }
}

/// The value of MSR `msr` if `exists`, and 0 otherwise.
///
/// # Safety
///
/// If `exists`, the MSR exists and reads without side effects.
unsafe fn read_msr_if(exists: bool, msr: u32) -> u64 {
    if exists {
        // SAFETY: the caller guarantees that the MSR exists and that reading it is harmless.
        unsafe { msr::read(msr) }
    } else {
        0
    }
}

/// The EAX, EBX, ECX, and EDX that CPUID returns for `leaf` and `subleaf`, if the processor's
/// maximum leaf of its range is at least `leaf`, and 0 otherwise.
fn leaf(leaf: u32, subleaf: u32, max: u32) -> (u32, u32, u32, u32) {
    if leaf <= max {
        let r = cpuid(leaf, subleaf);
        (r.eax, r.ebx, r.ecx, r.edx)
    } else {
        (0, 0, 0, 0)
    }
}

/// This processor's paging features, through which a guest's instruction fetch translates
/// (`fetch::fetch`), well formed as hv-guest's walker takes them, and AMD's.
pub struct Paging {
    features: Features,
}

impl Paging {
    /// The features are well formed, MAXPHYADDR at most 52, and AMD's.
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.features.wf() && self.features.amd
    }

    /// This processor's paging features (`features`).
    pub fn read() -> Paging {
        Paging { features: features() }
    }

    /// The features, in specifications.
    pub closed spec fn spec_features(&self) -> linear::Features {
        self.features@
    }

    /// The features, which are well formed, and AMD's.
    pub fn features(&self) -> (f: &Features)
        ensures
            f.wf(),
            f.amd,
            f@ == self.spec_features(),
    {
        proof {
            use_type_invariant(self);
        }
        &self.features
    }
}

/// The paging features of this processor, as hv-guest's walker takes them: MAXPHYADDR
/// (Fn8000_0008_EAX[7:0]), at most 52, 1-GByte pages (Fn8000_0001_EDX[26]), PSE-36
/// (CPUID.01H:EDX[17]), and AMD's paging, since SVM runs only on AMD's and Hygon's processors.
fn features() -> (f: Features)
    ensures
        f.wf(),
        f.amd,
{
    let max_extended = cpuid(0x8000_0000, 0).eax;
    let (widths, _, _, _) = leaf(0x8000_0008, 0, max_extended);
    let (_, _, _, extended) = leaf(0x8000_0001, 0, max_extended);
    let (_, _, _, basic) = leaf(1, 0, cpuid(0, 0).eax);
    let width = (widths & 0xff) as u8;
    Features {
        maxphyaddr: if width > 52 {
            52
        } else {
            width
        },
        page_1g: extended & 0x0400_0000 != 0,
        pse36: basic & 0x0002_0000 != 0,
        amd: true,
    }
}

/// Stops this processor for good: hv found it in a state that its contracts rule out.
#[verifier::exec_allows_no_decreases_clause]
pub(crate) fn stall()
    ensures
        false,
{
    loop {
        hv_intrinsics::cpu::halt();
    }
}

/// Reads what capability discovery needs on this processor: each CPUID leaf only up to the
/// processor's maximum, VM_CR only where CPUID enumerates SVM, and SYSCFG wherever the processor
/// has it. CPUID enumerates SME and SME-MK in different leaves (Fn8000_001F_EAX[0] and
/// Fn8000_0023_EAX[0]), either of which a hypervisor may hide, so hv asks the register that turns
/// them on.
///
/// # Safety
///
/// The processor runs on hv's IDT, whose #GP handler resumes at hv-intrinsics' fixups.
pub unsafe fn read_raw() -> Raw {
    let max_leaf = cpuid(0, 0).eax;
    let max_extended = cpuid(0x8000_0000, 0).eax;
    let (_, _, cpuid_1_ecx, _) = leaf(1, 0, max_leaf);
    let (_, cpuid_7_ebx, cpuid_7_ecx, _) = leaf(7, 0, max_leaf);
    let (cpuid_d_1_eax, _, _, _) = leaf(0xd, 1, max_leaf);
    let (_, _, cpuid_80000001_ecx, cpuid_80000001_edx) = leaf(0x8000_0001, 0, max_extended);
    let (cpuid_80000008_eax, cpuid_80000008_ebx, _, _) = leaf(0x8000_0008, 0, max_extended);
    let (cpuid_8000000a_eax, cpuid_8000000a_ebx, _, cpuid_8000000a_edx) = leaf(
        0x8000_000a,
        0,
        max_extended,
    );
    let (cpuid_80000021_eax, _, _, _) = leaf(0x8000_0021, 0, max_extended);
    // SAFETY: VM_CR exists where CPUID enumerates SVM (§15.30.1), and both MSRs read without side
    // effects. The caller guarantees the #GP handler that resumes after a read of SYSCFG that the
    // processor refuses.
    let (syscfg, vm_cr) = unsafe {
        (msr::try_read(SYSCFG), read_msr_if(cpuid_80000001_ecx & 4 != 0, VM_CR))
    };
    Raw {
        cpuid_1_ecx,
        cpuid_7_ebx,
        cpuid_7_ecx,
        cpuid_d_1_eax,
        cpuid_80000001_ecx,
        cpuid_80000001_edx,
        cpuid_80000008_eax,
        cpuid_80000008_ebx,
        cpuid_8000000a_eax,
        cpuid_8000000a_ebx,
        cpuid_8000000a_edx,
        cpuid_80000021_eax,
        syscfg: syscfg.unwrap_or(0),
        vm_cr,
    }
}

/// Keeps A20 masking off on this processor, with VM_CR.DIS_A20M, and returns whether the bit reads
/// back set. While the platform asserts A20M#, as port 92h may make it, a processor that masks
/// clears bit 20 of its physical addresses, but not of guest-physical ones (§15.25.12). The root
/// could then reach the frame 1 MiB below each frame of its own that has the bit set, whatever its
/// nested tables map. QEMU's TCG masks so in every mode, while the APM defines masking for real
/// mode alone (§1.2.4). VMX blocks A20M# by itself (SDM Vol. 3C §26.8); SVM leaves it to this bit
/// (§15.30.1). AMD's references for Zen 2 and later call the bit reserved, and don't say whether
/// those processors still mask, so one may refuse the write, or ignore it, as QEMU's TCG does.
///
/// # Safety
///
/// The processor has SVM, and it runs on hv's IDT, whose #GP handler resumes at hv-intrinsics'
/// fixups.
pub unsafe fn disable_a20_masking() -> bool {
    // SAFETY: VM_CR exists where SVM does, and reads without side effects.
    let vm_cr = unsafe { msr::read(VM_CR) };
    // SAFETY: a processor that takes the bit uses every physical address as hv's tables hold it,
    // which hv's running state assumes; VM_CR's other bits keep their values; and the caller
    // guarantees that hv's #GP handler resumes after a write that the processor refuses.
    let taken = unsafe { msr::try_write(VM_CR, vm_cr | DIS_A20M) };
    // SAFETY: as for the first read.
    taken && unsafe { msr::read(VM_CR) } & DIS_A20M != 0
}

/// Sets VM_CR.R_INIT, keeping VM_CR's other bits, and returns VM_CR as it reads back.
///
/// # Safety
///
/// The processor has SVM, and its IDT handles #SX.
unsafe fn set_r_init() -> u64 {
    // SAFETY: VM_CR exists where SVM does, and R_INIT takes the write even while VM_CR.LOCK is
    // set, which ignores writes only to LOCK and SVMDIS; the other bits keep their values, and
    // bits 63:5, which must be zero, read as zero. An INIT then raises #SX, which the caller
    // guarantees the IDT handles, and changes nothing else of hv's running state.
    unsafe { msr::write(VM_CR, msr::read(VM_CR) | R_INIT) };
    // SAFETY: VM_CR exists where SVM does, and reads without side effects.
    unsafe { msr::read(VM_CR) }
}

/// Checks VM_CR as it read back, `vm_cr`, once hv set R_INIT, on a processor whose CPUID
/// Fn0000_0001_ECX is `cpuid_1_ecx`: R_INIT must have stuck, unless a hypervisor runs the
/// processor, which may not model it. Returns whether it stuck.
fn check_r_init(vm_cr: u64, cpuid_1_ecx: u32) -> (r: Result<bool, Unusable>)
    ensures
        r matches Ok(set) ==> set == (vm_cr & R_INIT != 0),
        r is Err <==> vm_cr & R_INIT == 0 && cpuid_1_ecx & HYPERVISOR == 0,
        r matches Err(unusable) ==> unusable == Unusable::RInit,
{
    let set = vm_cr & R_INIT != 0;
    if !set && cpuid_1_ecx & HYPERVISOR == 0 {
        return Err(Unusable::RInit);
    }
    Ok(set)
}

/// Enables SVM on this processor, whose hold on the hardware is `core`, with its host save area at
/// physical address `hsave`, which `area` covers, and its host VMCB at physical address `host`:
/// discovers its capabilities, sets VM_CR.R_INIT, keeping VM_CR's other bits, sets EFER.SVME,
/// keeping EFER's other bits, gives the area to the hardware for a host save area
/// (`Handle::give`), points VM_HSAVE_PA at it with the receipt (`Core::set_host_save`), which
/// VM_HSAVE_PA takes (`svm::enable::hsave_pa_ok`), and clears IA32_DEBUGCTL. It claims the host
/// VMCB (`Handle::claim`), and the processor then keeps the hold, the receipt for the area, and the
/// claim. Where it can't enable SVM, it gives the hold back. hv keeps that MSR at 0 from then on,
/// since a run whose `Switch` doesn't move it runs the guest with hv's value: an armed single step
/// needs BTF clear, and no guest's branches may be recorded (LBR). Only the trampoline writes the
/// MSR afterwards, and it puts 0 back. R_INIT is set before the processor can run a guest: from
/// then on, an INIT raises #SX (vector 30, error code 1) instead of resetting the processor
/// (§15.28), at once in hv, and in a guest, whose VMCB intercepts it, once the trampoline's STGI
/// sets GIF after the #VMEXIT, since the INIT stays pending until then (§15.13.4, §15.21.8;
/// `svm::ipi::proofs::lemma_r_init_keeps_processor`). hv reads R_INIT back: a processor that no
/// hypervisor runs (CPUID Fn0000_0001_ECX[31] clear) is unusable without it, and one under a
/// hypervisor, which may not model it, runs with `Cpu::r_init` false, for the caller to warn. The
/// processor's guest ASIDs are CPU `index`'s, as many of its own as the pool keeps track of
/// (`asid::Pool::new`), and its first VMRUN flushes every ASID. hv's NMI handler asks it for a
/// flush of every ASID in `flush_request`.
///
/// # Safety
///
/// The processor runs at CPL 0 in 64-bit mode, and `core` is its hold. `hsave` is the physical
/// address of a host save area that only this processor uses, from now on, and `host` the
/// 4-KByte-aligned physical address of a host VMCB of hv's that only this processor uses, which
/// holds none of hv's guests' tables, and never will (`Handle::claim`). No other processor's ASIDs
/// are CPU `index`'s, and `flush_request` is this processor's own cell. The processor runs on hv's
/// IDT, which handles #SX, and whose #GP handler resumes at hv-intrinsics' fixups.
pub unsafe fn enable(
    core: Core,
    hsave: u64,
    Tracked(area): Tracked<PointsToRaw>,
    host: u64,
    index: u32,
    flush_request: &'static AtomicBool,
) -> (r: Result<Cpu, (Unusable, Core)>)
    requires
        area.is_range(hsave as int, PAGE as int),
        area.provenance() == physical(),
    ensures
        r matches Ok(cpu) ==> {
            &&& cpu.spec_core() == core
            &&& cpu.spec_hsave() == hsave
            &&& hv_hwspec::svm::enable::hsave_pa_ok(cpu.spec_caps()@, hsave)
            &&& cpu.spec_asids().spec_cpu() == index
            &&& cpu.spec_asids().owed()
            &&& cpu.spec_runs() == Seq::<Run>::empty()
            &&& spec::cleared(cpu.spec_debugctl())
        },
        r matches Err((_, back)) ==> back == core,
{
    // SAFETY: the caller guarantees that the processor runs on hv's IDT.
    let facts = unsafe { read_raw() };
    let caps = match discover(&facts) {
        Ok(caps) => caps,
        Err(missing) => return Err((Unusable::Missing(missing), core)),
    };
    if hsave & 0xfff != 0 || hsave >> caps.svm().phys_width != 0 {
        Err((Unusable::HostSave, core))
    } else {
        // SAFETY: discovery found SVM enumerated, and the caller guarantees that the IDT handles
        // #SX.
        let vm_cr = unsafe { set_r_init() };
        let r_init = match check_r_init(vm_cr, facts.cpuid_1_ecx) {
            Ok(r_init) => r_init,
            Err(unusable) => return Err((unusable, core)),
        };
        // SAFETY: EFER exists on every processor with long mode. Discovery found SVMDIS clear and
        // SVM enumerated, so the write takes SVME (`svm::enable::svme_settable`), which enables the
        // SVM instructions and changes none of hv's running state; the other bits keep their
        // values.
        unsafe { msr::write(EFER, msr::read(EFER) | SVME) };
        let handle = core.handle();
        let hsave_receipt = handle.give(
            Tracked(area),
            Ghost(hsave),
            Ghost(Purpose::HostSave),
            Ghost(PAGE as nat),
        );
        // SAFETY: VM_HSAVE_PA exists where SVM does, and takes `hsave`, which is aligned and below
        // the maximum physical address; the caller guarantees that its frame is this processor's
        // own, which the hardware now owns, as the receipt says.
        unsafe { core.set_host_save(hsave, Tracked(hsave_receipt.borrow())) };
        // SAFETY: IA32_DEBUGCTL exists on every AMD64 processor (§13.1.1.6), and 0 only turns its
        // branch tracing and recording off, which hv doesn't use.
        let debugctl = unsafe { msr::write(IA32_DEBUGCTL, 0) };
        let mitigations = Mitigations {
            spec_ctrl: None,
            clear_divider: false,
            verw: false,
            fill_rsb: false,
            ibpb: false,
            verw_selector: 0,
        };
        let asids = Pool::new(index, caps.svm().nasid - 1);
        let host_claim = handle.claim(Ghost(host));
        Ok(
            Cpu {
                core,
                caps,
                hsave,
                hsave_receipt,
                host,
                host_claim,
                mitigations,
                times_set: Ghost(0),
                written: Tracked(None),
                debugctl,
                asids,
                flush_request,
                r_init,
                runs: Ghost(Seq::empty()),
            },
        )
    }
}

} // verus!
