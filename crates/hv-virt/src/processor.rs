// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A CPU's virtualization context (VMX: its VMXON region and current VMCS; SVM: its host save
//! area). It loads, enters, and clears control blocks, and drops the translations that the CPU
//! caches.

#[cfg(verus_only)]
use hv_hwspec::regs::IA32_DEBUGCTL;
use hv_hwspec::regs::Reg as HwReg;
use vstd::prelude::*;

use crate::block::ControlBlock;
#[cfg(verus_only)]
use crate::block::spec::{
    IA32_CSTAR, IA32_KERNEL_GS_BASE, IA32_LSTAR, IA32_SPEC_CTRL, IA32_XSS, Placement, controls_wf,
};
use crate::caps::Caps;
#[cfg(verus_only)]
use crate::event::Injection;
#[cfg(verus_only)]
use crate::event::spec::len_fits;
#[cfg(verus_only)]
use crate::exit::Exit;
#[cfg(verus_only)]
use crate::exit::spec::unfit;
use crate::exit::{ExitInfo, GivenUp};
#[cfg(verus_only)]
use crate::flush::spec::{flushed, linear_flushed};
use crate::flush::{Flush, Refreshed};
#[cfg(verus_only)]
use crate::guest::spec::{Guest, GuestState, cr0_switch, ran};
#[cfg(verus_only)]
use crate::guest::{Activity, Reg};
use crate::held::Held;
#[cfg(verus_only)]
use crate::held::{keeps, same, software};
#[cfg(verus_only)]
use hv_spec::prim::CpuId;

verus! {

/// A run of a guest on a CPU, from an entry to the next exit, as the backend's record of its runs has
/// it. `E` is the backend's own form of what the processor reports of an exit.
pub ghost struct Run<E> {
    /// The view of the guest's control block (`ControlBlock::guest`) from which hv composed the entry.
    /// Its RIP is still that of an instruction whose event the entry injects, though SVM's entry moves
    /// past it.
    // Plain builds compile the record, but leave out `guest::spec`.
    #[cfg(verus_keep_ghost)]
    pub guest: Guest,
    /// What the guest found in each register as it entered, before any event that the entry injects,
    /// as a number. The backend's contracts say of which registers, and on which of their bits: for
    /// the others, any number stands here.
    pub found: spec_fn(HwReg) -> int,
    /// What the guest left in each register as it exited, as a number, in the same way, and only if
    /// the exit defines it.
    pub left: spec_fn(HwReg) -> int,
    /// What hv handed over for the entry in each general register, by its number: all 64 bits,
    /// whatever the guest's mode has of them. `found` speaks only of the ones that it has
    /// (hv-hwspec's `regs::gpr_held`).
    pub given: spec_fn(u8) -> u64,
    /// What hv got back in them after the exit, in the same way.
    pub taken: spec_fn(u8) -> u64,
    /// What the processor reported of the exit that ended the run.
    pub exit: E,
}

/// View `g` has `y` in register `r`, in which its guest left `x`: the same, but for the bits of CR0 and
/// CR4 that hv owns, which stay hv's.
pub open spec fn kept(g: Guest, r: HwReg, x: int, y: int) -> bool {
    match r {
        HwReg::Cr0 => y as u64 & !g.cr0_owned.mask == x as u64 & !g.cr0_owned.mask,
        HwReg::Cr4 => y as u64 & !g.cr4_owned.mask == x as u64 & !g.cr4_owned.mask,
        _ => y == x,
    }
}

/// A CPU, as a backend runs guests on it.
pub trait Processor {
    type Block: ControlBlock;

    /// What the backend's entry checks read of the CPU's capabilities (VMX: the CR0 and CR4 fixed
    /// bits, MAXPHYADDR, the linear-address width, the activity states, and the supported
    /// IA32_DEBUGCTL bits). hv checks at boot that every CPU's are the bootstrap processor's, once
    /// each has narrowed its IA32_DEBUGCTL bits to the ones that all of them support.
    type EntryCaps;

    spec fn cpu(&self) -> CpuId;

    spec fn caps(&self) -> Caps;

    spec fn entry_caps(&self) -> Self::EntryCaps;

    /// The block that's current on the CPU, by its `Placement::id` (VMX: the current VMCS).
    spec fn current(&self) -> Option<u64>;

    /// The nested-table tags (`Guest::nested_root`) under which the CPU may cache guest-physical
    /// translations, or combined ones (VMX: EPTRTAs, the EPT roots' addresses). Each operation
    /// updates them exactly, so a backend can't leave out a tag that the CPU may use: an entry
    /// adds the block's, and a flush removes what it names.
    spec fn cached(&self) -> Set<u64>;

    /// The VP tags (`Guest::vp_tag`) under which the CPU may cache guest-linear translations
    /// (VMX: VPIDs, which tag combined mappings; SVM: the VP tags that its ASIDs stand for). Each
    /// operation updates them exactly, as for `cached`: an entry adds the block's, and a flush
    /// removes what it names (`flush::spec::linear_flushed`).
    spec fn linear(&self) -> Set<u64>;

    /// A run of a guest on a CPU, from an entry to the next exit, as the backend's record has it.
    type Run;

    /// The runs of guests that this CPU has made, in their order. Only `enter` adds any.
    spec fn runs(&self) -> Seq<Self::Run>;

    /// What the guest of run `e` found in register `r` as it entered, before any event that the entry
    /// injects, as a number in `ControlBlock::held`'s form. In one that hv switches itself and the
    /// backend leaves alone, it's what the CPU held then, in `Held::at`'s form.
    spec fn found(e: Self::Run, r: HwReg) -> int;

    /// What the guest of run `e` left in register `r` as it exited, as a number in the same forms.
    spec fn left(e: Self::Run, r: HwReg) -> int;

    /// What of the CPU its guests' runs go by, beside the block (`exact`, `loads`, `goes_on`, `takes`):
    /// whether hv switches IA32_SPEC_CTRL there (`switches_spec_ctrl`), and, under SVM, the CPU's
    /// capabilities, for its linear-address width.
    type On;

    /// No operation of this trait changes it.
    spec fn runs_on(&self) -> Self::On;

    /// hv switches IA32_SPEC_CTRL on a CPU `on` (`ControlBlock::switches`).
    spec fn switches_spec_ctrl(on: Self::On) -> bool;

    /// `enter` says of register `r`, on a CPU `on`, what a child finds and leaves there (`lemma_own`):
    /// of all that the backend switches (`ControlBlock::switches`), but for the few that
    /// docs/theorem-coverage.md names (T6, `lemma_exact`).
    spec fn exact(on: Self::On, r: HwReg) -> bool;

    /// The entries of a CPU `on` load register `r` from a block with view `g`, as far as the manuals
    /// say: any that the backend switches, but that the APM says it of VMLOAD's LSTAR, CSTAR, and
    /// KernelGsBase only where the block holds a canonical address there (`lemma_exact`).
    spec fn loads(on: Self::On, g: Guest, r: HwReg) -> bool;

    /// In one `enter`, on a CPU `on`, the backend made run `f` right after run `e`, and the guest found in
    /// `f` what hv made of what it left in `e`: that, or what one instruction of the guest's makes of
    /// it, which the exit asked hv to complete, or that with the exit's page fault handed to the guest.
    /// VMX: never, since `enter` makes one run at most; SVM: hv-svm's `block::run::regs::continues` and
    /// `finds`.
    spec fn goes_on(on: Self::On, e: Self::Run, f: Self::Run) -> bool;

    /// hv took what the guest of run `e` left on a CPU `on` into view `g`, but for the bits of CR0 and
    /// CR4 that hv owns, which stay hv's. SVM: or into one that hv made of it as for `goes_on`.
    spec fn takes(on: Self::On, e: Self::Run, g: Guest) -> bool;

    /// Which registers `exact` and `loads` have, on either backend. `exact` has only ones that the backend
    /// switches on a CPU `on`, IA32_SPEC_CTRL where hv switches it there (`switches_spec_ctrl`), and each
    /// of them but DR6, RIP, RFLAGS, and IA32_DEBUGCTL, of which it may have some. `loads` has every
    /// register but LSTAR, CSTAR, and KernelGsBase, and may have these.
    proof fn lemma_exact(on: Self::On, g: Guest, r: HwReg)
        ensures
            Self::exact(on, r) ==> Self::Block::switches(r, Self::switches_spec_ctrl(on)),
            Self::Block::switches(r, Self::switches_spec_ctrl(on)) && !(r is Rip || r is Rflags || r
                == HwReg::Dr(6) || r == HwReg::Msr(IA32_DEBUGCTL)) ==> Self::exact(on, r),
            r == HwReg::Msr(IA32_LSTAR) || r == HwReg::Msr(IA32_CSTAR) || r == HwReg::Msr(
                IA32_KERNEL_GS_BASE,
            ) || Self::loads(on, g, r),
    ;

    /// An `enter` of block `before` on this CPU, which was `cpu` then, gave the guest its own registers
    /// in each run that it made, and left block `after`, with exit `info` (T6). It's the backend's own
    /// statement. `lemma_own` gives what the interface says of it.
    spec fn own(
        &self,
        cpu: &Self,
        before: &Self::Block,
        after: &Self::Block,
        info: ExitInfo,
    ) -> bool;

    /// What `own` says of a child, in each register of `exact`'s:
    /// - if `enter` made no run, as where the gate holds the entry back, the same is due to the guest
    ///   next as before (`ControlBlock::held`);
    /// - otherwise, the first run found that, each later one what hv made of what the one before it left
    ///   (`goes_on`), and the block then has what the last one left, or what hv made of that (`takes`);
    /// - or, where hv gives up on the last one (`Exit::Unsupported`, `Exit::TripleFault`), or a machine
    ///   check failed the entry, the block may have what that run found again;
    /// - and an exit that `enter` can't make itself (`Exit::may_be_made`) is a run's, the last one's, and
    ///   the block then has just what that run left (`left`), but for the bits of CR0 and CR4 that hv
    ///   owns (`kept`).
    proof fn lemma_own(&self, cpu: &Self, before: &Self::Block, after: &Self::Block, info: ExitInfo)
        requires
            before.placement().child,
            self.own(cpu, before, after, info),
        ensures
            cpu.runs().is_prefix_of(self.runs()),
            info.exit is Gated ==> self.runs() == cpu.runs(),
            !info.exit.may_be_made() ==> self.runs().len() > cpu.runs().len(),
            self.runs().len() == cpu.runs().len() ==> forall|r: HwReg|
                Self::exact(self.runs_on(), r) ==> #[trigger] Self::Block::held(after.guest(), r)
                    == Self::Block::held(before.guest(), r),
            self.runs().len() > cpu.runs().len() ==> {
                let n = cpu.runs().len() as int;
                let runs = self.runs();
                &&& forall|r: HwReg|
                    Self::exact(self.runs_on(), r) && Self::loads(self.runs_on(), before.guest(), r)
                        ==> #[trigger] Self::found(runs[n], r) == Self::Block::held(
                        before.guest(),
                        r,
                    )
                &&& forall|k: int|
                    n < k < runs.len() ==> #[trigger] Self::goes_on(
                        self.runs_on(),
                        runs[k - 1],
                        runs[k],
                    )
                &&& !info.exit.may_be_made() ==> forall|r: HwReg|
                    Self::exact(self.runs_on(), r) ==> kept(
                        after.guest(),
                        r,
                        #[trigger] Self::left(runs.last(), r),
                        Self::Block::held(after.guest(), r),
                    )
                &&& Self::takes(self.runs_on(), runs.last(), after.guest()) || {
                    &&& info.exit is Unsupported || info.exit is TripleFault || info.exit == (
                    Exit::MachineCheck { entry: true })
                    &&& forall|r: HwReg|
                        Self::exact(self.runs_on(), r) && Self::loads(
                            self.runs_on(),
                            after.guest(),
                            r,
                        ) ==> #[trigger] Self::found(runs.last(), r) == Self::Block::held(
                            after.guest(),
                            r,
                        )
                }
            },
    ;

    /// What a CPU holds while a guest runs on its own registers (`ControlBlock::held`), and which of
    /// them its entries load (`loads`), goes by the guest's registers alone, not by what else hv sees
    /// in its block. So no other guest's value is in it. In IA32_SPEC_CTRL, it's the view's own value.
    proof fn lemma_held(on: Self::On, g: Guest, h: Guest, r: HwReg)
        requires
            forall|x: Reg| #[trigger] g.reg(x) == h.reg(x),
            g.syscall == h.syscall,
            r == HwReg::Msr(IA32_SPEC_CTRL) ==> g.spec_ctrl == h.spec_ctrl,
        ensures
            Self::Block::held(g, r) == Self::Block::held(h, r),
            Self::loads(on, g, r) == Self::loads(on, h, r),
            r == HwReg::Msr(IA32_SPEC_CTRL) ==> Self::Block::held(g, r) == g.spec_ctrl,
    ;

    /// In the registers that hv switches itself (`held::software`), of which the backend leaves some
    /// alone (`ControlBlock::untouched`), the runs that this CPU made since it was `cpu` found what it
    /// held, `before`, and it holds what they left, `after` (T6). It's the backend's own statement, as
    /// `own` is, and `lemma_passes` gives what the interface says of it.
    spec fn passes(&self, cpu: &Self, before: Held, after: Held) -> bool;

    /// What `passes` says of each such register that the backend leaves alone: the first run found what
    /// the CPU held, each later one what the one before it left, and the CPU holds what the last one
    /// left. If there was no run, the CPU holds the same as before.
    proof fn lemma_passes(&self, cpu: &Self, before: Held, after: Held)
        requires
            self.passes(cpu, before, after),
        ensures
            cpu.runs().is_prefix_of(self.runs()),
            self.runs().len() == cpu.runs().len() ==> same::<Self::Block>(before, after),
            self.runs().len() > cpu.runs().len() ==> {
                let n = cpu.runs().len() as int;
                let runs = self.runs();
                &&& forall|r: HwReg|
                    software(r) && Self::Block::untouched(r) ==> #[trigger] Self::found(runs[n], r)
                        == before.at(r)
                &&& forall|k: int, r: HwReg|
                    n < k < runs.len() && software(r) && Self::Block::untouched(r)
                        ==> #[trigger] Self::found(runs[k], r) == Self::left(runs[k - 1], r)
                &&& forall|r: HwReg|
                    software(r) && Self::Block::untouched(r) ==> #[trigger] after.at(r)
                        == Self::left(runs.last(), r)
            },
    ;

    /// The CPU's last entry may have run an IRET of the guest's, which ends the blocking of NMIs
    /// that an NMI's delivery set (`enter`). VMX: always, since its guests run IRET natively and
    /// the processor tracks NMI blocking itself, which hv reads from the VMCS; SVM: the entry
    /// stepped the guest over an IRET, which hv intercepts while it tracks a blocked NMI.
    spec fn iret_ran(&self) -> bool;

    /// What the exit of the CPU's last entry was, if the backend gave it up and hv acts on it all
    /// the same (`GivenUp`): `enter` reported an unsupported exit, as where it put back the state
    /// from before the entry. VMX: an NMI's or a machine check's; SVM: a machine check's, since an
    /// NMI's #VMEXIT leaves the NMI pending until STGI, which gives it to hv's handler.
    spec fn gave_up_on(&self) -> Option<GivenUp>;

    /// An entry of `block` on this CPU passes the backend's entry checks (T8; VMX: hv-hwspec's
    /// `vm_entry_checks_pass` for the CPU's capabilities, with VMLAUNCH or VMRESUME as the block's
    /// launch state says). No operation changes it for a block that it leaves alone, so a block
    /// checked once stays checked until something changes it.
    spec fn valid(&self, block: &Self::Block) -> bool;

    /// The run on this CPU from block `before`, which left block `after`, reports exit `info`, and
    /// keeps its report (`ControlBlock::exit_report`), as the processor took the exit (#3027):
    /// - VMX: VMREADs of the VM-exit information fields gave the report, and `info` is the exit
    ///   that the decoder took from them, a machine check that failed the entry, the gate's hold,
    ///   or an unsupported exit (hv-vmx's `processor::spec::took`);
    /// - SVM: the run's last exit is what the VMCB's EXITCODE, EXITINFO1, EXITINFO2, and DR6, and
    ///   the instruction at RIP, decode to, or an exit that hv-svm makes itself, each for its
    ///   reason (hv-svm's `processor::spec::took`).
    ///
    /// And an NMI's exit under VMX, and a machine check's, is reported as one, or the processor says
    /// that it gave it up (`gave_up_on`).
    spec fn took(&self, before: &Self::Block, after: &Self::Block, info: ExitInfo) -> bool;

    /// Why the backend gave up the run on this CPU from block `before`, which left block `after`
    /// with unsupported exit `info`: each backend lists its reasons, so that one that called every
    /// exit unsupported would break `enter` (hv-vmx's `processor::spec::gave`, hv-svm's
    /// `processor::spec::gave_up`).
    spec fn gave_up(&self, before: &Self::Block, after: &Self::Block, info: ExitInfo) -> bool;

    /// The CPU virtualizes none of the local APIC for `block`'s guest when it enters the block
    /// here: it keeps no virtual TPR, APIC page, or APIC registers for the guest, and delivers it
    /// no virtual interrupt itself. The controls that the block enters with have these features'
    /// enables clear:
    /// - VMX: "use TPR shadow"; "activate tertiary controls", and with them IPI virtualization;
    ///   "virtualize APIC accesses"; "virtualize x2APIC mode"; "APIC-register virtualization";
    ///   "virtual-interrupt delivery"; and "process posted interrupts" (SDM Vol. 3C Chapter 32);
    /// - SVM: the AVIC's and the x2AVIC's (APM §15.29). hv sets V_IRQ only for its interrupt
    ///   window, with V_IGN_TPR and the VINTR intercept, so the CPU never delivers that virtual
    ///   interrupt and never consults V_TPR (§15.21).
    ///
    /// Neither hardware model covers these features, so this states hv's controls only. What they
    /// mean is the vendors' specifications' reading: with its enable clear, a feature is off,
    /// whatever the CPUs offer (`Caps::apic_virtualization`, `Caps::posted_interrupts`). With
    /// CR8's exits (`Intercepts::cr8`) and the APIC MSRs' (hv-vp's `ChildFilter`), a child's APIC
    /// is then what hv makes of it: its vLAPIC, under stage B (docs/architecture/vlapic.md).
    spec fn apic_unvirtualized(&self, block: &Self::Block) -> bool;

    /// A block that passes the entry checks enters with the APIC unvirtualized: the checks cover
    /// only the controls that the hardware models do, which leave these features out (VMX:
    /// hv-hwspec's `controls_modeled`; SVM: its `vmcb_modeled`). Every entry needs them to pass
    /// (`enter`), so no guest runs with any of these features on. A model that comes to cover one
    /// breaks this lemma, and the vLAPIC's reliance on it needs a second look then.
    proof fn lemma_apic_unvirtualized(&self, block: &Self::Block)
        requires
            self.valid(block),
        ensures
            self.apic_unvirtualized(block),
    ;

    /// The backend's entry checks accept a guest in state `s` on a CPU whose capabilities are
    /// `caps`, whatever hv's controls (`controls_ok`). Acceptance is a function of the guest's
    /// registers, activity, and blocking alone, so DispatchVp refuses exactly the VP states that it
    /// rejects (T7).
    spec fn accepts(caps: Self::EntryCaps, s: GuestState) -> bool;

    /// `block`'s controls and this CPU's host state pass the backend's entry checks, leaving any
    /// injection aside (VMX: the execution, exit, and entry controls, and the host state).
    spec fn controls_ok(&self, block: &Self::Block) -> bool;

    /// A canonical block with no injection passes the entry checks exactly when its controls do
    /// and its guest state does, where NMI exits come with the NMI window (VMX: the window needs
    /// virtual NMIs, which follow NMI exits) and the guest doesn't page in 32-bit PAE mode
    /// (`GuestState::pae`), whose page-directory pointers the view leaves out.
    proof fn lemma_valid_splits(&self, block: &Self::Block)
        requires
            block.canonical(),
            block.guest().injection is None,
            block.guest().nmi_window ==> block.guest().intercepts.nmi,
            !block.guest().state().pae(),
        ensures
            self.valid(block) == (self.controls_ok(block) && Self::accepts(
                self.entry_caps(),
                block.guest().state(),
            )),
    ;

    /// Controls that every CPU with this one's capabilities accepts pass here: hv's host state
    /// passes on every CPU, and a canonical block's controls beyond the view are the backend's
    /// own. So a canonical block whose controls hv keeps well formed for the CPUs' shared
    /// capabilities passes the control checks on whichever CPU runs it.
    proof fn lemma_controls_ok(&self, block: &Self::Block)
        requires
            block.canonical(),
            controls_wf(block, self.caps()),
        ensures
            self.controls_ok(block),
    ;

    /// The backend's entry checks refuse a CR3 with any of bits 63:32 set outside IA-32e mode
    /// (SVM: hv-hwspec's `svm::vmrun::cr3_ok`, a conservative reading of the APM, #2563), so a
    /// switch out of IA-32e mode passes them only with such a CR3 (`lemma_cr0_switch`). VMX's
    /// checks read CR3 alike in every mode.
    spec fn cr3_narrow() -> bool;

    /// A mode switch that the guest makes at CPL 0 by an LMSW or a MOV to CR0 that the processor
    /// would complete (`cr0_switch`) keeps the guest's state one that the entry checks accept, on
    /// CPUs whose IA32_VMX_CR0_FIXED1 lets MP, EM, TS, WP, and AM be 1, as discovery requires
    /// (VMX). Where the backend reads CR3 narrowly outside IA-32e mode (`cr3_narrow`), a switch out
    /// of that mode needs CR3's bits 63:32 clear.
    proof fn lemma_cr0_switch(&self, s: GuestState, t: GuestState)
        requires
            Self::accepts(self.entry_caps(), s),
            cr0_switch(s, t),
            Self::cr3_narrow() && (s.reg)(Reg::Efer) & 0x400 != 0 && (t.reg)(Reg::Efer) & 0x400 == 0
                ==> (s.reg)(Reg::Cr3) >> 32 == 0,
        ensures
            Self::accepts(self.entry_caps(), t),
    ;

    fn capabilities(&self) -> (caps: Caps)
        ensures
            caps == self.caps(),
    ;

    /// Whether hv switches IA32_SPEC_CTRL on this CPU (`switches_spec_ctrl`).
    fn spec_ctrl_switched(&self) -> (b: bool)
        ensures
            b == Self::switches_spec_ctrl(self.runs_on()),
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
            final(self).entry_caps() == old(self).entry_caps(),
            final(self).cached() == old(self).cached(),
            final(self).linear() == old(self).linear(),
            final(self).runs() == old(self).runs(),
            final(self).runs_on() == old(self).runs_on(),
            final(self).current() == Some(old(block).placement().id),
            final(block).guest() == old(block).guest(),
            final(block).placement() == (Placement {
                cpu: Some(old(self).cpu()),
                ..old(block).placement()
            }),
            final(self).valid(final(block)) == old(self).valid(old(block)),
            final(self).controls_ok(final(block)) == old(self).controls_ok(old(block)),
            final(block).canonical() == old(block).canonical(),
            forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            forall|b: Self::Block| #[trigger] final(self).valid(&b) == old(self).valid(&b),
            forall|b: Self::Block| #[trigger]
                final(self).controls_ok(&b) == old(self).controls_ok(&b),
    ;

    /// Makes `block` inactive, with its state in memory, so that another CPU can load it (VMX:
    /// VMCLEAR; SVM: clearing its clean bits).
    fn clear(&mut self, block: &mut Self::Block)
        requires
            old(block).placement().cpu == Some(old(self).cpu()),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).caps() == old(self).caps(),
            final(self).entry_caps() == old(self).entry_caps(),
            final(self).cached() == old(self).cached(),
            final(self).linear() == old(self).linear(),
            final(self).runs() == old(self).runs(),
            final(self).runs_on() == old(self).runs_on(),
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
            final(self).controls_ok(final(block)) == old(self).controls_ok(old(block)),
            final(block).canonical() == old(block).canonical(),
            forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            forall|b: Self::Block| #[trigger] final(self).valid(&b) == old(self).valid(&b),
            forall|b: Self::Block| #[trigger]
                final(self).controls_ok(&b) == old(self).controls_ok(&b),
    ;

    /// Enters the guest of the current block and runs it until it exits (VMX: VMLAUNCH, or
    /// VMRESUME once launched; SVM: VMRUN). Every block has NMI exits on: hv owns physical NMIs,
    /// which carry its kicks to other CPUs, so none may reach a guest's own IDT. A child's block
    /// runs only with the intercepts that a child can't turn off, so no guest can hold the CPU in a
    /// loop of exception deliveries without an exit, and with hv owning the bits of CR0 and CR4
    /// whose effects or state VM transitions don't switch, and CR4.MCE, which is set, so that a
    /// machine check in the child exits (`Guest::child_owned`). And it reaches IA32_SPEC_CTRL
    /// without an exit only on a CPU that switches the MSR (`switches_spec_ctrl`): elsewhere, the
    /// child's value would stay for hv and for the next guest. The exit leaves
    /// the block valid, which a backend can make sure of without trusting the hardware: VMX checks
    /// the state that the exit saved and, should a check fail, puts back the guest state from
    /// before the entry and reports an unsupported exit. An exit that interrupts an NMI's delivery
    /// leaves NMIs unblocked, since no handler runs yet: the backend drops the blocking that the
    /// processor set for that delivery (VMX), so that hv can deliver the NMI again. The other way
    /// round, an NMI that the guest took, or one whose handler runs at the entry, keeps NMIs
    /// blocked until an IRET of the guest's may have ended the blocking (`iret_ran`), so that no
    /// NMI's handler runs nested in another's, as on bare metal. A child's run
    /// sets no bit of its IA32_DEBUGCTL, and leaves it in the activity that it had, or active: its
    /// HLT and its triple faults exit, as an INIT does from a VMX guest (SDM Vol. 3C §28.2), and an
    /// SVM guest has no activity but the block's. The backend checks both in the state that
    /// the exit saved and, should a check fail, puts back the state from before the entry and
    /// reports an unsupported exit, as for the other checks. A backend may hold the entry back when
    /// hv has work for the CPU (`Exit::Gated`), and a machine check may fail it
    /// (`Exit::MachineCheck` with `entry`): then nothing runs, the block keeps its launch state,
    /// and the planned injection comes back as interrupted (`Exit::entered`). An access to CR0 or
    /// CR4 exits only as the interface says (`Guest::cr_exit_ok`), and one to CR0 only at CPL 0
    /// (`Guest::cpl0`), which a backend can also check without trusting the hardware, in the state
    /// that the exit saved: VMX's exits are those (SDM Vol. 3C §28.1.3), and SVM completes the
    /// other accesses itself. An access to CR8 exits only as a MOV, since LMSW and CLTS write only
    /// CR0, which VMX's backend checks too. The entry uses up `check`, the CPU's check that what it
    /// caches under the block's nested root is current (T4), so the next one needs a check of its own.
    /// The block is in canonical form, before the entry and after it, so its control structure names
    /// the permission maps of its own filter (T3). `held` says what the CPU holds in the registers that
    /// hv switches itself, which the guest finds there, and then what it left.
    fn enter(
        &mut self,
        block: &mut Self::Block,
        check: Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
    ) -> (info: ExitInfo)
        requires
            check@.root() == old(block).guest().nested_root,
            old(block).canonical(),
            check@.cpu() == old(self).cpu(),
            old(self).current() == Some(old(block).placement().id),
            old(block).placement().cpu == Some(old(self).cpu()),
            old(self).valid(old(block)),
            old(block).guest().activity.enterable(old(self).caps()),
            old(self).caps().allows(old(block).guest().intercepts),
            old(block).guest().intercepts.nmi,
            old(block).placement().child ==> old(block).guest().intercepts.child_safe(),
            old(block).placement().child ==> old(block).guest().child_owned(),
            old(block).placement().child && old(block).guest().filter.reaches(IA32_SPEC_CTRL)
                ==> Self::switches_spec_ctrl(old(self).runs_on()),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).caps() == old(self).caps(),
            final(self).entry_caps() == old(self).entry_caps(),
            final(self).runs_on() == old(self).runs_on(),
            final(self).current() == old(self).current(),
            final(self).cached() == old(self).cached().insert(old(block).guest().nested_root),
            final(self).linear() == old(self).linear().insert(old(block).guest().vp_tag),
            final(block).placement() == (Placement {
                launched: old(block).placement().launched || info.exit.entered(),
                ..old(block).placement()
            }),
            ran(old(block).guest(), final(block).guest()),
            !info.exit.entered() ==> {
                &&& final(block).guest() == (Guest { injection: None, ..old(block).guest() })
                &&& info.interrupted == old(block).guest().injection
            },
            // The backend hands back no software event whose length doesn't fit its 4 bits:
            // VMX's decoder takes the length of at most 15 bytes (`exits::event`), and SVM's run
            // plans only such events, from EXITINTINFO with the decoded instruction's length
            // (`block::events::interrupted`), or the injection that went in.
            len_fits(old(block).guest().injection) ==> len_fits(info.interrupted),
            info.exit.entered() && info.interrupted == Some(Injection::Nmi)
                ==> !final(block).guest().nmi_blocked,
            (old(block).guest().nmi_blocked || old(block).guest().injection == Some(Injection::Nmi))
                && info.interrupted != Some(Injection::Nmi) ==> final(block).guest().nmi_blocked
                || final(self).iret_ran(),
            old(block).placement().child ==> final(block).guest().reg(Reg::DebugCtl) & !old(
                block,
            ).guest().reg(Reg::DebugCtl) == 0,
            old(block).placement().child ==> final(block).guest().activity == Activity::Active
                || final(block).guest().activity == old(block).guest().activity,
            final(self).valid(final(block)),
            final(self).controls_ok(final(block)) == old(self).controls_ok(old(block)),
            final(block).canonical(),
            forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            forall|b: Self::Block| #[trigger] final(self).valid(&b) == old(self).valid(&b),
            forall|b: Self::Block| #[trigger]
                final(self).controls_ok(&b) == old(self).controls_ok(&b),
            info.wf(),
            // The block keeps hv-spec's report of the exit (`ControlBlock::exit_report`), which
            // gives the delivery that the exit cut short and the exit's instruction length as
            // `info` does (`exit::ExitInfo::reports`): VMX decodes the IDT-vectoring information
            // so (`exits::event`), and SVM EXITINTINFO (`block::events::interrupted`).
            info.reports(final(block).exit_report()),
            // The report gives the exit's own fields as hv-spec's effect of an exit that hv
            // handles itself reads them, in VMX's form (`Exit::described`, #2232): VMX's decoder
            // reads the exit from them (`exits::decode`), and SVM writes them (`Exit::encoded`).
            info.exit.described(final(block).exit_report()),
            // It's the exit that the processor took (`took`), and an unsupported one has its
            // reason: its report fits no other exit that the block allows (`unfit`), or the
            // backend gave the run up (`gave_up`).
            final(self).took(old(block), final(block), info),
            info.exit is Unsupported ==> unfit(final(block).guest(), final(block).exit_report())
                || final(self).gave_up(old(block), final(block), info),
            // So hv takes no NMI twice: it gave up none that `Exit::Nmi` reports.
            final(self).gave_up_on() is Some ==> info.exit is Unsupported,
            old(block).guest().allows_exit(info.exit),
            final(block).guest().cr_exit_ok(info.exit),
            // The guest ran on its own registers (T6, `lemma_own`).
            final(self).own(old(self), old(block), final(block), info),
            // And on what the CPU held in the registers that hv switches itself (T6, `lemma_passes`).
            final(self).passes(old(self), old(held)@, final(held)@),
            // It left XCR0 as it found it, since XSETBV exits, and IA32_XSS where its writes exit
            // by the block's filter (T3).
            keeps(old(held)@, final(held)@, (old(block).guest().filter.msr)(IA32_XSS, true)),
    ;

    /// What the last `enter` gave up that hv acts on all the same (`gave_up_on`). The caller gives an
    /// NMI to hv's NMI handler, before anything unblocks NMIs, and stops hv for a machine check.
    fn given_up(&self) -> (r: Option<GivenUp>)
        ensures
            r == self.gave_up_on(),
    ;

    /// Drops the translations that `f` names (VMX: INVEPT or INVVPID; SVM: ASID flushes).
    fn flush(&mut self, f: Flush)
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).caps() == old(self).caps(),
            final(self).entry_caps() == old(self).entry_caps(),
            final(self).current() == old(self).current(),
            final(self).runs() == old(self).runs(),
            final(self).runs_on() == old(self).runs_on(),
            final(self).cached() == flushed(old(self).cached(), f),
            final(self).linear() == linear_flushed(old(self).linear(), f),
            forall|b: Self::Block| #[trigger] final(self).valid(&b) == old(self).valid(&b),
            forall|b: Self::Block| #[trigger]
                final(self).controls_ok(&b) == old(self).controls_ok(&b),
    ;
}

/// Exit `info` is what `enter` returned on CPU `cpu`, of a run from some block that left block
/// `after` (#3027): the report that `after` keeps describes it (`Exit::described`), the processor
/// took it (`Processor::took`), and an unsupported one has its reason (`unfit`,
/// `Processor::gave_up`). hv-vp requires it where it acts on the exit, so that it handles,
/// forwards, or shuts a VP down only on the exit that `enter` returned.
pub open spec fn returned<P: Processor>(cpu: P, after: P::Block, info: ExitInfo) -> bool {
    &&& info.exit.described(after.exit_report())
    &&& exists|before: P::Block|
        #![trigger cpu.took(&before, &after, info)]
        {
            &&& cpu.took(&before, &after, info)
            &&& info.exit is Unsupported ==> unfit(after.guest(), after.exit_report())
                || cpu.gave_up(&before, &after, info)
        }
}

} // verus!
