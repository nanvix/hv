// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Control blocks (VMX: the VMCS, with the general registers that hv saves beside it; SVM: the
//! VMCB): one VP's guest state and controls, which hv reads and writes through typed accessors,
//! and where the block stands with the CPUs, which `Processor` changes.

#[cfg(verus_only)]
use hv_hwspec::regs::Reg as HwReg;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::caps::Caps;
use crate::caps::Intercepts;
use crate::event::{Interruptibility, Plan};
#[cfg(verus_only)]
use crate::filter::spec::Filter;
#[cfg(verus_only)]
use crate::guest::spec::Guest;
use crate::guest::{Activity, Fixed, Owned, Reg};

#[cfg(verus_keep_ghost)]
pub mod spec;

#[cfg(verus_only)]
use hv_spec::exit::ExitInfo as ExitReport;
#[cfg(verus_only)]
use spec::Placement;

verus! {

/// A VP's control block. The setters don't keep the block valid for an entry: hv checks a block
/// that it changed before it enters it (`Processor::check`).
pub trait ControlBlock {
    /// An intercept filter that the backend built from a `filter::FilterPolicy` (VMX: the MSR and
    /// I/O bitmaps' frames). Blocks share filters, which don't change once built.
    type Filter;

    /// The guest state and controls.
    spec fn guest(&self) -> Guest;

    spec fn placement(&self) -> Placement;

    /// hv-spec's report of the block's last exit (`Processor::enter`): for an exit that reached
    /// the processor, the backend's decoding of what the processor saved; for one that didn't, or
    /// whose state the backend put back, `exit::ExitInfo::report`.
    spec fn exit_report(&self) -> ExitReport;

    /// What `filter` intercepts. A backend builds a filter from a policy as `filter::spec::built`
    /// states.
    spec fn filter_view(filter: &Self::Filter) -> Filter;

    /// `filter` is usable on every CPU with `caps` (VMX: its bitmaps' frames are 4-KByte aligned
    /// and below 2^`caps.phys_width`).
    spec fn filter_wf(filter: &Self::Filter, caps: Caps) -> bool;

    /// The filter that the block holds is usable on every CPU with `caps`: `set_filter` makes it
    /// `filter_wf` of the new filter, and every other operation keeps it (`spec::controls_wf`).
    spec fn filter_ok(&self, caps: Caps) -> bool;

    /// A filter can let accesses to `msr` run natively: MSRs 0 to 1FFFh and C000_0000h to
    /// C000_1FFFh, on VMX and on SVM. Accesses to other MSRs always exit, SVM's C001_0000h to
    /// C001_1FFFh among them. SVM keeps EFER.SVME set in the VMCB, outside the view, so its backend
    /// completes, itself, the IA32_EFER accesses that a filter lets run natively: those don't exit
    /// either.
    spec fn msr_covered(msr: u32) -> bool;

    /// The bits that the backend keeps set in a guest's actual CR0, CR4, and IA32_EFER, whatever
    /// the guest writes, and that the view holds (`Fixed`): CR0.NE and CR4.VMXE under VMX, none
    /// under SVM.
    spec fn spec_fixed() -> Fixed;

    /// A backend fixes at most CR0.NE and CR4.VMXE, and no bit of IA32_EFER, so the bits that hv
    /// owns of a guest's CR0 and CR4 can hold them, and the guest reads its own values of them from
    /// their shadows.
    proof fn lemma_fixed()
        ensures
            Self::spec_fixed().cr0 & !0x20u64 == 0,
            Self::spec_fixed().cr4 & !0x2000u64 == 0,
            Self::spec_fixed().efer == 0,
    ;

    /// The bits that the backend keeps set (`spec_fixed`), for hv's code.
    fn fixed() -> (f: Fixed)
        ensures
            f == Self::spec_fixed(),
    ;

    /// Whether the backend keeps each guest's own value of the processor's register `r`, where
    /// `spec_ctrl` says whether hv switches IA32_SPEC_CTRL: at each entry of a block, the guest
    /// finds in `r` what it left there at its last exit, or what hv has set in the block since, but
    /// for bits that the processor itself fixes. It never finds another guest's value. Two cases
    /// differ:
    /// - Where hv put the block back as it was before an entry, the guest finds what the block held
    ///   then. But under VMX, the root finds in CR2, DR0 to DR3, and DR6 what it left there, since
    ///   they stay in the processor, and its block doesn't hold them.
    /// - An instruction that hv steps the guest over under SVM (hv-svm's `step`) runs with hv's
    ///   RFLAGS.TF, DR6.BS, and IA32_DEBUGCTL.BTF.
    ///
    /// This is the backend's claim, not a proof that the switch happens. Its processor half is what
    /// the processor's own transitions switch, for the controls that the backend enters with, as
    /// hv-hwspec's model of them has it. Under SVM, VMLOAD and VMSAVE count among them, though the
    /// trampoline has to run those two. Its code half is a list of what the backend's code switches
    /// around them. What makes that list true is the word of the trusted entry and exit stubs, and
    /// of the MOVs of CR2 and the debug registers (docs/TRUSTED.md), and the contracts of the code
    /// that runs them: each backend's `Processor::enter` has one for the registers that it switches,
    /// but for the few that docs/theorem-coverage.md names (T6, #3017, #3026).
    spec fn switches(r: HwReg, spec_ctrl: bool) -> bool;

    /// What the processor holds in register `r`, one that the backend switches, while the guest that hv
    /// sees as `g` runs on its own registers (T6): the guest's value, as a number, in the form that the
    /// backend's entries and exits move, and, of a general register, on the bits that the guest's mode
    /// has. It goes by `g`'s registers alone (`Processor::lemma_held`). It's for a child: under VMX,
    /// the root's CR2 and debug registers stay in the processor, and its block doesn't hold them.
    spec fn held(g: Guest, r: HwReg) -> int;

    /// Whether the backend's entries and exits leave the processor's register `r` alone: the guest
    /// finds in it what the processor held when hv called `Processor::enter`, and after the exit
    /// the processor holds what the guest left. So hv can switch `r` around the runs of a block,
    /// as hv-vp does for a child's. This is the backend's claim, with the same two halves. Where
    /// the manual doesn't say what the transitions do with a register, as the APM doesn't of CET's,
    /// the backend claims neither this nor `switches`.
    spec fn untouched(r: HwReg) -> bool;

    /// Whether the backend switches the SYSCALL MSRs and IA32_KERNEL_GS_BASE (`spec::syscall_msr`),
    /// whose values the block then holds (`Guest::syscall`), or leaves them alone. SVM's VMLOAD and
    /// VMSAVE move them, and no transition of VMX's does.
    spec fn switches_syscall() -> bool;

    /// Whether the backend switches these MSRs (`switches_syscall`), for hv's code.
    fn syscall_in_block() -> (r: bool)
        ensures
            r == Self::switches_syscall(),
    ;

    /// The block holds these MSRs exactly where the backend switches them.
    proof fn lemma_syscall(&self)
        ensures
            self.guest().syscall is Some == Self::switches_syscall(),
    ;

    /// Every backend switches the registers that hv leaves to it (`spec::backend_switched`), and
    /// leaves alone the ones that hv switches around a child's runs (`spec::backend_untouched`). It
    /// does one or the other with the SYSCALL MSRs and IA32_KERNEL_GS_BASE, with all of them alike,
    /// and both with no register.
    proof fn lemma_switches(r: HwReg, spec_ctrl: bool)
        ensures
            spec::backend_switched(r, spec_ctrl) ==> Self::switches(r, spec_ctrl),
            spec::backend_untouched(r) ==> Self::untouched(r),
            spec::syscall_msr(r) ==> if Self::switches_syscall() {
                Self::switches(r, spec_ctrl)
            } else {
                Self::untouched(r)
            },
            Self::untouched(r) ==> !Self::switches(r, spec_ctrl),
    ;

    /// The state beyond the view follows, in canonical form, from whose VP the block holds and from
    /// the view (VMX: the interrupt shadow's kind from RFLAGS.IF, the bits of the pending debug
    /// exceptions that `Reg::PendingDebug` leaves out from it and DR7, the link pointer, the
    /// reserved bits of the access rights and the descriptor-table limits, the XSS-exiting bitmap
    /// from whether the VP is a child's, and the page-fault error-code mask and match, both 0). And
    /// the controls name the maps of the block's own filter (VMX: its I/O and MSR bitmaps; SVM: its
    /// two permission maps), so that the processor exits where the filter says. And under SVM, the
    /// block keeps no ASID under which the processor may cache what hv has to flush since it changed
    /// the guest's paging registers. Every operation keeps all of it, so the entry checks on a
    /// canonical block's guest read only its view (`Processor::lemma_valid_splits`).
    spec fn canonical(&self) -> bool;

    /// Every register of the view fits its width (`Reg::fits`), as the setters and the backend's
    /// fields keep them.
    proof fn lemma_regs_fit(&self)
        ensures
            forall|r: Reg| r.wf() ==> #[trigger] r.fits(self.guest().reg(r)),
    ;

    /// A register that isn't well-formed reads 0: the view maps only well-formed ones.
    proof fn lemma_absent(&self)
        ensures
            forall|r: Reg| !r.wf() ==> #[trigger] self.guest().reg(r) == 0,
    ;

    fn reg(&self, r: Reg) -> (v: u64)
        requires
            r.wf(),
        ensures
            v == self.guest().reg(r),
            r.fits(v),
    ;

    fn set_reg(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r.fits(v),
        ensures
            final(self).guest() == old(self).guest().with_reg(r, v),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;

    fn activity(&self) -> (a: Activity)
        ensures
            a == self.guest().activity,
    ;

    /// Sets the activity. hv sets `WaitForSipi` only when it emulates an INIT, so that setting
    /// also discards what INIT discards and the view doesn't hold (VMX: blocking by SMI and by
    /// enclave interruption, and the pending debug exceptions that `Reg::PendingDebug` leaves out,
    /// an enabled breakpoint and RTM). INIT's registers, `Reg::PendingDebug` among them, hv sets
    /// itself.
    fn set_activity(&mut self, a: Activity)
        ensures
            final(self).guest() == (Guest { activity: a, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;

    fn interruptibility(&self) -> (i: Interruptibility)
        ensures
            i == self.guest().interruptibility(),
    ;

    /// Sets the blocking that the guest's last instruction leaves (`shadow`), and NMI blocking:
    /// hv clears the shadow when it completes an instruction for the guest.
    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool)
        ensures
            final(self).guest() == (Guest { shadow, nmi_blocked, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;

    /// Sets the injection and the windows of the next entry (`event::plan`).
    fn set_plan(&mut self, p: Plan)
        ensures
            final(self).guest() == old(self).guest().with_plan(p),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;

    fn set_intercepts(&mut self, x: Intercepts)
        ensures
            final(self).guest() == (Guest { intercepts: x, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;

    fn set_filter(&mut self, filter: &Self::Filter)
        ensures
            final(self).guest() == (Guest {
                filter: Self::filter_view(filter),
                ..old(self).guest()
            }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == Self::filter_wf(filter, c),
    ;

    /// The bits of CR0 and CR4 that hv owns, and what the guest reads for them: the guest reads
    /// a register's owned bits from the shadow and the others from its actual value.
    fn cr_ownership(&self) -> (r: (Owned, Owned))
        ensures
            r == (self.guest().cr0_owned, self.guest().cr4_owned),
    ;

    /// Sets the bits of CR0 and CR4 that hv owns, and what the guest reads for them.
    fn set_cr_ownership(&mut self, cr0: Owned, cr4: Owned)
        ensures
            final(self).guest() == (Guest { cr0_owned: cr0, cr4_owned: cr4, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;

    /// Arms the guest timer for `deadline`, in the CPU's TSC ticks, or disarms it.
    fn set_timer(&mut self, deadline: Option<u64>)
        ensures
            final(self).guest() == (Guest { timer: deadline, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;

    /// Sets the guest's TSC offset: its TSC then reads as the CPU's plus `offset`, modulo 2^64.
    fn set_tsc_offset(&mut self, offset: u64)
        ensures
            final(self).guest() == (Guest { tsc_offset: offset, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;

    /// The root of the partition's nested tables (`set_translation`).
    fn nested_root(&self) -> (r: u64)
        ensures
            r == self.guest().nested_root,
    ;

    /// The VP's tag (`set_translation`).
    fn vp_tag(&self) -> (t: u64)
        ensures
            t == self.guest().vp_tag,
    ;

    /// Sets the root of the partition's nested tables and the VP's tag.
    fn set_translation(&mut self, nested_root: u64, vp_tag: u64)
        ensures
            final(self).guest() == (Guest { nested_root, vp_tag, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    ;
}

} // verus!
