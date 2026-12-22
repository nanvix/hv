// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a backend offers: the exits it can turn on or off, how hv bounds the time a guest runs,
//! the instructions that guests run natively, and the optional features. Nested VMX under
//! QEMU/WHPX (docs/nested-probe.md) has no preemption timer, APIC virtualization, VMCS shadowing,
//! or PML, and it forces HLT, MWAIT, and MONITOR exiting: hv runs there on the fallbacks that
//! these types describe.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// The exits that hv turns on or off per control block. The others always happen: CPUID, XSETBV,
/// INVD, GETSEC, the virtualization instructions, triple faults, and INIT. VMX can't turn them
/// off, and SVM turns their intercepts on in every control block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Intercepts {
    /// A physical interrupt arrives (VMX: external-interrupt exiting; SVM: the INTR intercept).
    pub external_interrupt: bool,
    /// An NMI arrives (VMX: NMI exiting, with virtual NMIs; SVM: the NMI intercept). hv owns
    /// physical NMIs, so every block has it on (`Processor::enter`).
    pub nmi: bool,
    pub hlt: bool,
    pub mwait: bool,
    pub monitor: bool,
    pub pause: bool,
    /// WBINVD and WBNOINVD.
    pub wbinvd: bool,
    /// RDPMC (VMX: RDPMC exiting; SVM: the RDPMC intercept), which reads performance counters at
    /// CPL 0 whatever CR4.PCE says.
    pub rdpmc: bool,
    /// Moves to and from CR8 (VMX: CR8-load and CR8-store exiting; SVM: the CR8 read and write
    /// intercepts). Without them, a guest's CR8 is the CPU's TPR.
    pub cr8: bool,
    /// The exceptions that exit, a bit per vector (VMX: the exception bitmap; SVM: the exception
    /// intercepts). NMIs follow `nmi` instead.
    pub exceptions: u32,
}

/// The exceptions that a child's VPs always intercept: #DB (1) and #AC (17), which hv reflects
/// into the guest, and #MC (18). Without the first two, a guest can hang its CPU in an endless
/// delivery of one of them, with no exit (CVE-2015-5307, CVE-2015-8104), so a child's VMM can't
/// turn them off. A machine check during a child's run is hv's to report (`Exit::MachineCheck`).
pub const CHILD_EXCEPTIONS: u32 = (1 << 1) | (1 << 17) | (1 << 18);

impl Intercepts {
    /// Every exit in this set is also in `other`.
    pub open spec fn spec_within(self, other: Intercepts) -> bool {
        &&& self.external_interrupt ==> other.external_interrupt
        &&& self.nmi ==> other.nmi
        &&& self.hlt ==> other.hlt
        &&& self.mwait ==> other.mwait
        &&& self.monitor ==> other.monitor
        &&& self.pause ==> other.pause
        &&& self.wbinvd ==> other.wbinvd
        &&& self.rdpmc ==> other.rdpmc
        &&& self.cr8 ==> other.cr8
        &&& self.exceptions & !other.exceptions == 0
    }

    #[verifier::when_used_as_spec(spec_within)]
    pub fn within(self, other: Intercepts) -> (r: bool)
        ensures
            r == self.within(other),
    {
        let external_interrupt = !self.external_interrupt || other.external_interrupt;
        let nmi = !self.nmi || other.nmi;
        let hlt = !self.hlt || other.hlt;
        let mwait = !self.mwait || other.mwait;
        let monitor = !self.monitor || other.monitor;
        let pause = !self.pause || other.pause;
        let wbinvd = !self.wbinvd || other.wbinvd;
        let rdpmc = !self.rdpmc || other.rdpmc;
        let cr8 = !self.cr8 || other.cr8;
        let exceptions = self.exceptions & !other.exceptions == 0;
        external_interrupt && nmi && hlt && mwait && monitor && pause && wbinvd && rdpmc && cr8
            && exceptions
    }

    /// A child's VP may run with these intercepts: physical interrupts and NMIs end its runs
    /// (§4.4, and hv's NMI kicks), #DB, #AC, and #MC exit, and so does RDPMC, since the PMU is
    /// hidden from children (hv injects #GP). CR8 accesses exit too, so that a child never reads or
    /// sets the CPU's TPR, which belongs to the root. HLT exits as well, so that hv completes it
    /// and the VMM, which owns a child's halts, learns of each one (`X64_HALT`): a child's VP never
    /// halts in its control block. MONITOR and MWAIT exit too (`idle_exits`).
    pub open spec fn spec_child_safe(self) -> bool {
        self.external_interrupt && self.nmi && self.rdpmc && self.cr8 && self.hlt
            && self.idle_exits() && self.exceptions & CHILD_EXCEPTIONS == CHILD_EXCEPTIONS
    }

    /// MONITOR and MWAIT exit (VMX: MONITOR and MWAIT exiting; SVM: their intercepts, which catch
    /// MONITORX and MWAITX too), and hv raises #UD for them in a child, as on a processor without
    /// them, since a child's CPUID hides them: so no child takes its CPU out of C0 itself. On AMD's
    /// Family 17h and Hygon's Family 18h processors, a thread that leaves C0 lets its SMT sibling
    /// use the return predictions that it left (CVE-2022-27672). Opaque, so that the proofs that
    /// only carry a child's intercepts, as hv-vp's run loop does, don't unfold it: only `for_child`
    /// and `child_safe` reveal it.
    #[verifier::opaque]
    pub open spec fn idle_exits(self) -> bool {
        self.mwait && self.monitor
    }

    #[verifier::when_used_as_spec(spec_child_safe)]
    pub fn child_safe(self) -> (r: bool)
        ensures
            r == self.child_safe(),
    {
        proof {
            reveal(Intercepts::idle_exits);
        }
        self.external_interrupt && self.nmi && self.rdpmc && self.cr8 && self.hlt && self.mwait
            && self.monitor && self.exceptions & CHILD_EXCEPTIONS == CHILD_EXCEPTIONS
    }

    /// These intercepts with those that every child needs added: what hv runs a child's VP with,
    /// whatever the child's VMM asked for.
    pub fn for_child(self) -> (r: Intercepts)
        ensures
            r.child_safe(),
            self.within(r),
            r == (Intercepts {
                external_interrupt: true,
                nmi: true,
                rdpmc: true,
                cr8: true,
                hlt: true,
                mwait: true,
                monitor: true,
                exceptions: self.exceptions | CHILD_EXCEPTIONS,
                ..self
            }),
    {
        proof {
            proofs::lemma_add_child_exceptions(self.exceptions);
            reveal(Intercepts::idle_exits);
        }
        Intercepts {
            external_interrupt: true,
            nmi: true,
            rdpmc: true,
            cr8: true,
            hlt: true,
            mwait: true,
            monitor: true,
            exceptions: self.exceptions | CHILD_EXCEPTIONS,
            ..self
        }
    }
}

/// How hv bounds the time that a guest runs before control comes back to hv.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimeBound {
    /// A guest timer that exits when it expires (VMX: the preemption timer).
    GuestTimer,
    /// Physical interrupts alone: with external-interrupt exits on, the next one, such as the
    /// root's LAPIC timer interrupt, ends the run. The fallback under nested VMX and on SVM.
    ExternalInterrupt,
}

/// The instructions that a guest executes natively where the backend lets it (VMX: the secondary
/// controls that enable them, without which they raise #UD in a guest; SVM: unless intercepted):
/// in every control block, except `user_wait`, which only the root's blocks get. hv hides the
/// others from guests' CPUID.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Native {
    pub rdtscp: bool,
    pub invpcid: bool,
    /// XSAVES and XRSTORS. A child runs with its own IA32_XSS, which hv switches at every world
    /// switch (0 in v0), so they reach only the child's own state components.
    pub xsaves: bool,
    /// TPAUSE, UMONITOR, and UMWAIT, in the root's blocks only: they raise #UD in a child's, since
    /// hv doesn't switch IA32_UMWAIT_CONTROL, whose time limit ends their waits and shows in their
    /// result (CF).
    pub user_wait: bool,
}

/// A backend's capabilities, the same on every CPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caps {
    /// The exits that are always on (nested VMX: HLT, MWAIT, and MONITOR).
    pub forced: Intercepts,
    /// The exits that can be on (nested VMX: all but WBINVD).
    pub available: Intercepts,
    pub time_bound: TimeBound,
    /// A guest can be entered halted (VMX: the HLT activity state), so that hv resumes a guest
    /// halted after a forced HLT exit, rather than waiting for its next interrupt itself.
    pub halt_state: bool,
    /// The instructions that guests execute natively.
    pub native: Native,
    /// APIC virtualization (VMX: APICv; SVM: AVIC).
    pub apic_virtualization: bool,
    /// Posted interrupts (VMX: posted-interrupt processing; SVM: AVIC doorbells).
    pub posted_interrupts: bool,
    /// Control-block shadowing for guest hypervisors (VMX: VMCS shadowing).
    pub shadowing: bool,
    /// Logging of the guest frames that guests write (VMX: PML).
    pub dirty_logging: bool,
    /// The physical-address width (VMX: MAXPHYADDR, less TME's key-ID bits): the physical
    /// addresses in a block's controls lie below 2^`phys_width`.
    pub phys_width: u64,
    /// The largest VP tag (`Guest::vp_tag`): tags run from 1 (VMX: VPIDs to FFFFh; SVM: to FFFFh
    /// too, since the backend gives each of its ASIDs on a CPU one VP tag and one nested root).
    pub max_vp_tag: u64,
}

impl Caps {
    /// The backend accepts intercepts `x`: all the forced exits, and only available ones.
    pub open spec fn spec_allows(self, x: Intercepts) -> bool {
        self.forced.within(x) && x.within(self.available)
    }

    #[verifier::when_used_as_spec(spec_allows)]
    pub fn allows(self, x: Intercepts) -> (r: bool)
        ensures
            r == self.allows(x),
    {
        self.forced.within(x) && x.within(self.available)
    }

    /// A run with intercepts `x` ends within a bounded time: at the guest timer, if hv armed one,
    /// or else at the next physical interrupt.
    pub open spec fn bounds_time(self, x: Intercepts, timer_armed: bool) -> bool {
        x.external_interrupt || (timer_armed && self.time_bound is GuestTimer)
    }
}

} // verus!
