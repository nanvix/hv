// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a backend offers: the exits it can turn on or off, how hv bounds the time a guest runs,
//! the instructions that guests run natively, and the optional features. Nested VMX under
//! QEMU/WHPX (docs/nested-probe.md) has no preemption timer, APIC virtualization, VMCS shadowing,
//! or PML, and it forces HLT, MWAIT, and MONITOR exiting: hv runs there on the fallbacks that
//! these types describe.

use vstd::prelude::*;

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
    pub nmi: bool,
    pub hlt: bool,
    pub mwait: bool,
    pub monitor: bool,
    pub pause: bool,
    /// WBINVD and WBNOINVD.
    pub wbinvd: bool,
}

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
        external_interrupt && nmi && hlt && mwait && monitor && pause && wbinvd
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

/// The instructions that a guest executes natively where the backend lets it, in every control
/// block (VMX: the secondary controls that enable them, without which they raise #UD in a guest;
/// SVM: unless intercepted). hv hides the others from guests' CPUID.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Native {
    pub rdtscp: bool,
    pub invpcid: bool,
    /// XSAVES and XRSTORS.
    pub xsaves: bool,
    /// TPAUSE, UMONITOR, and UMWAIT.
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
