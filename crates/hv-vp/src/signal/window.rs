// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How a request for a CPU's root vCPU reaches the vCPU while the CPU runs a guest, the vCPU or a
//! child's VP, as a transition system (docs/architecture/boot.md, "AP start"). A request is an INIT
//! or a SIPI in the CPU's latch, or an NMI for the vCPU.
//!
//! - A sender posts its request, then sets the CPU's gate, then kicks the CPU with an NMI, which it
//!   repeats until the CPU's mailbox acks the kick. For an NMI that no kick explains, hv is the
//!   sender: it posts an NMI for the vCPU and sets the gate, and its own ack covers that request.
//!   A kick can also bring the vCPU nothing, such as the one for an interrupt at a child's VP: its
//!   sender sets the gate for a request that nobody posts.
//! - The CPU's run loop clears the gate, then takes its requests and handles them, then enters the
//!   vCPU through the entry window. The window starts with a check of the gate, goes back to the
//!   run loop if the gate is set, and ends with the VM entry. Most VM exits start the loop over.
//! - After the others (`Resume`), the CPU goes to the window again without a turn of the loop, with
//!   the gate as it is. A child's run does so from the vCPU's exit for DispatchVp, which starts the
//!   run, and from each exit of its VP that hv handles itself. Under SVM, hv-svm does so for either
//!   guest, after an exit that it handles by itself.
//! - A kick's sender set the gate, so for a child's VP to enter again after a kick, its run has to
//!   clear the gate too. It then looks for requests, and leaves them to the run loop (`Look`): if
//!   there's one, the run ends, and the loop starts over. hv doesn't do that yet: a kick's exit ends
//!   a child's run (#2892).
//! - hv acks kicks in its NMI handler, or in the run loop after an NMI exit. When the NMI handler
//!   interrupts the window, it returns to the window's start, so the check runs again.
//!
//! `proofs` shows that a CPU never runs a guest while it holds a request whose kick it acked: such
//! a request keeps the CPU from the window until the run loop takes it. The sender of any other
//! request that the CPU holds kicks it again, and a kick that finds a guest running causes an NMI
//! exit, since NMIs are never blocked in hv's guests. Under VMX, they run with NMI exiting and
//! virtual NMIs (SDM Vol. 3C §29.7.1). Under SVM, their blocks intercept NMIs, and an NMI that hv
//! injects doesn't block the next ones (APM Vol. 2 §15.20).
//!
//! hv keeps two rules for that (`Rules`), and without either, the CPU could enter a guest with an
//! acked request untaken, and no kick would follow to bring it back:
//! - without the rewind, after an ack inside the window. Only VMX needs it: under SVM, GIF is clear
//!   from the gate's check until VMRUN, so NMIs, and hv's acks with them, wait until the guest runs;
//! - with a child's run that looks before it clears the gate, after a request whose kick is acked
//!   in between: the clear then opens the gate that the request's sender had set.
//!
//! Each step is atomic, and the steps are sequentially consistent, which hv's x86 code provides
//! (SDM Vol. 3A §11.2.2). The latch is locked, and the run loop clears the gate with an xchg, which
//! the take's later reads can't pass. A sender's stores to the latch, the gate, and the mailbox
//! become visible in that order, and its MFENCE;LFENCE before the ICR write, which x2APIC mode
//! doesn't serialize, makes them visible before the kick (§13.12.3). The run loop takes its
//! requests in turn (the latch, then the NMI flag), and `Take` is its first read: past the take,
//! every request that hv holds is posted in the model too. A child's run would look at the two in
//! turn as well. `Look` is the read that finds a request, or the first one if neither does: only the
//! CPU's own run loop takes requests, so one that neither read finds wasn't posted at the first.
//! hv's entry window (its assembly) and its NMI handler's rewind are trusted to take the steps
//! `Gated`, `Check`, `Enter`, and `Ack` as `transition` states them.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// Where a CPU is, relative to its next VM entry.
pub enum Pc {
    /// In hv's run loop, which must clear the gate and then take its requests before it checks the
    /// gate: after a VM exit, or when the check sent it back.
    Top,
    /// In hv's run loop, which cleared the gate and must take its requests before it checks it, or
    /// in a child's run, which cleared it and must look for them first.
    Cleared,
    /// In hv's run loop, which cleared the gate and then took its requests (more than once while
    /// the vCPU waits for a SIPI), or before an entry without a turn of the loop (`Resume`): it may
    /// check the gate, at the window's start.
    Ready,
    /// In the entry window, past the check, which found the gate clear: the VM entry comes next.
    Window,
    /// Running a guest: the vCPU, or a child's VP in its dispatch.
    Guest,
}

/// The protocol's state at one CPU. Each request that a sender posts has an ID of its own.
pub struct State {
    pub pc: Pc,
    pub gate: bool,
    /// The requests that were posted and not taken yet.
    pub posted: Set<nat>,
    /// The requests whose sender set the gate after posting them.
    pub raised: Set<nat>,
    /// The requests whose kick the CPU's mailbox acked.
    pub acked: Set<nat>,
}

/// What hv does that the protocol needs, as `proofs` shows.
pub struct Rules {
    /// The NMI handler returns to the window's start if it interrupted the window.
    pub rewind: bool,
    /// A child's run looks for requests after it cleared the gate, rather than before.
    pub look_last: bool,
}

/// A step of the protocol.
pub enum Step {
    /// A sender posts `request`, which is new. Setting the gate and kicking come after.
    Post { request: nat },
    /// The sender of `request` sets the gate, after posting the request and before kicking.
    Raise { request: nat },
    /// hv's NMI handling, which runs only outside a guest (in the NMI handler, or in the run loop
    /// after an NMI exit), acks the kicks of `requests` (none, for an NMI that no kick explains).
    /// With the rewind, the NMI handler returns to the window's start if it interrupted the window.
    Ack { requests: Set<nat> },
    /// The run loop, or a child's run, clears the gate, with a fence that its later reads can't pass.
    Clear,
    /// The run loop takes the posted requests and handles them.
    Take,
    /// The window's check finds the gate set and goes back to the top of the run loop, where a
    /// child's run ends.
    Gated,
    /// The window's check finds the gate clear.
    Check,
    /// The VM entry: the CPU runs its vCPU, or a child's VP.
    Enter,
    /// A VM exit, such as the NMI exit of a kick that finds the vCPU running, or a VM entry that
    /// failed: the CPU is back at the top of its run loop, as it is once a child's run ends.
    Exit,
    /// A VM exit after which the CPU goes to the window again without a turn of its run loop, with
    /// the gate as it is: the vCPU's for the DispatchVp that starts a child's run; one of the VP's
    /// that hv handles itself, a kick's NMI exit among them; or, under SVM, one of either guest that
    /// hv-svm handles by itself. The CPU may check the gate, or a child's run may clear it first.
    Resume,
    /// A child's run, which cleared the gate, looks for requests, and takes none: with none, it may
    /// check the gate, and otherwise the run ends, and the CPU is back at the top of its run loop.
    Look,
}

/// Whether the CPU is in hv, outside the window.
pub open spec fn in_loop(pc: Pc) -> bool {
    pc is Top || pc is Cleared || pc is Ready
}

/// Whether the CPU must still clear the gate, or take its requests (a child's run: look for them),
/// before it can check the gate.
pub open spec fn must_take(s: State) -> bool {
    s.pc is Top || s.pc is Cleared
}

/// A CPU's state when its run loop starts, with any requests posted.
pub open spec fn init(s: State) -> bool {
    s.pc is Top
}

/// Whether `step` takes the protocol from `s` to `t`, under `rules`.
pub open spec fn transition(s: State, t: State, step: Step, rules: Rules) -> bool {
    match step {
        Step::Post { request } => {
            &&& !s.raised.contains(request)
            &&& !s.acked.contains(request)
            &&& t == State { posted: s.posted.insert(request), ..s }
        },
        Step::Raise { request } => t == State { gate: true, raised: s.raised.insert(request), ..s },
        Step::Ack { requests } => {
            &&& !(s.pc is Guest)
            &&& requests.subset_of(s.raised)
            &&& t == State {
                pc: if rules.rewind && s.pc is Window {
                    Pc::Ready
                } else {
                    s.pc
                },
                acked: s.acked.union(requests),
                ..s
            }
        },
        Step::Clear => {
            &&& in_loop(s.pc)
            &&& t == State {
                // A child's run that looked before it clears the gate checks the gate next.
                pc: if s.pc is Ready && !rules.look_last {
                    Pc::Ready
                } else {
                    Pc::Cleared
                },
                gate: false,
                ..s
            }
        },
        Step::Take => {
            &&& in_loop(s.pc)
            &&& t == State {
                pc: if s.pc is Cleared {
                    Pc::Ready
                } else {
                    s.pc
                },
                posted: Set::empty(),
                ..s
            }
        },
        Step::Gated => {
            &&& s.pc is Ready
            &&& s.gate
            &&& t == State { pc: Pc::Top, ..s }
        },
        Step::Check => {
            &&& s.pc is Ready
            &&& !s.gate
            &&& t == State { pc: Pc::Window, ..s }
        },
        Step::Enter => {
            &&& s.pc is Window
            &&& t == State { pc: Pc::Guest, ..s }
        },
        Step::Exit => {
            &&& (s.pc is Window || s.pc is Guest)
            &&& t == State { pc: Pc::Top, ..s }
        },
        Step::Resume => {
            &&& s.pc is Guest
            &&& t == State { pc: Pc::Ready, ..s }
        },
        Step::Look => {
            &&& s.pc is Cleared
            &&& t == State {
                pc: if s.posted == Set::<nat>::empty() {
                    Pc::Ready
                } else {
                    Pc::Top
                },
                ..s
            }
        },
    }
}

/// A step of hv's protocol, which keeps both rules.
pub open spec fn next(s: State, t: State, step: Step) -> bool {
    transition(s, t, step, Rules { rewind: true, look_last: true })
}

/// The protocol's invariant. A posted request whose sender set the gate keeps the gate set, unless
/// the CPU must still take its requests, or look for them. A posted request whose kick was acked
/// keeps the CPU from the window: it must still take its requests or look for them, or it's at the
/// window's start with the gate set.
pub open spec fn inv(s: State) -> bool {
    &&& forall|x: nat| s.posted.contains(x) && s.raised.contains(x) ==> s.gate || must_take(s)
    &&& forall|x: nat|
        s.posted.contains(x) && s.acked.contains(x) ==> must_take(s) || (s.pc is Ready && s.gate)
}

} // verus!
