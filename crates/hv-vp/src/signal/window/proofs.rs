// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry window's protocol never runs a guest while its CPU holds a request whose kick it
//! acked, and it needs both of hv's rules for that: the NMI handler's rewind, and a child's run that
//! looks for requests only once it cleared the gate.

use vstd::prelude::*;

use super::*;

verus! {

/// The protocol starts in its invariant.
pub proof fn lemma_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}

/// Every step of hv's protocol keeps the invariant.
pub proof fn lemma_next(s: State, t: State, step: Step)
    requires
        inv(s),
        next(s, t, step),
    ensures
        inv(t),
{
    match step {
        Step::Post { request } => {
            assert forall|x: nat| t.posted.contains(x) && t.raised.contains(x) implies t.gate
                || must_take(t) by {
                assert(s.posted.contains(x));
            }
            assert forall|x: nat| t.posted.contains(x) && t.acked.contains(x) implies must_take(t)
                || (t.pc is Ready && t.gate) by {
                assert(s.posted.contains(x));
            }
        },
        Step::Ack { requests } => {
            assert forall|x: nat| t.posted.contains(x) && t.acked.contains(x) implies must_take(t)
                || (t.pc is Ready && t.gate) by {
                if !s.acked.contains(x) {
                    assert(s.raised.contains(x));
                }
            }
        },
        _ => {},
    }
}

/// While a CPU is in its window or runs a guest, it holds no request whose kick it acked: the
/// sender of each request that it holds still kicks it, and a kick that finds a guest running
/// causes an NMI exit.
pub proof fn lemma_running(s: State)
    requires
        inv(s),
        s.pc is Window || s.pc is Guest,
    ensures
        forall|x: nat| s.posted.contains(x) ==> !s.acked.contains(x),
{
}

/// A request whose kick the CPU acked keeps it from the window until its run loop takes the
/// request: the CPU must still take its requests or look for them, or it's at the window's start
/// with the gate set, where the check sends it back.
pub proof fn lemma_acked(s: State, x: nat)
    requires
        inv(s),
        s.posted.contains(x),
        s.acked.contains(x),
    ensures
        must_take(s) || (s.pc is Ready && s.gate),
{
}

/// The states of a run without the rewind: the check finds the gate clear, a sender posts request
/// 0 and sets the gate, the NMI handler acks its kick inside the window, and the CPU enters its
/// vCPU.
pub open spec fn run_without_rewind(i: int) -> State {
    let none = Set::<nat>::empty();
    let zero = none.insert(0);
    let start = State { pc: Pc::Top, gate: false, posted: none, raised: none, acked: none };
    if i == 0 {
        start
    } else if i == 1 {
        State { pc: Pc::Cleared, ..start }
    } else if i == 2 {
        State { pc: Pc::Ready, ..start }
    } else if i == 3 {
        State { pc: Pc::Window, ..start }
    } else if i == 4 {
        State { pc: Pc::Window, posted: zero, ..start }
    } else if i == 5 {
        State { pc: Pc::Window, gate: true, posted: zero, raised: zero, ..start }
    } else if i == 6 {
        State { pc: Pc::Window, gate: true, posted: zero, raised: zero, acked: none.union(zero) }
    } else {
        State { pc: Pc::Guest, gate: true, posted: zero, raised: zero, acked: none.union(zero) }
    }
}

/// Without the rewind, an ack inside the window lets the CPU run its vCPU with the acked request
/// untaken: the sender, acked, stops kicking, and the vCPU runs without the request.
pub proof fn lemma_without_rewind()
    ensures
        ({
            let run = |i: int| run_without_rewind(i);
            let rules = Rules { rewind: false, look_last: true };
            let zero = Set::<nat>::empty().insert(0);
            &&& init(run(0))
            &&& transition(run(0), run(1), Step::Clear, rules)
            &&& transition(run(1), run(2), Step::Take, rules)
            &&& transition(run(2), run(3), Step::Check, rules)
            &&& transition(run(3), run(4), Step::Post { request: 0 }, rules)
            &&& transition(run(4), run(5), Step::Raise { request: 0 }, rules)
            &&& transition(run(5), run(6), Step::Ack { requests: zero }, rules)
            &&& transition(run(6), run(7), Step::Enter, rules)
            &&& run(7).pc is Guest
            &&& run(7).posted.contains(0)
            &&& run(7).acked.contains(0)
        }),
{
    let zero = Set::<nat>::empty().insert(0);
    assert(zero.subset_of(run_without_rewind(5).raised));
}

/// The states of a child's run that looks before it clears the gate: its VP exits, and the run
/// looks, and finds no request. A sender then posts request 0 and sets the gate, and the NMI handler
/// acks its kick. The run clears the gate, whose check then lets the VP enter.
pub open spec fn run_look_first(i: int) -> State {
    let none = Set::<nat>::empty();
    let zero = none.insert(0);
    let start = State { pc: Pc::Guest, gate: false, posted: none, raised: none, acked: none };
    let acked = State { posted: zero, raised: zero, acked: none.union(zero), ..start };
    if i == 0 {
        start
    } else if i == 1 {
        State { pc: Pc::Ready, ..start }
    } else if i == 2 {
        State { pc: Pc::Ready, posted: zero, ..start }
    } else if i == 3 {
        State { pc: Pc::Ready, gate: true, posted: zero, raised: zero, ..start }
    } else if i == 4 {
        State { pc: Pc::Ready, gate: true, ..acked }
    } else if i == 5 {
        State { pc: Pc::Ready, ..acked }
    } else if i == 6 {
        State { pc: Pc::Window, ..acked }
    } else {
        acked
    }
}

/// A child's run that looks before it clears the gate can enter the VP with an acked request
/// untaken: the clear opens the gate that the request's sender set after the look, and the sender,
/// acked, stops kicking. So the root would get its INIT, SIPI or NMI only once the VP next exits.
pub proof fn lemma_look_first()
    ensures
        ({
            let run = |i: int| run_look_first(i);
            let rules = Rules { rewind: true, look_last: false };
            let zero = Set::<nat>::empty().insert(0);
            &&& inv(run(0))
            &&& transition(run(0), run(1), Step::Resume, rules)
            &&& run(1).posted == Set::<nat>::empty()
            &&& transition(run(1), run(2), Step::Post { request: 0 }, rules)
            &&& transition(run(2), run(3), Step::Raise { request: 0 }, rules)
            &&& transition(run(3), run(4), Step::Ack { requests: zero }, rules)
            &&& transition(run(4), run(5), Step::Clear, rules)
            &&& transition(run(5), run(6), Step::Check, rules)
            &&& transition(run(6), run(7), Step::Enter, rules)
            &&& run(7).pc is Guest
            &&& run(7).posted.contains(0)
            &&& run(7).acked.contains(0)
        }),
{
    let zero = Set::<nat>::empty().insert(0);
    assert(zero.subset_of(run_look_first(3).raised));
}

} // verus!
