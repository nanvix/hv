// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The log of a child's run: the calls that it made of its host and that leave nothing else for the
//! proofs to see (T6, #3026).
//!
//! What most of the host's functions do shows: they return a value, or change the record. An IBPB
//! drops the CPU's branch predictions, which no value here has, so a run that completed the VP's WRMSR
//! without it would look just like one that did it. So `Host::ibpb` takes the run's log (`Calls`) and
//! adds itself to it (`Call`). So do the calls that tell hv of the run, for its watchdog, its exit
//! counts, and its NMI work (`Host::entering`, `Host::exited`, `Host::nmi`), which return nothing. So does
//! the read of the windows that the VMM asked for (`Host::asked`), with the windows that it returned, so
//! that the windows that an entry's plan opens are those of a read that hv made (`steps::opens`). So does
//! the look for what ends the run, where it found nothing: `Host::reopen`, which opens the CPU's entry
//! gate first, and `HeldBus::is_stale` (`steps::looked`). Each planned entry asks for a look of its own,
//! before its check, so that work which comes later finds the gate closed (`signal::window`). So do the
//! answers that decide where an exit goes, with what they said: whether the partition's MSR policy covers
//! an MSR (`Host::covered`), the hypercall MSR's value (`Host::page_read`), and whether its hypercall
//! policy lists a call (`Host::fast_call`), so that the exit's step goes by the answers that hv got
//! (`steps::Asked`), and the RDMSR of a page's MSR, by the value that it read. The run's
//! steps say which calls hv has to make for them, and in which order (`steps::Step::calls`), and the run
//! ends with exactly those in its log (`super::run`): none is left out, and none is made twice, or for
//! nothing.
//!
//! The order says that a call came before the VP ran on, since the log has the run's entries, too, by
//! what each of them needs: `Host::refresh`'s check of the CPU's cached translations, whose token
//! `Processor::enter` uses up. If hv makes no entry with it, the token goes to the log instead
//! (`Calls::unused`). So an entry that the steps don't have would leave a check in the log that they
//! don't ask for. The other way round, each entry that a step has asks for `Host::entering`, which the
//! run makes right before the entry, and the CPU's own record of its guests' runs shows that hv made
//! each one in which a step has the VP's guest run, as it did for any exit of the guest's own
//! (`super::runs`). Of an entry without a run, as where hv-svm finds the NMI window open and makes the
//! exit itself, the steps alone tell.
//!
//! No verified code can make a log, since its field is private, and nothing here returns one. hv's glue
//! hands each dispatch an empty one, so the run has no other log that a call could go to.

#[cfg(verus_keep_ghost)]
use hv_virt::flush::Refreshed;
use vstd::prelude::*;

use super::Windows;
#[cfg(verus_keep_ghost)]
use super::held::NoMark;

verus! {

/// A call that a run made of its host.
pub enum Call {
    /// The opening of the CPU's entry gate, after which hv found that it owes the root nothing on the
    /// CPU (`Host::reopen`). One that found something isn't here.
    Reopen,
    /// A look that found no other VP's TLB flush's mark on the VP (`HeldBus::is_stale`). One that found
    /// a mark isn't here.
    Unmarked,
    /// The check of what the CPU caches for the VP, before an entry, which gave the entry's token
    /// (`Host::refresh`). The one for a closing partition gives none, and isn't here.
    Refresh,
    /// No call: hv made no entry with the token of the last check, which is gone (`Calls::unused`).
    Unused,
    /// The VP's IBPB (`Host::ibpb`).
    Ibpb,
    /// The VP's entry, right before it (`Host::entering`).
    Entering,
    /// An exit that reached the processor, right after it (`Host::exited`).
    Exited,
    /// An NMI's exit, which hv's NMI handler takes (`Host::nmi`).
    Nmi,
    /// The windows that the VMM asked for, which an entry's plan read (`Host::asked`).
    Windows(Windows),
    /// Whether the partition's MSR policy covers the MSR (`Host::covered`).
    Covered(u32, bool),
    /// The value of a synthetic MSR that places a page, from the VP directory's mirror
    /// (`Host::page_read`).
    Page(u32, u64),
    /// Whether the partition's hypercall policy lists the call code (`Host::fast_call`).
    Listed(u16, bool),
}

/// The calls that a run made of its host, in their order (`made`).
pub tracked struct Calls {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost made: Seq<Call>,
}

impl Calls {
    /// The calls.
    pub closed spec fn made(self) -> Seq<Call> {
        self.made
    }

    /// Records that hv makes no entry with `check`, the last check's token, by taking it.
    pub proof fn unused(tracked &mut self, tracked check: Refreshed<'_>)
        ensures
            final(self).made() == old(self).made().push(Call::Unused),
    {
        self.made = self.made.push(Call::Unused);
    }

    /// Records that a look found no mark on the VP, by taking the look's witness, `mark`, which only
    /// `HeldBus::is_stale` makes.
    pub proof fn unmarked(tracked &mut self, tracked mark: NoMark)
        ensures
            final(self).made() == old(self).made().push(Call::Unmarked),
    {
        self.made = self.made.push(Call::Unmarked);
    }
}

} // verus!
