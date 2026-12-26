// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The kick of a remote TLB flush (hv-spec's `exit::flush`): a flushing VP marks its targets stale,
//! kicks the CPUs that run them, and waits until each kicked target has left that run, as an unmap
//! waits for the CPUs that it kicks (`hv_shootdown::partition::Slot::wait`).
//!
//! The atomics are sequentially consistent, which the arguments below rely on:
//!
//! - A flush marks a target before it reads the target's runner, and a dispatch publishes its run
//!   before it takes the VP's mark (`Directory::mark_stale`), so a run that the flush doesn't see
//!   takes the mark, and drops the VP's translations before the VP runs.
//! - A first kick alone ends no run. A flush marks a target before it closes the entry gate of the
//!   CPU that runs it, and a run opens a gate that's closed before it looks for its VP's mark
//!   (`Directory::is_stale`). So the kicked run finds the mark, or the closed gate holds its next
//!   entry back, and either ends it. It leaves the mark to the VP's next dispatch.
//! - A target that no longer runs where the flush saw it, or whose mark a take cleared, drops its
//!   translations before it runs again: a dispatch takes the mark before its first entry, and a
//!   flushing VP takes its own when its flush ends (`finish_flush`).
//! - Two VPs that flush each other would each wait in hv for the other to leave its run. A flush
//!   therefore sets its VP's flushing bit before it marks, and stops waiting for a target whose bit
//!   is set, as hv-spec's `flushed` passes over a target whose own flush is in progress. That
//!   target clears its bit before it takes its own mark (`finish_flush`), so a flush that saw the
//!   bit marked the target before its take, which then sees the mark.

use hv_intrinsics::cpu::pause;
use hv_shootdown::partition::Kick;
use vstd::prelude::*;

use super::protocol::RunProtocol;
#[cfg(verus_only)]
use super::spec::key;
use super::{Directory, MAX_VPS, Records, VP_WORDS};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use spec::kicked;

verus! {

/// Why a flush stopped waiting for a target (`Directory::kick_out`), with the CPU that it kicked
/// and the bits that its last reads saw.
pub enum Ended {
    /// No CPU but the flush's own ran the target, so the flush kicked none.
    Unrun,
    /// The target left the run of CPU `cpu`.
    Left { cpu: nat },
    /// The target still ran on CPU `cpu`, and its stale mark, bit `t % 64` of `stale`, its word of
    /// marks, was clear, as a take leaves it.
    Taken { cpu: nat, stale: u64 },
    /// The target still ran on CPU `cpu`, with its mark set, and its own flush was in progress:
    /// its bit of `flushing`, its word of flushing bits.
    Flushing { cpu: nat, stale: u64, flushing: u64 },
}

/// How a flush's wait for a target ended (`spec::Wait::ended`): why, and the target's slot word as
/// the wait's last read of it saw it.
pub ghost struct Wait<R, M: Records<R>> {
    pub why: Ended,
    pub word: RunProtocol::word<R, M>,
}

impl<R, M: Records<R>> Directory<R, M> {
    /// Flushes the VPs of `targets` in partition `p`, for its VP `caller`, which CPU `cpu` runs:
    /// sets the caller's flushing bit, marks every target stale (`mark_stale`), the caller
    /// included, as hv-spec's `fast_call` adds the targets to the partition's `stale` set, then
    /// kicks each other target that another CPU runs out of that run (`kick_out`). The caller
    /// ends its flush with `finish_flush`. The run calls it for a flush call that the partition's
    /// hypercall policy lists (`child::fast`).
    ///
    /// It returns, for each target that it kicked or found unrun, why its wait for that target
    /// ended (`spec::Directory::waited`). That the reads came after the caller's marks is the
    /// program's order, which the proof doesn't see: no ghost state follows the marks (`VpBits`).
    pub fn flush(
        &self,
        p: u64,
        caller: u64,
        cpu: u64,
        targets: &[u64; VP_WORDS],
        kicks: &impl Kick,
    ) -> (r: Ghost<Map<nat, Wait<R, M>>>)
        requires
            self.wf(),
            p < self.len(),
            caller < MAX_VPS,
        ensures
            forall|t: nat|
                #![trigger r@.contains_key(t)]
                #![trigger kicked(targets@, caller as nat, t)]
                r@.contains_key(t) <==> kicked(targets@, caller as nat, t),
            forall|t: nat| #[trigger]
                r@.contains_key(t) ==> self.waited(p as nat, t, cpu as nat, r@[t]),
    {
        let entry = self.entry(p);
        entry.flushing[(caller / 64) as usize].set(1u64 << (caller % 64));
        let mut w: usize = 0;
        while w < VP_WORDS
            decreases VP_WORDS - w,
        {
            entry.stale[w].set(targets[w]);
            w += 1;
        }
        let ghost mut waits = Map::<nat, Wait<R, M>>::empty();
        let mut t: u64 = 0;
        while t < MAX_VPS
            invariant
                self.wf(),
                p < self.len(),
                t <= MAX_VPS,
                forall|u: nat|
                    #![trigger waits.contains_key(u)]
                    #![trigger kicked(targets@, caller as nat, u)]
                    waits.contains_key(u) <==> u < t && kicked(targets@, caller as nat, u),
                forall|u: nat| #[trigger]
                    waits.contains_key(u) ==> self.waited(p as nat, u, cpu as nat, waits[u]),
            decreases MAX_VPS - t,
        {
            if t != caller && targets[(t / 64) as usize] & (1u64 << (t % 64)) != 0 {
                let _wait = self.kick_out(p, t, cpu, kicks);
                proof {
                    waits = waits.insert(t as nat, _wait@);
                }
            }
            t += 1;
        }
        Ghost(waits)
    }

    /// Ends the flush of VP `i` of partition `p` (`flush`): clears its flushing bit, then takes
    /// its stale mark (`take_stale`), in that order (the module's note): whether the VP drops its
    /// translations before it resumes, as hv-spec's `flush_done` applies `fresh` to it.
    pub fn finish_flush(&self, p: u64, i: u64) -> bool
        requires
            p < self.len(),
            i < MAX_VPS,
    {
        self.entry(p).flushing[(i / 64) as usize].take(1u64 << (i % 64));
        self.take_stale(p, i)
    }

    /// If a CPU other than `cpu` runs VP `t` of partition `p`, kicks that CPU, once, and waits
    /// until the VP has left that run, a take has cleared its mark, or its own flush is in progress
    /// (the module's note), and returns which (`spec::Directory::waited`). The mark and the kick
    /// end the run (the module's note, with `Kick`'s implementation in hv). The waiting CPU takes
    /// its NMIs, through which it acks other CPUs' kicks.
    #[verifier::exec_allows_no_decreases_clause]
    fn kick_out(&self, p: u64, t: u64, cpu: u64, kicks: &impl Kick) -> (r: Ghost<Wait<R, M>>)
        requires
            self.wf(),
            p < self.len(),
            t < MAX_VPS,
        ensures
            self.waited(p as nat, t as nat, cpu as nat, r@),
    {
        let slot = self.slot(p, t);
        let (first, _seen) = slot.observe_runner();
        let c = match first {
            Some(c) if c != cpu => c,
            _ => return Ghost(Wait { why: Ended::Unrun, word: _seen@ }),
        };
        kicks.kick(c as usize);
        let (w, bit) = ((t / 64) as usize, 1u64 << (t % 64));
        let entry = self.entry(p);
        loop
            invariant
                self.wf(),
                p < self.len(),
                t < MAX_VPS,
                w == t / 64,
                bit == 1u64 << (t % 64),
                c != cpu,
                slot.key() == key(p as nat, t as nat),
                slot.instance_id() == self.run_id(p as nat, t as nat),
        {
            let (now, _seen) = slot.observe_runner();
            let running = match now {
                Some(r) => r == c,
                None => false,
            };
            if !running {
                return Ghost(Wait { why: Ended::Left { cpu: c as nat }, word: _seen@ });
            }
            let stale = entry.stale[w].get();
            if stale & bit == 0 {
                return Ghost(Wait { why: Ended::Taken { cpu: c as nat, stale }, word: _seen@ });
            }
            let flushing = entry.flushing[w].get();
            if flushing & bit != 0 {
                return Ghost(
                    Wait { why: Ended::Flushing { cpu: c as nat, stale, flushing }, word: _seen@ },
                );
            }
            pause();
        }
    }
}

} // verus!
