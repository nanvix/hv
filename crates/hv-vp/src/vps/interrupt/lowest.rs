// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lowest-priority arbitration while the port owns all of the child's APIC sides.

#[cfg(verus_only)]
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::Vps;
#[cfg(verus_only)]
use hv_spec::abi::apic::software_enabled;
#[cfg(verus_only)]
use hv_spec::hypercall::InterruptKind::LowestPriority;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::{delivered, lowest, named, proofs::flags, results, woken};
use hv_spec::state::Partition;
#[cfg(verus_only)]
use hv_spec::state::Phase::Setup;
use hv_virt::block::ControlBlock;
use hv_vlapic::vlapic::Destination;
use vstd::prelude::*;

use super::{Activity, Blocks, Children, Fixed, Outcome, Receipts, Record, Records};
#[cfg(verus_only)]
use super::{MAX_VPS, bits, spec::framed, view_of};
use super::{empty_wake, mark_wake};
#[cfg(verus_only)]
use crate::vps::spec::{side_view, side_wf};

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// The first enabled match wins; if there is none, the first disabled match is the receiver.
    /// Setup ownership keeps the selection valid until delivery, even for the fallback.
    fn setup_lowest_receiver(&self, p: u16, q: Fixed, Ghost(part): Ghost<Partition>) -> (r: Option<
        u32,
    >)
        requires
            self.wf(),
            self.phase(p as nat) == Some(Setup),
            self.vps(p as nat) == part.vps,
            forall|i: nat| #[trigger] part.vps.contains_key(i) ==> stage_b(part.vps[i]),
        ensures
            ({
                let winner = lowest(part, named(part, LowestPriority, q.dest, q.logical));
                match r {
                    Some(i) => winner == Some(i as nat) && part.vps.contains_key(i as nat) && i
                        < MAX_VPS,
                    None => winner is None,
                }
            }),
    {
        let ghost names = named(part, LowestPriority, q.dest, q.logical);
        let dest = if q.logical {
            Destination::Logical(q.dest)
        } else {
            Destination::Physical(q.dest)
        };
        let end = self.tops[p as usize];
        proof {
            assert(self.part_wf(p as nat));
            assert forall|j: nat| #[trigger] part.vps.contains_key(j) implies j < end by {
                assert(self.present(p as nat, j));
            }
        }
        let mut first: Option<u32> = None;
        let mut i: u32 = 0;
        while i < end
            invariant
                self.wf(),
                self.phase(p as nat) == Some(Setup),
                self.vps(p as nat) == part.vps,
                i <= end <= MAX_VPS,
                forall|j: nat| #[trigger]
                    part.vps.contains_key(j) ==> j < end && stage_b(part.vps[j]),
                names == named(part, LowestPriority, q.dest, q.logical),
                dest == if q.logical {
                    Destination::Logical(q.dest)
                } else {
                    Destination::Physical(q.dest)
                },
                first matches Some(f) ==> f < i && names.contains(f as nat),
                forall|j: nat| #[trigger]
                    names.contains(j) && j < i ==> !software_enabled(part.vps[j].regs) && (
                    first matches Some(f) && f <= j),
            decreases end - i,
        {
            if self.exists(p, i) {
                proof {
                    assert(self.part_wf(p as nat));
                    assert(self.entry_wf(p as nat, i as nat));
                    reveal(side_wf);
                    reveal(side_view);
                }
                let l = self.record(p, i).side.as_ref().unwrap();
                proof {
                    l.vlapic.lemma_ids();
                    proofs::lemma_candidate(
                        part,
                        i as nat,
                        view_of(Some(*l))->Some_0,
                        q.dest,
                        q.logical,
                    );
                }
                if l.vlapic.is_destination(dest) {
                    if l.vlapic.registers().dest().enabled {
                        proof {
                            proofs::lemma_winner(part, names, i as nat);
                        }
                        return Some(i);
                    }
                    if first.is_none() {
                        first = Some(i);
                    }
                }
            }
            i += 1;
        }
        proof {
            proofs::lemma_fallback(part, names, first);
        }
        first
    }

    /// Deliver only to the selected claimed side, and use that receipt to decide whether to wake.
    pub fn deliver_setup_lowest(&mut self, p: u16, q: Fixed, Ghost(part): Ghost<Partition>) -> (r: (
        Outcome,
        Ghost<Receipts>,
    ))
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Setup),
            part.apic,
            part.phase is Setup,
            old(self).vps(p as nat) == part.vps,
            forall|i: nat| #[trigger] part.vps.contains_key(i) ==> stage_b(part.vps[i]),
            q.vector >= 16,
        ensures
            final(self).wf(),
            framed(old(self), final(self), p as nat),
            results(part, LowestPriority, q.vector as nat, q.level, q.logical, q.dest, r.1@),
            final(self).vps(p as nat) == delivered(part, p as nat, r.1@).vps,
            bits(r.0.wake) == flags(woken(part, r.1@), MAX_VPS as nat),
            r.0.empty_destination == named(part, LowestPriority, q.dest, q.logical).is_empty(),
            r.0.empty_destination == r.1@.dom().is_empty(),
    {
        let winner = self.setup_lowest_receiver(p, q, Ghost(part));
        let mut out = Outcome { wake: empty_wake(), empty_destination: true };
        let ghost mut took = Receipts::empty();
        let ghost prev = out;
        proof {
            assert(bits(out.wake) =~= flags(woken(part, took), MAX_VPS as nat));
        }
        if let Some(i) = winner {
            let (activity, Ghost(receipt)) = self.receive_setup_fixed(p, i, q.vector, q.level);
            out.empty_destination = false;
            if matches!(activity, Some(Activity::Halted)) {
                mark_wake(&mut out.wake, i as u64);
            }
            proof {
                let t = (q.vector as nat, receipt);
                super::proofs::lemma_record(
                    part,
                    p as nat,
                    took,
                    i as nat,
                    t,
                    part.vps,
                    prev,
                    self.vps(p as nat),
                    out,
                );
                took = took.insert(i as nat, t);
            }
        } else {
            self.directory.count_empty_destination(p as u64);
        }
        proof {
            proofs::lemma_result(part, p as nat, q, took, self.vps(p as nat), out);
        }
        (out, Ghost(took))
    }
}

} // verus!
