// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's single-receiver AssertInterrupt for a finalized stage B child.

#[cfg(verus_only)]
use hv_partition::ports::spec::stage_b;
#[cfg(verus_only)]
use hv_partition::ports::vps::Vps;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
use hv_spec::state::{Receipt, Vp};
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::{Blocks, Children, Record, Records, check_clean, key, unreached};
use crate::apic::send::Entries;
#[cfg(verus_only)]
use crate::directory::slot::addressed::spec::at;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// Return the receiver and receipt witnessed by one APIC hold, even for a fixed drop.
    /// No record claim is needed.
    pub(super) fn receive_addressed(&mut self, p: u16, i: u32, vector: u8, me: u32) -> (r: (
        Ghost<(Vp, Receipt)>,
        Tracked<Entries>,
    ))
        requires
            old(self).wf(),
            old(self).held() is None,
            old(self).phase(p as nat) == Some(hv_spec::state::Phase::Finalized),
            old(self).vps(p as nat).contains_key(i as nat),
            stage_b(old(self).vps(p as nat)[i as nat]),
            vector == 2 || vector >= 16,
        ensures
            final(self).wf(),
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).held() == old(self).held(),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
            ({
                let prior = old(self).vps(p as nat)[i as nat];
                let target = VpRef { partition: p as nat, index: i as nat };
                let post = spec::received(r.0@, target, vector);
                &&& final(self).observed_addressed(target, prior, r.0@, r.1@, post)
                &&& spec::delivered(prior, r.0@, target, vector)
                &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(i as nat, post)
            }),
    {
        let ghost before = *self;
        let ghost target = VpRef { partition: p as nat, index: i as nat };
        let ghost prior = before.vps_of(p as nat)[i as nat];
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            super::proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let k = key(p, i);
        let e = self.entries[k].as_mut().unwrap();
        let (hit, Tracked(entries)) = e.slot.assert_addressed(
            Ghost(target),
            vector,
            Tracked(e.mark.borrow_mut()),
        );
        let hit = match hit {
            Some(h) => h,
            None => {
                // As in `side`, a live finalized stage B VP without a side contradicts the port.
                M::stop();
                unreached()
            },
        };
        // A first assertion after FinalizePartition or a run's park_shut may find a dirty side, so
        // only a fresh view, parked shut by the port itself, may stop hv on one (`check_clean`).
        if e.shut && !e.stale {
            check_clean::<B, M>(
                e.shut,
                hit.was_dirty,
                Ghost(before),
                Ghost(p as nat),
                Ghost(i as nat),
            );
        }
        e.deadline = hit.cached.0;
        e.cr8 = hit.cached.1;
        let ghost b = entries.0.value()->Some_0;
        let ghost a = entries.1.value()->Some_0;
        let ghost lin = at(prior, b);
        let ghost post = at(prior, a);
        self.vps = Ghost(
            before.vps@.insert(p as nat, before.vps_of(p as nat).insert(i as nat, post)),
        );
        proof {
            proofs::lemma_view(prior, b, p as nat);
            proofs::lemma_view(prior, a, p as nat);
            let e = self.entry(p as nat, i as nat);
            if let Some(t) = e.token@ {
                if !e.stale {
                    super::regs::spec::lemma_agrees_names(
                        prior,
                        post,
                        e.limits.features,
                        t.value().1,
                    );
                }
            }
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, post);
            Self::lemma_keeps_writers_kept(before, *self);
            assert(crate::directory::slot::addressed::spec::applied(
                prior,
                target,
                vector,
                b,
                a,
                hit.receipt@,
            ));
            super::proofs::lemma_from_child(lin.events, p as nat);
        }
        match hit.runner {
            Some(other) if other != me as u64 => M::kick_runner(other as usize),
            _ => {},
        }
        (Ghost((lin, hit.receipt@)), Tracked(entries))
    }
}

} // verus!
