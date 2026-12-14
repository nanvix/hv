// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The finalized scan's wake set, as T7 states it (hv-spec's `hypercall::interrupt::scan::spec::
//! wakes`): each visit's step accounts for its own VP's bit, whether its hold found the VP running,
//! idle, or parked shut.

use hv_spec::hypercall::interrupt::proofs::flags;
use hv_spec::hypercall::interrupt::scan::Hold;
use hv_spec::hypercall::interrupt::scan::spec::wakes;
use hv_spec::prim::VpRef;
use hv_spec::state::Receipt as ModelReceipt;
use vstd::prelude::*;

use super::{Directory, MAX_VPS, Outcome, Records, Route, Visit};
use crate::directory::ipi::spec::bits;

verus! {

impl<R, M: Records<R>> Directory<R, M> {
    /// The wake bitmap of scan `visits` of partition `p`'s VPs is T7's wake set of the holds and
    /// receipts that its visits' steps give (`Visit::local_effect`): the halted VPs that took a
    /// receipt that they didn't drop, each as its own hold found it, so never a parked-shut one.
    /// `Outcome::write_wake` writes it to the call's output page as hv-spec's
    /// `abi::encode::wake_set`. A slot that holds no VP has no hold, and an early stop leaves the VPs
    /// that it didn't visit out.
    pub proof fn lemma_wakes(
        &self,
        p: u64,
        q: Route,
        visits: Seq<Visit>,
        out: Outcome,
        holds: Map<nat, Hold>,
        took: Map<nat, (nat, ModelReceipt)>,
        pics: Map<nat, Option<u8>>,
    )
        requires
            self.scan(p, q, visits, out),
            visits.len() <= MAX_VPS,
            forall|i: nat| #[trigger]
                holds.contains_key(i) == (i < visits.len()
                    && visits[i as int].entries.0.value() is Some),
            forall|i: nat| #[trigger] took.contains_key(i) ==> holds.contains_key(i),
            forall|i: nat| #[trigger]
                holds.contains_key(i) ==> visits[i as int].local_effect(
                    holds[i].before,
                    VpRef { partition: p as nat, index: i },
                    if took.contains_key(i) {
                        Some(took[i])
                    } else {
                        None
                    },
                    bits(out.wake)[i as int],
                    pics[i],
                ),
        ensures
            bits(out.wake) == flags(wakes(holds, took), MAX_VPS as nat),
    {
        let w = wakes(holds, took);
        assert forall|i: int| 0 <= i < MAX_VPS implies #[trigger] bits(out.wake)[i] == flags(
            w,
            MAX_VPS as nat,
        )[i] by {
            if !holds.contains_key(i as nat) && i < visits.len() {
                assert(self.route_visit(p, q, i, visits[i]));
            }
        }
        assert(bits(out.wake) =~= flags(w, MAX_VPS as nat));
    }
}

} // verus!
