// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Reading the table in runs: frames next to each other with one owner. hv builds the IOMMU's
//! identity domain and the root's memory map from them at boot.

use alloc::vec::Vec;

use super::*;
use crate::table::build::Range;
#[cfg(verus_only)]
use crate::table::spec::state_of;
#[cfg(verus_only)]
use hv_spec::state::FrameState;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl FrameTable {
    /// The run of frames from `start` on that have one owner: that owner, and the frame after the
    /// run, which has another owner or is the limit.
    pub fn run(&self, start: u64) -> (run: (Owner, u64))
        requires
            self.wf(),
            start < self.spec_frames(),
        ensures
            run.0.wf(),
            start < run.1 <= self.spec_frames(),
            forall|f: nat| start <= f < run.1 ==> #[trigger] self@[f] == run.0@,
            run.1 < self.spec_frames() ==> self@[run.1 as nat] != run.0@,
    {
        let span = self.codes.len() as u64;
        if start >= span {
            return (Owner::Reserved, self.limit);
        }
        let code = self.codes[start as usize];
        let mut end = start + 1;
        while end < span && self.codes[end as usize] == code
            invariant
                self.inv(),
                span == self.codes@.len(),
                start < end <= span,
                code == self.codes@[start as int],
                forall|f: int| start <= f < end ==> self.codes@[f] == code,
            decreases span - end,
        {
            end += 1;
        }
        proof {
            super::proofs::lemma_state_of_injective(code);
            assert(state_of(RESERVED) == FrameState::Reserved);
            if end < span {
                assert(self@[end as nat] == state_of(self.codes@[end as int]));
            }
        }
        if end == span && code == RESERVED {
            (Owner::Reserved, self.limit)
        } else {
            (decode(code), end)
        }
    }

    /// The frames below `bound` that `owner` owns, as the runs they form, in order.
    pub fn runs(&self, owner: Owner, bound: u64) -> (runs: Vec<Range>)
        requires
            self.wf(),
            owner.wf(),
            bound <= self.spec_frames(),
        ensures
            spec::sorted(runs@, bound as nat),
            forall|f: nat| f < bound ==> (self@[f] == owner@ <==> spec::covers(runs@, f)),
    {
        let mut runs: Vec<Range> = Vec::new();
        let mut frame: u64 = 0;
        while frame < bound
            invariant
                self.wf(),
                owner.wf(),
                frame <= bound <= self.spec_frames(),
                spec::sorted(runs@, frame as nat),
                forall|f: nat| f < frame ==> (self@[f] == owner@ <==> spec::covers(runs@, f)),
            decreases bound - frame,
        {
            let (_, next) = self.run(frame);
            let end = if next < bound {
                next
            } else {
                bound
            };
            let run = Range { start: frame, pages: end - frame };
            let ghost before = runs@;
            let owned = self.has(frame, owner);
            if owned {
                runs.push(run);
            }
            proof {
                proofs::lemma_run(self@, owner@, before, runs@, run, owned);
            }
            frame = end;
        }
        runs
    }
}

} // verus!
