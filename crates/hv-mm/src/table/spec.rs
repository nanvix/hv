// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::{Frame, PartitionId};
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::*;
use crate::table::scan::spec::count;

verus! {

impl Owner {
    /// Its partitions are ones the table can name.
    pub open spec fn wf(self) -> bool {
        match self {
            Owner::Pool { user: Some(p) } => p < PARTITIONS,
            Owner::Shared { child } => child < PARTITIONS,
            _ => true,
        }
    }
}

impl View for Owner {
    type V = FrameState;

    open spec fn view(&self) -> FrameState {
        match *self {
            Owner::Hv => FrameState::Hv,
            Owner::Pool { user: None } => FrameState::HvPool { user: None },
            Owner::Pool { user: Some(p) } => FrameState::HvPool { user: Some(p as PartitionId) },
            Owner::Root => FrameState::Root,
            Owner::Shared { child } => FrameState::Shared { child: child as PartitionId },
            Owner::Reserved => FrameState::Reserved,
        }
    }
}

/// A code that stands for an owner.
pub(super) open spec fn valid_code(code: u16) -> bool {
    code < USED + PARTITIONS
}

/// The owner that `code` stands for.
pub(super) open spec fn state_of(code: u16) -> FrameState {
    match code {
        RESERVED => FrameState::Reserved,
        HV => FrameState::Hv,
        ROOT => FrameState::Root,
        FREE => FrameState::HvPool { user: None },
        _ if code < USED => FrameState::Shared { child: (code - SHARED) as PartitionId },
        _ => FrameState::HvPool { user: Some((code - USED) as PartitionId) },
    }
}

/// A state that frames move among at run time: the root's, shared, and pool frames.
pub open spec fn dynamic(st: FrameState) -> bool {
    st is Root || st is Shared || st is HvPool
}

/// `m` with frames `start..end` mapped to `v`.
pub open spec fn with_range<V>(m: Map<Frame, V>, start: nat, end: nat, v: V) -> Map<Frame, V> {
    Map::new(
        m.dom(),
        |f: Frame|
            if start <= f < end {
                v
            } else {
                m[f]
            },
    )
}

impl FrameTable {
    /// The number of frames the table covers.
    pub open(super) spec fn spec_frames(&self) -> nat {
        self.limit as nat
    }

    /// The number of frames that have codes: every frame from there to the limit is reserved.
    pub open(super) spec fn spec_span(&self) -> nat {
        self.codes@.len()
    }

    /// The owner of frame `f`, which is below the limit.
    pub open(super) spec fn state(&self, f: Frame) -> FrameState {
        if f < self.codes@.len() {
            state_of(self.codes@[f as int])
        } else {
            FrameState::Reserved
        }
    }

    /// The table's invariant: it covers the frames below its limit, which a `usize` can count, and
    /// holds valid codes, and its counts of hv's frames and the root's are right.
    pub open spec fn wf(&self) -> bool {
        &&& self@.dom() == Set::<Frame>::range(0, self.spec_frames())
        &&& self.inv()
        &&& self.counted()
    }

    pub open(super) spec fn inv(&self) -> bool {
        &&& self.codes@.len() <= self.limit <= usize::MAX
        &&& forall|f: int| 0 <= f < self.codes@.len() ==> valid_code(#[trigger] self.codes@[f])
    }

    /// The table counts hv's frames and the root's.
    pub open(super) spec fn counted(&self) -> bool {
        &&& self.hv as nat == count(self@, FrameState::Hv, self.limit as nat)
        &&& self.root as nat == count(self@, FrameState::Root, self.limit as nat)
    }
}

impl View for FrameTable {
    type V = Map<Frame, FrameState>;

    open(super) spec fn view(&self) -> Map<Frame, FrameState> {
        Map::new(Set::range(0, self.limit as nat), |f: Frame| self.state(f))
    }
}

} // verus!
