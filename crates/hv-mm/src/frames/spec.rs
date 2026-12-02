// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::*;
use crate::table::Error;

verus! {

/// `after` is `before` with `frame` moved from owner `from` to owner `to` when `result` is `Ok`,
/// which is exactly when `frame` has owner `from`. Otherwise the move fails with `Invalid`, and
/// changes nothing.
pub open spec fn moved(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    frame: Frame,
    from: FrameState,
    to: FrameState,
    result: Result<(), Error>,
) -> bool {
    let owned = before.contains_key(frame) && before[frame] == from;
    match result {
        Ok(()) => owned && after == before.insert(frame, to),
        Err(error) => !owned && error is Invalid && after == before,
    }
}

impl Frames {
    /// The invariant: the frames are those below the table's limit, and the table is well
    /// formed.
    pub open spec fn wf(&self) -> bool {
        &&& self@.dom() == Set::<Frame>::range(0, self.spec_frames())
        &&& self.inv()
    }

    /// The number of frames.
    pub open(super) spec fn spec_frames(&self) -> nat {
        self.table.spec_frames()
    }

    pub open(super) spec fn inv(&self) -> bool {
        self.table.wf()
    }
}

impl View for Frames {
    type V = Map<Frame, FrameState>;

    open(super) spec fn view(&self) -> Map<Frame, FrameState> {
        self.table@
    }
}

} // verus!
