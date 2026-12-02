// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::*;

verus! {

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
