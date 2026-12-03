// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::State;
use vstd::prelude::*;

verus! {

/// Frame `f` is in use for the VP calls (hv-abi's `OBJECT_IN_USE`): it's shared with a child, or
/// it's in a VP's run page.
pub open spec fn in_use(s: State, f: Frame) -> bool {
    (s.frames.contains_key(f) && s.frames[f] is Shared) || s.in_run_page(f)
}

} // verus!
