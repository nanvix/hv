// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::{Frame, VpRef};
use hv_spec::state::{State, Vp};
use vstd::prelude::*;

verus! {

/// Frame `f` is in use for the VP calls (hv-abi's `OBJECT_IN_USE`): it's shared with a child, or
/// it's in a VP's run page.
pub open spec fn in_use(s: State, f: Frame) -> bool {
    (s.frames.contains_key(f) && s.frames[f] is Shared) || s.in_run_page(f)
}

/// `lin` is `pre` once the lock holder refreshed VP `v` from its record, as it finds the VP when it
/// holds it: the dispatches since the last call on the VP may have changed its registers, its
/// activity, and its pending events. The call on the VP takes effect in `lin`.
pub open spec fn refreshed(pre: State, lin: State, v: VpRef) -> bool {
    let vp = lin.vp(v);
    &&& pre.has_vp(v)
    &&& lin == pre.with_vp(
        v,
        Vp { regs: vp.regs, activity: vp.activity, events: vp.events, ..pre.vp(v) },
    )
}

} // verus!
