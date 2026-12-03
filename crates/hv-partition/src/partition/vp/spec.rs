// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::vp::tsc_register;
use hv_spec::prim::{Frame, RegId, Regs, VpRef};
use hv_spec::state::{State, Vp};
use vstd::prelude::*;

use crate::ports::Vps;

verus! {

/// Frame `f` is in use for the VP calls (hv-abi's `OBJECT_IN_USE`): it's shared with a child, or
/// it's in a VP's run page.
pub open spec fn in_use(s: State, f: Frame) -> bool {
    (s.frames.contains_key(f) && s.frames[f] is Shared) || s.in_run_page(f)
}

/// The register names in `names`.
pub open spec fn names_of(names: Seq<u32>) -> Set<RegId>
    decreases names.len(),
{
    if names.len() == 0 {
        Set::empty()
    } else {
        names_of(names.drop_last()).insert(names.last() as nat)
    }
}

/// The registers that `pairs` give, by name and value: a later pair for a name replaces an earlier
/// one, as in a list of `RegisterAssoc`s.
pub open spec fn regs_of(pairs: Seq<(u32, u128)>) -> Regs
    decreases pairs.len(),
{
    if pairs.len() == 0 {
        Map::empty()
    } else {
        regs_of(pairs.drop_last()).insert(pairs.last().0 as nat, pairs.last().1 as int)
    }
}

/// What register `name` reads as in `regs`: its value there, or its reset value if `regs` doesn't
/// hold it (hv-abi's `reg_value`).
pub open spec fn reg_value<V: Vps>(regs: Regs, name: RegId) -> int {
    if regs.contains_key(name) {
        regs[name]
    } else {
        V::reset_value(name)
    }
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

/// GetVpState's output for registers `ids` of VP `v` in `s`, with the register page's dirty fields
/// `dirty`, when the VP's TSC reads as `tsc`.
pub open spec fn state_out(s: State, v: VpRef, ids: Set<RegId>, dirty: Regs, tsc: int) -> Regs {
    let regs = s.vp(v).regs.union_prefer_right(dirty).restrict(ids).remove(tsc_register());
    if ids.contains(tsc_register()) {
        regs.insert(tsc_register(), tsc)
    } else {
        regs
    }
}

} // verus!
