// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::abi::decode::vp::{xmm, xsave_ids, xsave_size};
use hv_spec::abi::encode::xsave_state;
use hv_spec::abi::{cpu_support, reg_value, xsave};
use hv_spec::hypercall::vp::tsc_register;
use hv_spec::prim::Regs;
use hv_spec::state::Vp;
use vstd::prelude::*;

verus! {

/// A compacted area of components `e` whose components below `c` end at `end` ends there or
/// after.
proof fn lemma_area_end(e: u64, c: nat, end: nat)
    ensures
        xsave::area_end(e, c, end) >= end,
    decreases xsave::LAST_COMPONENT + 1 - c,
{
    if c <= xsave::LAST_COMPONENT {
        if xsave::has(e, c) {
            let (size, _, flags, _) = cpu_support((0xd, c));
            let start = if flags as u64 & 2 != 0 {
                xsave::align64(end)
            } else {
                end
            };
            lemma_area_end(e, c + 1, start + size);
        } else {
            lemma_area_end(e, c + 1, end);
        }
    }
}

/// A VP's XSAVE state holds the legacy area and the XSAVE header at least.
pub(super) proof fn lemma_state_size(vp: Vp)
    ensures
        xsave_size(vp) >= xsave::HEADER_END,
{
    reveal(xsave_size);
    lemma_area_end(xsave::features(vp.cpuid), 2, xsave::HEADER_END);
}

/// GetVpState's output, registers `regs` of VP `vp` restricted to its XSAVE state's, gives the
/// state that `regs` give, and holds no TSC.
pub(super) proof fn lemma_state_out(vp: Vp, d: Regs)
    ensures
        ({
            let regs = vp.regs.union_prefer_right(d);
            xsave_state(vp, regs.restrict(xsave_ids(vp))) == xsave_state(vp, regs)
        }),
        !xsave_ids(vp).contains(tsc_register()),
{
    reveal(xsave_state);
    reveal(xsave_ids);
    reveal(tsc_register);
    let regs = vp.regs.union_prefer_right(d);
    let ids = xsave_ids(vp);
    let out = regs.restrict(ids);
    let e = xsave::features(vp.cpuid);
    assert forall|n: nat| n < 16 implies reg_value(out, #[trigger] xmm(n)) == reg_value(
        regs,
        xmm(n),
    ) by {
        assert(ids.contains(xmm(n)));
    }
    assert(ids.contains(xsave::XSAVE_REST));
    assert(reg_value(out, xsave::XSAVE_REST) == reg_value(regs, xsave::XSAVE_REST));
    assert(xsave::area(e, out) =~= xsave::area(e, regs));
}

} // verus!
