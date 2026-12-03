// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The shared capabilities hold on every CPU.

use hv_virt::caps::{Caps, Intercepts};
use vstd::prelude::*;

use super::spec::meet;

verus! {

/// Intercepts that the capabilities that `a` and `b` share allow, `a` and `b` allow too: what
/// either forces on is forced in `x`, and what `x` turns on both allow.
pub proof fn lemma_meet_allows(a: Caps, b: Caps, x: Intercepts)
    requires
        meet(a, b).allows(x),
    ensures
        a.allows(x),
        b.allows(x),
{
    let (fa, fb, e) = (a.forced.exceptions, b.forced.exceptions, x.exceptions);
    assert(fa & !e == 0 && fb & !e == 0) by (bit_vector)
        requires
            (fa | fb) & !e == 0,
    ;
    let (va, vb) = (a.available.exceptions, b.available.exceptions);
    assert(e & !va == 0 && e & !vb == 0) by (bit_vector)
        requires
            e & !(va & vb) == 0,
    ;
}

} // verus!
