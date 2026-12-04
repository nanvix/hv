// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use crate::caps::Caps;

use super::*;

verus! {

/// hv enters only VPs that hv-spec lets run (`env::run` needs an active VP): an enterable
/// activity is hv-spec's active state, so a VP that waits for a SIPI, whose CPU hv parks, takes no
/// step until the SIPI comes.
pub proof fn lemma_enterable_runs(a: Activity, caps: Caps)
    requires
        a.enterable(caps),
    ensures
        a@ is Active,
{
}

} // verus!
