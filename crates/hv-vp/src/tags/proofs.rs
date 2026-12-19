// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// A VP's own tag is neither the root's nor the children's shared one, and is one of VMX's VPIDs.
pub(super) proof fn lemma_own_range(p: nat, i: nat)
    requires
        i < MAX_VPS,
    ensures
        FIRST_OWN_VP_TAG <= spec_own_vp_tag(p, i) <= LAST_VP_TAG,
{
    assert((p % TAGGED_PARTITIONS as nat) < (TAGGED_PARTITIONS as nat));
}

/// No two VPs of one partition take the same tag of their own, so a CPU's translations under a
/// VP's own tag and its partition's nested root are the VP's.
pub proof fn lemma_own_apart(p: nat, i: nat, j: nat)
    requires
        i != j,
    ensures
        spec_own_vp_tag(p, i) != spec_own_vp_tag(p, j),
{
}

} // verus!
