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

/// The tag that CreateVp gives VP `i` of partition `p` is no other VP's tag of its own there: the
/// VP's own, which no other VP index of the partition maps to (`lemma_own_apart`), or the shared
/// one, which is below every tag of a VP's own.
pub proof fn lemma_child_apart(own: bool, p: nat, i: nat)
    ensures
        forall|j: nat| j != i ==> #[trigger] spec_own_vp_tag(p, j) != spec_child_vp_tag(own, p, i),
{
    assert forall|j: nat| j != i implies #[trigger] spec_own_vp_tag(p, j) != spec_child_vp_tag(
        own,
        p,
        i,
    ) by {
        lemma_own_apart(p, i, j);
    }
}

} // verus!
