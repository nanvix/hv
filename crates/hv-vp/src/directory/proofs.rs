// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

use hv_spec::prim::VpRef;

use super::MAX_VPS;
use super::spec::{key, vp_of};

verus! {

/// The slot key of VP `i` of partition `p`, an index below `MAX_VPS`, gives back the partition and
/// the index.
pub proof fn lemma_key_parts(p: nat, i: nat)
    requires
        i < MAX_VPS,
    ensures
        key(p, i) / MAX_VPS as nat == p,
        key(p, i) % MAX_VPS as nat == i,
{
    lemma_fundamental_div_mod_converse(key(p, i) as int, MAX_VPS as int, p as int, i as int);
}

/// The slot whose key is VP `i`'s of partition `p` is that VP's (`spec::vp_of`).
pub proof fn lemma_vp_of(p: nat, i: nat)
    requires
        i < MAX_VPS,
    ensures
        vp_of(key(p, i)) == (VpRef { partition: p, index: i }),
{
    reveal(vp_of);
    lemma_key_parts(p, i);
}

} // verus!
