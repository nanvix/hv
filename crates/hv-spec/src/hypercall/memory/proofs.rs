// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

pub proof fn lemma_deposit(s: State, f: Frame)
    requires
        inv(s),
        deposit_valid(s, f),
    ensures
        inv(deposit(s, f)),
{
    let t = deposit(s, f);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert(t.aspace(ROOT) =~= root_identity(t.frames, Perms::all()));
    assert(t.domains[ROOT_DOMAIN].map =~= root_identity(t.frames, Perms::dma()));
    lemma_shared_kept(s, t);
    assert forall|c: CpuId, p: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(p) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(p) <= s.last_gen);
    }
}

pub proof fn lemma_withdraw(s: State, f: Frame)
    requires
        inv(s),
        withdraw_valid(s, f),
    ensures
        inv(withdraw(s, f)),
{
    let t = withdraw(s, f);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.domains.dom() =~= s.domains.dom());
    assert(t.aspace(ROOT) =~= root_identity(t.frames, Perms::all()));
    assert(t.domains[ROOT_DOMAIN].map =~= root_identity(t.frames, Perms::dma()));
    lemma_shared_kept(s, t);
}

} // verus!
