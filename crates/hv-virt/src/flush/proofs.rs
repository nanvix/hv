// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::prim::PartitionId;
use hv_spec::state::{Cpu, TlbEntry};

use super::spec::*;
use super::*;

verus! {

broadcast use vstd::set_lib::group_set_lib_default;

/// Flushing the tag of partition `bind[tag]` is hv-spec's flush of that partition (`env::flush`):
/// hv-spec's view of the CPU stays within the tags that the flush leaves, as long as no other tag
/// of the CPU's is bound to that partition.
pub proof fn lemma_flush_partition(
    cpu: Cpu,
    tags: Set<u64>,
    bind: Map<u64, PartitionId>,
    tag: u64,
    generation: nat,
)
    requires
        covers(cpu, tags, bind),
        bind.contains_key(tag),
        forall|t: u64| #[trigger]
            tags.contains(t) && bind.contains_key(t) && bind[t] == bind[tag] ==> t == tag,
    ensures
        covers(cpu.flush(bind[tag], generation), flushed(tags, Flush::Partition(tag)), bind),
{
    let after = cpu.flush(bind[tag], generation);
    let post = flushed(tags, Flush::Partition(tag));
    assert forall|e: TlbEntry| #[trigger] after.tlb.contains(e) implies exists|t: u64|
        #![trigger post.contains(t)]
        post.contains(t) && bind.contains_key(t) && bind[t] == e.partition by {
        let t = choose|t: u64| #[trigger]
            tags.contains(t) && bind.contains_key(t) && bind[t] == e.partition;
        assert(post.contains(t));
    }
}

/// A flush of everything leaves no tag, so hv-spec's view of the CPU must then hold no
/// translation: hv-spec's flush of every partition that the CPU caches.
pub proof fn lemma_flush_all(cpu: Cpu, tags: Set<u64>, bind: Map<u64, PartitionId>)
    ensures
        flushed(tags, Flush::All) == Set::<u64>::empty(),
        covers(cpu, flushed(tags, Flush::All), bind) <==> cpu.tlb == Set::<TlbEntry>::empty(),
{
    assert(flushed(tags, Flush::All) =~= Set::<u64>::empty());
    if covers(cpu, flushed(tags, Flush::All), bind) {
        assert(cpu.tlb =~= Set::<TlbEntry>::empty());
    }
}

/// While a CPU may cache translations under `tag`, hv-spec's fill of a translation of partition
/// `bind[tag]` (`env::tlb_fill`) stays within its tags.
pub proof fn lemma_fill(
    cpu: Cpu,
    tags: Set<u64>,
    bind: Map<u64, PartitionId>,
    tag: u64,
    e: TlbEntry,
)
    requires
        covers(cpu, tags, bind),
        tags.contains(tag),
        bind.contains_key(tag),
        e.partition == bind[tag],
    ensures
        covers(Cpu { tlb: cpu.tlb.insert(e), ..cpu }, tags, bind),
{
}

} // verus!
