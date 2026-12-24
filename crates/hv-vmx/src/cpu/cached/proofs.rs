// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's record of the tags (`Cached`) against hv-hwspec's model of the TLBs: what a processor caches
//! stays under the record's tags, given that INVEPT and INVVPID do what the model says.

use hv_hwspec::bits::mask;
use hv_hwspec::bits::proofs::lemma_address_masks;
use hv_hwspec::tlb::{self as model, CombinedCached, GuestPhysCached, TlbState};
use hv_intrinsics::vmx::{InveptType, InvvpidType};
use hv_virt::flush::Flush;
use hv_virt::flush::spec::{flushed, linear_flushed};
use vstd::prelude::*;

use super::covered;

verus! {

/// What `tlb` caches is under the EPT roots `roots` and the VPIDs `vp_tags`. No VPID is 0, since hv's
/// controls enable VPIDs, and VM entry then takes no 0 (§29.2.1.1).
pub open spec fn within(tlb: TlbState, roots: Set<u64>, vp_tags: Set<u64>) -> bool {
    &&& forall|c: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(c) ==> roots.contains(c.eptrta)
    &&& forall|c: CombinedCached| #[trigger]
        tlb.combined.contains(c) ==> roots.contains(c.eptrta) && c.vpid != 0 && vp_tags.contains(
            c.vpid as u64,
        )
}

/// hv-hwspec's INVEPT type for hv-intrinsics' `kind`.
pub open spec fn invept_type(kind: InveptType) -> model::InveptType {
    match kind {
        InveptType::SingleContext => model::InveptType::SingleContext,
        InveptType::AllContext => model::InveptType::AllContext,
    }
}

/// hv-hwspec's INVVPID type for hv-intrinsics' `kind`.
pub open spec fn invvpid_type(kind: InvvpidType) -> model::InvvpidType {
    match kind {
        InvvpidType::IndividualAddress => model::InvvpidType::IndividualAddress,
        InvvpidType::SingleContext => model::InvvpidType::SingleContext,
        InvvpidType::AllContext => model::InvvpidType::AllContext,
        InvvpidType::SingleContextRetainingGlobals => model::InvvpidType::SingleContextRetainingGlobals,
    }
}

/// `post` can follow `pre` through one of the instructions that `executed(f)` names (`covered`), by
/// hv-hwspec's model of INVEPT and INVVPID.
pub open spec fn invalidated(pre: TlbState, post: TlbState, f: Flush) -> bool {
    covered(
        f,
        |kind: InveptType, eptp: u64| model::invept(pre, post, invept_type(kind), eptp),
        |kind: InvvpidType, vpid: u16, addr: u64|
            model::invvpid(pre, post, invvpid_type(kind), vpid, addr),
    )
}

/// Each instruction that `executed(f)` names drops what `f` names: what the processor caches stays
/// under the record's tags once the record drops `f`'s. A partition's tag is an EPT root's address, in
/// bits 51:12.
pub proof fn lemma_flush_within(
    pre: TlbState,
    post: TlbState,
    f: Flush,
    roots: Set<u64>,
    vp_tags: Set<u64>,
)
    requires
        within(pre, roots, vp_tags),
        invalidated(pre, post, f),
        f matches Flush::Partition(tag) ==> tag & mask(51, 12) == tag,
    ensures
        within(post, flushed(roots, f), linear_flushed(vp_tags, f)),
{
    assert(forall|c: GuestPhysCached| #[trigger]
        post.guest_phys.contains(c) ==> pre.guest_phys.contains(c));
    assert(forall|c: CombinedCached| #[trigger]
        post.combined.contains(c) ==> pre.combined.contains(c));
    if let Flush::Partition(tag) = f {
        assert(tag & 0xfff == 0 && tag & 0xf_ffff_ffff_f000 == tag ==> (tag | 0x1e)
            & 0xf_ffff_ffff_f000 == tag) by (bit_vector);
        lemma_address_masks();
    }
}

/// INVEPT of all contexts leaves nothing under any tag, whatever ran on the processor before
/// (`drop_all`).
pub proof fn lemma_drop_all_within(pre: TlbState, post: TlbState)
    requires
        invalidated(pre, post, Flush::All),
    ensures
        within(post, Set::empty(), Set::empty()),
{
}

} // verus!
