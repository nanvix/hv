// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's record of the tags under which a processor may cache its guests' translations (T4).
//!
//! An entry adds the EPT root and the VPID that it runs under. A tag goes only with an INVEPT or an
//! INVVPID that drops what the processor caches under it (`flush`), and an empty record comes only
//! from an INVEPT of all contexts (`drop_all`), whatever ran on the processor before. The record's
//! fields are private to this module, so nothing else in hv-vmx can drop a tag, or start afresh.

use hv_intrinsics::hardware::machine::Core;
#[cfg(verus_only)]
use hv_intrinsics::vmx;
use hv_intrinsics::vmx::{InveptType, InvvpidType, VmFail};
use hv_virt::flush::Flush;
#[cfg(verus_only)]
use hv_virt::flush::spec::{flushed, linear_flushed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The tags under which a processor may cache translations: an upper bound, since an INVEPT or an
/// INVVPID may drop more than it's for.
pub tracked struct Cached {
    #[allow(dead_code)]
    ghost roots: Set<u64>,
    #[allow(dead_code)]
    ghost vp_tags: Set<u64>,
}

impl Cached {
    /// The EPT roots under which it may cache guest-physical or combined translations.
    pub closed spec fn roots(self) -> Set<u64> {
        self.roots
    }

    /// The VPIDs under which it may cache combined translations.
    pub closed spec fn vp_tags(self) -> Set<u64> {
        self.vp_tags
    }

    /// From an entry under EPT root `root` and VPID `tag` on, the processor may cache translations
    /// under both.
    pub proof fn enter(tracked &mut self, root: u64, tag: u64)
        ensures
            final(self).roots() == old(self).roots().insert(root),
            final(self).vp_tags() == old(self).vp_tags().insert(tag),
    {
        self.roots = self.roots.insert(root);
        self.vp_tags = self.vp_tags.insert(tag);
    }
}

/// `invept` or `invvpid` holds of an instruction that drops every translation that flush `f` names:
/// INVEPT or INVVPID single-context for its tag, or all-context. INVVPID all-context spares VPID
/// 0000H, which no entry uses: hv's controls enable VPIDs. hv-hwspec's model of the two instructions
/// says that they do (`proofs::lemma_flush_within`).
pub open spec fn covered(
    f: Flush,
    invept: spec_fn(InveptType, u64) -> bool,
    invvpid: spec_fn(InvvpidType, u16, u64) -> bool,
) -> bool {
    match f {
        Flush::Partition(tag) => tag & 0xfff == 0 && invept(InveptType::SingleContext, tag | 0x1e)
            || invept(InveptType::AllContext, 0),
        Flush::Vp(tag) => tag <= 0xffff && invvpid(InvvpidType::SingleContext, tag as u16, 0)
            || invvpid(InvvpidType::AllContext, 0, 0),
        Flush::All => invept(InveptType::AllContext, 0),
    }
}

/// hv executed an instruction that drops every translation that flush `f` names (`covered`).
pub open spec fn executed(f: Flush) -> bool {
    covered(
        f,
        |kind: InveptType, eptp: u64| vmx::invept_ran(kind, eptp),
        |kind: InvvpidType, vpid: u16, addr: u64| vmx::invvpid_ran(kind, vpid, addr),
    )
}

/// Drops every translation that the processor whose hold on the hardware is `core` caches from EPT,
/// under every EPT root and VPID (INVEPT all-context), and returns the record that this leaves.
pub fn drop_all(core: &Core) -> (r: Result<Tracked<Cached>, VmFail>)
    ensures
        r matches Ok(c) ==> c@.roots() == Set::<u64>::empty() && c@.vp_tags() == Set::<
            u64,
        >::empty(),
        r is Ok ==> executed(Flush::All),
{
    core.invept(InveptType::AllContext, 0)?;
    Ok(Tracked(Cached { roots: Set::empty(), vp_tags: Set::empty() }))
}

/// Drops the translations that `f` names, and their tags from the record, `c`, of the processor whose
/// hold on the hardware is `core`: INVEPT and INVVPID single-context, falling back to all-context
/// for a tag that they can't name, and INVEPT all-context, which drops the translations under every
/// EPT root and VPID. A fallback drops more than `f` names, while the record keeps the tags that `f`
/// doesn't name, as hv-virt's exact update says: it remains an upper bound.
pub fn flush(core: &Core, Tracked(c): Tracked<&mut Cached>, f: Flush) -> (r: Result<(), VmFail>)
    ensures
        r is Ok ==> final(c).roots() == flushed(old(c).roots(), f),
        r is Ok ==> final(c).vp_tags() == linear_flushed(old(c).vp_tags(), f),
        r is Ok ==> executed(f),
{
    let named = match f {
        Flush::Partition(tag) => tag & 0xfff == 0 && core.invept(
            InveptType::SingleContext,
            tag | 0x1e,
        ).is_ok(),
        Flush::Vp(tag) => 0 < tag && tag <= 0xffff && core.invvpid(
            InvvpidType::SingleContext,
            tag as u16,
            0,
        ).is_ok(),
        Flush::All => false,
    };
    if !named {
        match f {
            Flush::Vp(_) => core.invvpid(InvvpidType::AllContext, 0, 0)?,
            _ => core.invept(InveptType::AllContext, 0)?,
        }
    }
    proof {
        c.roots = flushed(c.roots, f);
        c.vp_tags = linear_flushed(c.vp_tags, f);
    }
    Ok(())
}

} // verus!
