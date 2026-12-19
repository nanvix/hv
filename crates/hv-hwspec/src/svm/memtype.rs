// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Memory types under nested paging (APM Vol. 2 §15.25.9): how the processor combines the type
//! that the guest's PAT selects for an access, the type that the host's PAT selects for the nested
//! leaf (`svm::npt::NptTranslation::pat_index`), and the type that the MTRRs give the
//! system-physical address. Under nested paging the guest's PAT is G_PAT (§15.25.4), and the
//! MTRRs aren't replicated: they apply to system-physical addresses alone (§15.25.2, §15.25.9).
//!
//! The model covers accesses that the guest's paging translates, with caching enabled: either the
//! guest's or the host's CR0.CD disables caching, which the model leaves out. It takes the MTRRs'
//! type of an address as given: `svm::mtrr` gives it with AMD's override of the default type below
//! TOP_MEM2, and TOP_MEM and the IORRs (§7.9) aren't modeled.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::svm::vmrun::pat_entry;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A memory type (§7.4).
pub enum NestedMemType {
    /// Uncacheable.
    Uc,
    /// UC-, which only the PAT encodes: UC, except that an MTRR type of WC overrides it.
    UcMinus,
    /// Cache disable: uncacheable, but probing the caches. Some combinations of types give it.
    Cd,
    /// Write-combining.
    Wc,
    /// WC+: write-combining, but probing the caches like CD. Only nested paging's combinations
    /// give it.
    WcPlus,
    /// Writethrough.
    Wt,
    /// Write-protect.
    Wp,
    /// Writeback.
    Wb,
}

/// Whether `t` is a type that a PAT entry can encode (Table 7-9).
pub open spec fn is_pat_type(t: NestedMemType) -> bool {
    !(t is Cd || t is WcPlus)
}

/// Whether `t` is a type that an MTRR can encode (Table 7-6).
pub open spec fn is_mtrr_type(t: NestedMemType) -> bool {
    is_pat_type(t) && !(t is UcMinus)
}

/// The type that an MTRR type field's value encodes (Table 7-6): UC (0), WC (1), WT (4), WP (5),
/// or WB (6). The other values are reserved.
pub open spec fn mtrr_value_type(value: u64) -> Option<NestedMemType> {
    match value {
        0 => Some(NestedMemType::Uc),
        1 => Some(NestedMemType::Wc),
        4 => Some(NestedMemType::Wt),
        5 => Some(NestedMemType::Wp),
        6 => Some(NestedMemType::Wb),
        _ => None,
    }
}

/// The type that a PAT entry's value encodes (Table 7-9): the MTRR encodings, and UC- (7).
pub open spec fn pat_value_type(value: u64) -> Option<NestedMemType> {
    if value == 7 {
        Some(NestedMemType::UcMinus)
    } else {
        mtrr_value_type(value)
    }
}

/// The type that entry `index` of PAT value `pat` selects (§7.8.1, §7.8.2): the host's PAT with a
/// nested leaf's index, and G_PAT with the guest's leaf's.
pub open spec fn pat_index_type(pat: u64, index: u64) -> Option<NestedMemType>
    recommends
        index < 8,
{
    pat_value_type(pat_entry(pat, index))
}

/// Table 15-19: the combined PAT type of an access whose guest PAT type is `guest` and whose host
/// PAT type is `host`. A guest's WC over the host's WP, WT, or WB gives WC+.
pub open spec fn combine_pat_types(guest: NestedMemType, host: NestedMemType) -> NestedMemType
    recommends
        is_pat_type(guest),
        is_pat_type(host),
{
    match guest {
        NestedMemType::UcMinus => match host {
            NestedMemType::UcMinus => NestedMemType::UcMinus,
            NestedMemType::Wc => NestedMemType::Wc,
            _ => NestedMemType::Uc,
        },
        NestedMemType::Wc => match host {
            NestedMemType::Uc | NestedMemType::UcMinus | NestedMemType::Wc => NestedMemType::Wc,
            _ => NestedMemType::WcPlus,
        },
        NestedMemType::Wp => match host {
            NestedMemType::Wp | NestedMemType::Wb => NestedMemType::Wp,
            _ => NestedMemType::Uc,
        },
        NestedMemType::Wt => match host {
            NestedMemType::Wt | NestedMemType::Wb => NestedMemType::Wt,
            _ => NestedMemType::Uc,
        },
        NestedMemType::Wb => match host {
            NestedMemType::Uc | NestedMemType::UcMinus => NestedMemType::Uc,
            _ => host,
        },
        _ => NestedMemType::Uc,
    }
}

/// Table 15-20: the type of an access whose combined PAT type is `pat` and whose MTRR type is
/// `mtrr`. Conflicting cacheable and uncacheable types give CD.
pub open spec fn combine_mtrr_type(pat: NestedMemType, mtrr: NestedMemType) -> NestedMemType
    recommends
        is_mtrr_type(mtrr),
{
    match pat {
        NestedMemType::Uc => match mtrr {
            NestedMemType::Uc => NestedMemType::Uc,
            _ => NestedMemType::Cd,
        },
        NestedMemType::UcMinus => match mtrr {
            NestedMemType::Uc => NestedMemType::Uc,
            NestedMemType::Wc => NestedMemType::Wc,
            _ => NestedMemType::Cd,
        },
        NestedMemType::Wc => NestedMemType::Wc,
        NestedMemType::WcPlus => match mtrr {
            NestedMemType::Uc | NestedMemType::Wc => NestedMemType::Wc,
            _ => NestedMemType::WcPlus,
        },
        NestedMemType::Wp => match mtrr {
            NestedMemType::Uc => NestedMemType::Uc,
            NestedMemType::Wp | NestedMemType::Wb => NestedMemType::Wp,
            _ => NestedMemType::Cd,
        },
        NestedMemType::Wt => match mtrr {
            NestedMemType::Uc => NestedMemType::Uc,
            NestedMemType::Wt | NestedMemType::Wb => NestedMemType::Wt,
            _ => NestedMemType::Cd,
        },
        NestedMemType::Wb => mtrr,
        NestedMemType::Cd => NestedMemType::Cd,
    }
}

/// The type of a guest access under nested paging whose guest PAT type is `guest`, whose host PAT
/// type is `host`, and whose system-physical address has MTRR type `mtrr` (§15.25.9): Table
/// 15-19's combined PAT type, combined with the MTRR type by Table 15-20.
pub open spec fn nested_memory_type(
    guest: NestedMemType,
    host: NestedMemType,
    mtrr: NestedMemType,
) -> NestedMemType
    recommends
        is_pat_type(guest),
        is_pat_type(host),
        is_mtrr_type(mtrr),
{
    combine_mtrr_type(combine_pat_types(guest, host), mtrr)
}

/// Whether accesses of type `t` may be cached: WB, WT, and WP (Table 7-3).
pub open spec fn cacheable(t: NestedMemType) -> bool {
    t is Wb || t is Wt || t is Wp
}

} // verus!
