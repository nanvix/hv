// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory types that the MTRRs give, and those of the root's mappings: a quantifier-free form
//! of hv-hwspec's `mtrr_memory_type`, in terms of one pass over the variable ranges.

use vstd::prelude::*;

use super::*;
use hv_hwspec::bits::{bit, bits};
use hv_hwspec::memtype::{MemType, Mtrrs, fixed_range_type, mtrr_type, variable_range_maps};

verus! {

/// The EPT memory type of `t`, if it's one that EPT encodes: UC (0), WC (1), WT (4), WP (5), or
/// WB (6).
pub open spec fn encoded(t: Option<MemType>) -> Option<u8> {
    match t {
        Some(MemType::Uc) => Some(0),
        Some(MemType::Wc) => Some(1),
        Some(MemType::Wt) => Some(4),
        Some(MemType::Wp) => Some(5),
        Some(MemType::Wb) => Some(6),
        _ => None,
    }
}

/// The memory type of the root's mapping of a frame of `kind` whose MTRR type is `t`.
pub open spec fn memtype(kind: Kind, t: Option<u8>) -> u8 {
    match kind {
        Kind::Mmio => if t == Some(1u8) {
            1
        } else {
            0
        },
        _ => match t {
            Some(v) => v,
            None => 0,
        },
    }
}

/// Whether variable range `n` of `m` maps `pa`.
pub open spec fn maps_at(m: Mtrrs, n: int, pa: u64) -> bool {
    variable_range_maps(m, m.variable[n], pa)
}

/// The type field of variable range `n` of `m`.
pub open spec fn type_at(m: Mtrrs, n: int) -> u64 {
    bits(m.variable[n].0, 7, 0)
}

/// What a pass over the variable ranges of `m` finds for `pa`: whether a range maps it (`any`),
/// a range of type UC does (`uc`), all that do have the type `first` of one of them (`same`), and
/// all have type WT or WB (`wt_wb`).
pub open spec fn scanned(
    m: Mtrrs,
    pa: u64,
    any: bool,
    uc: bool,
    first: u64,
    same: bool,
    wt_wb: bool,
) -> bool {
    &&& any == exists|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa)
    &&& uc == exists|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == 0
    &&& any ==> exists|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == first
    &&& same == forall|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) ==> type_at(m, j) == first
    &&& wt_wb == forall|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) ==> type_at(m, j) == 4 || type_at(
            m,
            j,
        ) == 6
}

/// The memory type that the MTRRs give `pa`, from what a pass over the variable ranges found
/// ([`scanned`]): `mtrr_memory_type` without its quantifiers.
pub open spec fn from_scan(
    m: Mtrrs,
    pa: u64,
    any: bool,
    uc: bool,
    first: u64,
    same: bool,
    wt_wb: bool,
) -> Option<MemType> {
    if !bit(m.def_type, 11) {
        Some(MemType::Uc)
    } else if pa < 0x10_0000 && bit(m.def_type, 10) {
        mtrr_type(fixed_range_type(m, pa))
    } else if !any {
        mtrr_type(bits(m.def_type, 7, 0))
    } else if uc {
        Some(MemType::Uc)
    } else if same {
        mtrr_type(first)
    } else if wt_wb {
        Some(MemType::Wt)
    } else {
        None
    }
}

} // verus!
