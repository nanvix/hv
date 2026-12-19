// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory types that the MTRRs give, and those of the root's mappings: a quantifier-free form
//! of hv-hwspec's `mtrr_memory_type`, in terms of one pass over the variable ranges.

use vstd::prelude::*;

use super::*;
use crate::root::spec::size;
use hv_hwspec::bits::{bit, bits};
use hv_hwspec::memtype::{
    MemType, Mtrrs, fixed_range_type, mtrr_memory_type, mtrr_type, variable_range_maps,
};
use hv_hwspec::svm::mtrr::amd_mtrr_memory_type;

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

/// The memory type of the root's mapping of the frame at `pa`, a frame of `kind`, under the MTRRs
/// `m`, on a processor whose SYSCFG is `syscfg` and whose TOP_MEM2 is `top_mem2` (both 0 on
/// Intel's processors): the host physical-type map.
pub open spec fn root_type(m: Mtrrs, syscfg: u64, top_mem2: u64, kind: Kind, pa: u64) -> u8 {
    memtype(kind, encoded(amd_mtrr_memory_type(m, syscfg, top_mem2, pa)))
}

/// Whether `r` is a region that the root's EPT can map: aligned, with frames, below 2^52.
pub open spec fn region_ok(r: Region) -> bool {
    &&& r.start % 0x1000 == 0
    &&& r.pages > 0
    &&& r.start + size(r.pages) <= PHYS_END
}

/// The end of region `r`.
pub open spec fn region_end(r: Region) -> u64 {
    (r.start + size(r.pages)) as u64
}

/// The index of the fixed-range field for `pa`, below 1 MiB (as in `fixed_range_type`).
pub open spec fn fixed_index(pa: u64) -> int {
    let a = pa as int;
    if a < 0x8_0000 {
        a / 0x1_0000
    } else if a < 0xc_0000 {
        8 + (a - 0x8_0000) / 0x4000
    } else {
        24 + (a - 0xc_0000) / 0x1000
    }
}

/// Whether `x` lies in the fixed range of `pa`.
pub open spec fn same_fixed(x: u64, pa: u64) -> bool {
    x < 0x10_0000 && fixed_index(x) == fixed_index(pa)
}

/// The end of the fixed range that holds `pa`.
pub open spec fn fixed_end(pa: u64) -> u64 {
    if pa < 0x8_0000 {
        ((pa / 0x1_0000 + 1) * 0x1_0000) as u64
    } else if pa < 0xc_0000 {
        ((pa / 0x4000 + 1) * 0x4000) as u64
    } else {
        ((pa / 0x1000 + 1) * 0x1000) as u64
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
