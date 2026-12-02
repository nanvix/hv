// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the memory types that the MTRRs give. hv-hwspec's `mtrr_memory_type` asks
//! whether one type is the only one that the variable ranges give; assuming that no type is
//! starts a matching loop, so each lemma proves one case of it on its own.

use vstd::prelude::*;

use super::spec::*;
use hv_hwspec::bits::{bit, bits, mask};
use hv_hwspec::memtype::{
    MemType, Mtrrs, mtrr_memory_type, mtrr_type, variable_range_maps, variable_type,
};

verus! {

/// A type field, of a variable range or of the default type, is bits 7:0.
pub proof fn lemma_type_field(v: u64)
    ensures
        bits(v, 7, 0) == v & 0xff,
{
    assert(mask(7, 0) == 0xff) by {
        assert((u64::MAX >> 56u64) & (u64::MAX << 0u64) == 0xffu64) by (bit_vector);
    }
    assert((v & 0xffu64) >> 0u64 == v & 0xffu64) by (bit_vector);
}

/// A variable range of type `t` maps `pa` exactly when `variable_type` says so.
proof fn lemma_type_range(m: Mtrrs, pa: u64, t: u64)
    ensures
        variable_type(m, pa, t) == exists|j: int|
            0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == t,
{
    if variable_type(m, pa, t) {
        let k = choose|k: int|
            0 <= k < m.variable.len() && #[trigger] variable_range_maps(m, m.variable[k], pa)
                && bits(m.variable[k].0, 7, 0) == t;
        assert(maps_at(m, k, pa));
    }
}

/// Where the MTRRs apply and no variable range maps `pa`, it gets the default type.
proof fn lemma_no_range(m: Mtrrs, pa: u64)
    requires
        bit(m.def_type, 11),
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        forall|j: int| 0 <= j < m.variable.len() ==> !#[trigger] maps_at(m, j, pa),
    ensures
        mtrr_memory_type(m, pa) == mtrr_type(bits(m.def_type, 7, 0)),
{
    assert forall|t: u64| !#[trigger] variable_type(m, pa, t) by {
        lemma_type_range(m, pa, t);
    }
}

/// Where a variable range of type UC maps `pa`, it's UC.
proof fn lemma_uc_range(m: Mtrrs, pa: u64, j: int)
    requires
        bit(m.def_type, 11),
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        0 <= j < m.variable.len(),
        maps_at(m, j, pa),
        type_at(m, j) == 0,
    ensures
        mtrr_memory_type(m, pa) == Some(MemType::Uc),
{
    lemma_type_range(m, pa, 0);
}

/// Where the variable ranges that map `pa` all have the type of range `j`, which does, it gets
/// that type.
proof fn lemma_one_type(m: Mtrrs, pa: u64, j: int)
    requires
        bit(m.def_type, 11),
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        0 <= j < m.variable.len(),
        maps_at(m, j, pa),
        forall|k: int|
            0 <= k < m.variable.len() && #[trigger] maps_at(m, k, pa) ==> type_at(m, k) == type_at(
                m,
                j,
            ),
    ensures
        mtrr_memory_type(m, pa) == mtrr_type(type_at(m, j)),
{
    let t = type_at(m, j);
    lemma_type_range(m, pa, t);
    assert forall|u: u64| variable_type(m, pa, u) implies u == t by {
        lemma_type_range(m, pa, u);
    }
    let c = choose|u: u64| #[trigger] variable_type(m, pa, u);
    assert(variable_type(m, pa, c));
    lemma_type_range(m, pa, 0);
}

/// Where variable ranges of two types map `pa`, none of type UC, it's WT if they're all WT or
/// WB, and undefined otherwise.
proof fn lemma_mixed(m: Mtrrs, pa: u64, j: int, k: int)
    requires
        bit(m.def_type, 11),
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        0 <= j < m.variable.len(),
        0 <= k < m.variable.len(),
        maps_at(m, j, pa),
        maps_at(m, k, pa),
        type_at(m, j) != type_at(m, k),
        forall|n: int|
            0 <= n < m.variable.len() && #[trigger] maps_at(m, n, pa) ==> type_at(m, n) != 0,
    ensures
        mtrr_memory_type(m, pa) == if forall|u: u64| #[trigger]
            variable_type(m, pa, u) ==> u == 4 || u == 6 {
            Some(MemType::Wt)
        } else {
            None
        },
{
    lemma_type_range(m, pa, type_at(m, j));
    lemma_type_range(m, pa, type_at(m, k));
    lemma_type_range(m, pa, 0);
}

/// The variable types of `pa` are all WT or WB exactly when the types of the ranges that map it
/// are.
proof fn lemma_wt_wb(m: Mtrrs, pa: u64)
    ensures
        (forall|u: u64| #[trigger] variable_type(m, pa, u) ==> u == 4 || u == 6) == (forall|j: int|
            0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) ==> type_at(m, j) == 4
                || type_at(m, j) == 6),
{
    assert forall|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && (forall|u: u64| #[trigger]
            variable_type(m, pa, u) ==> u == 4 || u == 6) implies type_at(m, j) == 4 || type_at(
        m,
        j,
    ) == 6 by {
        lemma_type_range(m, pa, type_at(m, j));
    }
    assert forall|u: u64| #[trigger]
        variable_type(m, pa, u) && (forall|j: int|
            0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) ==> type_at(m, j) == 4
                || type_at(m, j) == 6) implies u == 4 || u == 6 by {
        lemma_type_range(m, pa, u);
    }
}

/// The memory type that the MTRRs give `pa` is what a pass over the variable ranges shows.
pub proof fn lemma_mtrr_type(
    m: Mtrrs,
    pa: u64,
    any: bool,
    uc: bool,
    first: u64,
    same: bool,
    wt_wb: bool,
)
    requires
        scanned(m, pa, any, uc, first, same, wt_wb),
    ensures
        mtrr_memory_type(m, pa) == from_scan(m, pa, any, uc, first, same, wt_wb),
{
    if bit(m.def_type, 11) && !(pa < 0x10_0000 && bit(m.def_type, 10)) {
        if !any {
            lemma_no_range(m, pa);
        } else if uc {
            let j = choose|j: int|
                0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == 0;
            lemma_uc_range(m, pa, j);
        } else {
            let j = choose|j: int|
                0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == first;
            if same {
                lemma_one_type(m, pa, j);
            } else {
                let k = choose|k: int|
                    !(0 <= k < m.variable.len() && #[trigger] maps_at(m, k, pa) ==> type_at(m, k)
                        == first);
                lemma_mixed(m, pa, j, k);
                lemma_wt_wb(m, pa);
            }
        }
    }
}

} // verus!
