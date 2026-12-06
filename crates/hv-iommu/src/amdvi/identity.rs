// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The frames that the identity domain leaves out on AMD-Vi (docs/architecture/boot.md, "AMD-Vi
//! first"), for `boot::map_identity`: hv's; the root's page of all ones, which devices mustn't
//! rewrite, and which isn't hv's but `Reserved`; and FD_0000_0000h to FF_FFFF_FFFFh, where the
//! page tables, with HTRangeIgnore clear, would decide access to the configuration, extended
//! configuration, and IACK ranges (§2.1.2, Table 3), even below the end of the platform's memory.

use crate::boot::{Frames, check_ranges};
use alloc::vec::Vec;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::boot::{kept, sorted};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The first frame of FD_0000_0000h to FF_FFFF_FFFFh, and the frame after it.
pub const HT_START: u64 = 0xfd0_0000;

pub const HT_END: u64 = 0x1000_0000;

/// The ranges of frames below `bound` that AMD-Vi's identity domain leaves out: `hv`, hv's runs,
/// which must be nonempty, sorted, disjoint, and below `bound`; `ones`, the root's page of all
/// ones, if any; and FD_0000_0000h to FF_FFFF_FFFFh. None where `hv` isn't such ranges, or where
/// `ones` or that range overlaps one of them, which no platform's memory map allows. `hv` must
/// cover every frame of hv's, as the frame table's `Hv` runs do: hv's memory, and the MMIO that
/// hv keeps from the root, among it each IOMMU's register window and each hidden function's real
/// configuration page (#1727), so that no device's DMA reaches them through the domain.
pub fn keep(hv: &[Frames], ones: Option<u64>, bound: u64) -> (r: Option<Vec<Frames>>)
    ensures
        r matches Some(k) ==> {
            &&& sorted(k@, bound)
            &&& forall|f: nat| #[trigger]
                kept(k@, f) == (kept(hv@, f) || f < bound && (spec::ht(f) || spec::is_ones(
                    ones,
                    f,
                )))
        },
{
    if !check_ranges(hv, bound) {
        return None;
    }
    let mut k: Vec<Frames> = Vec::new();
    let mut i: usize = 0;
    while i < hv.len()
        invariant
            i <= hv.len(),
            k@ == hv@.subrange(0, i as int),
        decreases hv.len() - i,
    {
        k.push(hv[i]);
        i += 1;
    }
    proof {
        assert(k@ =~= hv@);
    }
    match ones {
        Some(o) if o < bound => {
            let ghost pre = k@;
            if !insert(&mut k, Frames { start: o, end: o + 1 }, bound) {
                return None;
            }
            proof {
                assert forall|f: nat| #[trigger]
                    kept(k@, f) == (kept(hv@, f) || f < bound && spec::is_ones(ones, f)) by {
                    assert(kept(k@, f) == (kept(pre, f) || o <= f < o + 1));
                }
            }
        },
        _ => {},
    }
    let ghost mid = k@;
    if HT_START < bound {
        let end = if HT_END < bound {
            HT_END
        } else {
            bound
        };
        if !insert(&mut k, Frames { start: HT_START, end }, bound) {
            return None;
        }
        proof {
            assert forall|f: nat| #[trigger]
                kept(k@, f) == (kept(mid, f) || f < bound && spec::ht(f)) by {
                assert(kept(k@, f) == (kept(mid, f) || HT_START <= f < end));
            }
        }
    }
    Some(k)
}

/// Inserts the range `x`, nonempty and below `bound`, into the ranges `keep`, which are nonempty,
/// sorted, disjoint, and below `bound`, if none of them overlaps it; returns whether it did,
/// leaving `keep` as it was if not.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn insert(keep: &mut Vec<Frames>, x: Frames, bound: u64) -> (ok: bool)
    requires
        sorted(old(keep)@, bound),
        x.start < x.end <= bound,
    ensures
        ok ==> sorted(final(keep)@, bound),
        ok ==> forall|f: nat| #[trigger]
            kept(final(keep)@, f) == (kept(old(keep)@, f) || x.start <= f < x.end),
        !ok ==> final(keep)@ == old(keep)@,
{
    let mut p: usize = 0;
    while p < keep.len() && keep[p].end <= x.start
        invariant
            p <= keep.len(),
            forall|j: int| #![trigger keep@[j]] 0 <= j < p ==> keep@[j].end <= x.start,
        decreases keep.len() - p,
    {
        p += 1;
    }
    if p < keep.len() && keep[p].start < x.end {
        return false;
    }
    let ghost pre = keep@;
    proof {
        assert forall|j: int| #![trigger pre[j]] p <= j < pre.len() implies x.end
            <= pre[j].start by {
            if j > p {
                assert(pre[p as int].end <= pre[j].start);
            }
        }
    }
    keep.insert(p, x);
    proof {
        proofs::lemma_inserted(pre, keep@, p as int, x, bound);
    }
    true
}

} // verus!
