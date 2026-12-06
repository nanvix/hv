// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pieces that an overlay or an omission cuts out of a region, and what a sequence of overlays
//! leaves.

use vstd::prelude::*;

use crate::linux::e820::spec::has;
use crate::linux::e820::{Kind, Region};

verus! {

/// The part of `m` before `r`.
pub open spec fn before(m: Region, r: Region) -> Region {
    Region {
        start: m.start,
        end: if m.end < r.start {
            m.end
        } else {
            r.start
        },
        kind: m.kind,
    }
}

/// The part of `m` after `r`.
pub open spec fn after(m: Region, r: Region) -> Region {
    Region {
        start: if m.start > r.end {
            m.start
        } else {
            r.end
        },
        end: m.end,
        kind: m.kind,
    }
}

/// `map` with each region of `rs` overlaid in turn gives the address `a` the kind `k`: the last
/// region of `rs` that holds `a` decides, and `map` does if none holds it.
pub open spec fn overlaid(map: Seq<Region>, rs: Seq<Region>, a: int, k: Kind) -> bool
    decreases rs.len(),
{
    if rs.len() == 0 {
        has(map, a, k)
    } else if rs.last().start <= a < rs.last().end {
        k == rs.last().kind
    } else {
        overlaid(map, rs.drop_last(), a, k)
    }
}

/// A region of `rs` holds the address `a`.
pub open spec fn covered(rs: Seq<Region>, a: int) -> bool {
    exists|i: int| #![trigger rs[i]] 0 <= i < rs.len() && rs[i].start <= a < rs[i].end
}

} // verus!
