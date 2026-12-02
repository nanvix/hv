// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pieces that an overlay cuts out of a region.

use vstd::prelude::*;

use crate::linux::e820::Region;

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

} // verus!
