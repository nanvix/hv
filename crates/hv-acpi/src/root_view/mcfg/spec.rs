// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Spec functions for the root's copy of the MCFG.
use crate::mcfg::spec::allocations;
use crate::mcfg::{ALLOCATION_LEN, FIXED_LEN};
use crate::write::spec::{finished, le16, le64};
use vstd::prelude::*;

verus! {

/// The number of whole allocations in the MCFG `t`.
pub open spec fn count(t: Seq<u8>) -> int {
    (t.len() - FIXED_LEN) / ALLOCATION_LEN as int
}

/// The length of the fixed part and the whole allocations of the MCFG `t`.
pub open spec fn whole(t: Seq<u8>) -> int {
    FIXED_LEN + count(t) * ALLOCATION_LEN
}

/// An allocation of the MCFG `t` is for segment `s`.
pub open spec fn listed(t: Seq<u8>, s: u16) -> bool {
    exists|i: int| 0 <= i < allocations(t).len() && #[trigger] allocations(t)[i].segment == s
}

/// `s` is hv-ctl's segment for the MCFG `t`: the highest segment that `t` doesn't list.
pub open spec fn free(t: Seq<u8>, s: u16) -> bool {
    &&& !listed(t, s)
    &&& forall|u: u16| s < u ==> listed(t, u)
}

/// The allocation of bus 0 to 0 of `segment` at `ecam`.
pub open spec fn allocation_bytes(segment: u16, ecam: u64) -> Seq<u8> {
    le64(ecam) + le16(segment) + seq![0u8, 0u8, 0u8, 0u8, 0u8, 0u8]
}

/// `c` is the root's copy of the MCFG `t`: `t`'s fixed part and whole allocations, apart from the
/// length and the checksum, at revision 1 if `t` is at revision 0, and then `segment`'s allocation
/// at `ecam`, with its length in its `Length` field and summing to zero.
pub open spec fn is_root_mcfg(t: Seq<u8>, segment: u16, ecam: u64, c: Seq<u8>) -> bool {
    &&& c.len() == whole(t) + ALLOCATION_LEN
    &&& finished(c)
    &&& c.subrange(0, 4) == t.subrange(0, 4)
    &&& c[8] == if t[8] == 0 {
        1
    } else {
        t[8]
    }
    &&& c.subrange(10, whole(t)) == t.subrange(10, whole(t))
    &&& c.subrange(whole(t), c.len() as int) == allocation_bytes(segment, ecam)
}

} // verus!
