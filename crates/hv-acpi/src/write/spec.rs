// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Spec functions for writes.
use crate::bytes::spec::spec_u32;
use crate::sdt::spec::spec_checksum;
use vstd::prelude::*;

verus! {

/// `b` is `a` with at most the bytes in `start..end` changed.
pub open spec fn same_outside(a: Seq<u8>, b: Seq<u8>, start: int, end: int) -> bool {
    &&& b.len() == a.len()
    &&& forall|i: int| 0 <= i < a.len() && !(start <= i < end) ==> #[trigger] b[i] == a[i]
}

/// The table `t` holds its own size in its `Length` field, and sums to zero.
pub open spec fn finished(t: Seq<u8>) -> bool {
    &&& spec_u32(t, 4) == t.len()
    &&& spec_checksum(t) == 0
}

} // verus!
