// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Spec functions for writes.
use vstd::prelude::*;

verus! {

/// `b` is `a` with at most the bytes in `start..end` changed.
pub open spec fn same_outside(a: Seq<u8>, b: Seq<u8>, start: int, end: int) -> bool {
    &&& b.len() == a.len()
    &&& forall|i: int| 0 <= i < a.len() && !(start <= i < end) ==> #[trigger] b[i] == a[i]
}

} // verus!
