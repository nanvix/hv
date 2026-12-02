// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for DMAR device scopes.
use vstd::prelude::*;

verus! {

/// A path of two-byte hops fits in the device scope `[s, e)` after its six-byte header.
pub(super) proof fn lemma_path_fits(s: int, e: int)
    requires
        s + 6 <= e,
    ensures
        s + 6 + (e - s - 6) / 2 * 2 <= e,
{
}

} // verus!
