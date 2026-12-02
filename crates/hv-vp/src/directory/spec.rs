// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// The key of the slot of VP `i` of partition `p`.
pub open spec fn key(p: nat, i: nat) -> nat {
    p * MAX_VPS as nat + i
}

} // verus!
