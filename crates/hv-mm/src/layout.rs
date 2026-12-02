// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv runs on 64-bit targets only, and proofs about indices rely on it. Plain builds check it
//! with a static assertion.

use vstd::prelude::*;

verus! {

global layout usize is size == 8;

} // verus!
