// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the decoder computes: the legacy prefixes of an instruction's bytes.

use hv_hwspec::insn::prefix_count;
use vstd::prelude::*;

verus! {

/// The legacy prefixes that `bytes` start with.
pub open spec fn legacy(bytes: Seq<u8>) -> Seq<u8> {
    bytes.take(prefix_count(bytes) as int)
}

} // verus!
