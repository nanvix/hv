// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The capabilities of a processor that runs guests.

use hv_hwspec::svm::caps::{SvmCaps, np};
use vstd::prelude::*;

verus! {

/// Capabilities `caps` are ones that discovery accepts, as every processor's are (`caps::Caps`'s
/// invariant): nested paging, an ASID for guests, a physical-address width of at most 52 bits, and
/// a linear one of 48 or 57.
pub open spec fn usable(caps: SvmCaps) -> bool {
    &&& np(caps)
    &&& caps.nasid >= 2
    &&& caps.phys_width <= 52
    &&& caps.linear_width == 48 || caps.linear_width == 57
}

} // verus!
