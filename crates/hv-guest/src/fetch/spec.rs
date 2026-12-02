// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where instruction bytes are.

use hv_hwspec::fetch::code_linear_addr;
use hv_hwspec::linear;
use vstd::prelude::*;

use super::*;

verus! {

impl View for CodeSegment {
    type V = hv_hwspec::fetch::CodeSegment;

    open spec fn view(&self) -> hv_hwspec::fetch::CodeSegment {
        hv_hwspec::fetch::CodeSegment {
            base: self.base,
            limit: self.limit,
            long: self.long,
            default_big: self.default_big,
        }
    }
}

/// The linear address of byte `i` of the instruction at `rip` in `cs`, if its offset in the code
/// segment doesn't wrap around and segmentation lets the processor fetch it.
pub open spec fn byte_linear_addr(
    regs: linear::LinearRegs,
    cs: hv_hwspec::fetch::CodeSegment,
    rip: u64,
    i: int,
) -> Option<u64> {
    if rip + i > u64::MAX {
        None
    } else {
        code_linear_addr(regs.efer, cs, (rip + i) as u64)
    }
}

} // verus!
