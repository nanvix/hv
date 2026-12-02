// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The view of the paging controls as hv-hwspec's.

use hv_hwspec::paging;
use vstd::prelude::*;

use super::*;

verus! {

impl View for Controls {
    type V = paging::PagingMode;

    open spec fn view(&self) -> paging::PagingMode {
        paging::PagingMode {
            la57: self.la57,
            nxe: self.nxe,
            wp: self.wp,
            smep: self.smep,
            smap: self.smap,
            maxphyaddr: self.maxphyaddr,
            page_1g: self.page_1g,
        }
    }
}

} // verus!
