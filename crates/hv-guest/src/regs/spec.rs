// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The views of features, registers, and controls as hv-hwspec's.

use hv_hwspec::{linear, paging};
use vstd::prelude::*;

use super::*;

verus! {

impl View for Features {
    type V = linear::Features;

    open spec fn view(&self) -> linear::Features {
        linear::Features {
            maxphyaddr: self.maxphyaddr as u64,
            page_1g: self.page_1g,
            pse36: self.pse36,
            amd: self.amd,
        }
    }
}

impl Features {
    /// MAXPHYADDR is at most 52 (SDM Vol. 3A §5.1.4).
    pub open spec fn wf(&self) -> bool {
        self.maxphyaddr <= 52
    }
}

impl View for Regs {
    type V = linear::LinearRegs;

    open spec fn view(&self) -> linear::LinearRegs {
        linear::LinearRegs {
            cr0: self.cr0,
            cr3: self.cr3,
            cr4: self.cr4,
            efer: self.efer,
            pdptes: self.pdptes@,
            pkru: self.pkru as u64,
            pkrs: self.pkrs,
        }
    }
}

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
            amd: self.amd,
        }
    }
}

} // verus!
