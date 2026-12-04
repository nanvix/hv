// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The views of accesses as hv-hwspec's.

use hv_hwspec::{addr, paging};
use vstd::prelude::*;

use super::*;

verus! {

impl View for AccessKind {
    type V = addr::AccessKind;

    open spec fn view(&self) -> addr::AccessKind {
        match self {
            AccessKind::Read => addr::AccessKind::Read,
            AccessKind::Write => addr::AccessKind::Write,
            AccessKind::Execute => addr::AccessKind::Execute,
        }
    }
}

impl View for Access {
    type V = paging::Access;

    open spec fn view(&self) -> paging::Access {
        paging::Access { kind: self.kind@, cpl3: self.cpl3, implicit: self.implicit, ac: self.ac }
    }
}

} // verus!
