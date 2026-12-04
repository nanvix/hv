// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The views of translations, and what a walk's outcome must be.

use hv_hwspec::paging::WalkResult;
use hv_hwspec::{addr, paging};
use vstd::prelude::*;

use super::*;
use crate::memory::GpaReader;

verus! {

impl View for PageSize {
    type V = addr::PageSize;

    open spec fn view(&self) -> addr::PageSize {
        match self {
            PageSize::Size4K => addr::PageSize::Size4K,
            PageSize::Size2M => addr::PageSize::Size2M,
            PageSize::Size4M => addr::PageSize::Size4M,
            PageSize::Size1G => addr::PageSize::Size1G,
        }
    }
}

impl View for Rights {
    type V = paging::Rights;

    open spec fn view(&self) -> paging::Rights {
        paging::Rights {
            writable: self.writable,
            user: self.user,
            execute_disable: self.execute_disable,
        }
    }
}

impl View for Translation {
    type V = paging::Translation;

    open spec fn view(&self) -> paging::Translation {
        paging::Translation {
            page: self.page,
            size: self.size@,
            rights: self.rights@,
            pat_index: self.pat_index,
            global: self.global,
            pkey: self.pkey,
        }
    }
}

/// Whether `r`, the outcome of a walk through `mem`, is `w`, the model's outcome, or a failure to
/// read an entry that `mem` can't read.
pub open spec fn walk_matches<M: GpaReader>(
    mem: &M,
    r: Result<Translation, Fault>,
    w: WalkResult,
) -> bool {
    match r {
        Ok(t) => w == WalkResult::Translated(t@) && t.pkey < 16,
        Err(Fault::NotPresent) => w is NotPresent,
        Err(Fault::ReservedBit) => w is ReservedBit,
        Err(Fault::NonCanonical) => w is NonCanonical,
        Err(Fault::Denied) => false,
        Err(Fault::Unreadable(gpa)) => !mem.readable(gpa),
    }
}

} // verus!
