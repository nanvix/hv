// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! NPT (SVM) as a nested paging format, through hv-paging's view of its pages (`Nested`): a page's
//! entry allows reads when it's present, writes when R/W is set, and execution unless NX is set,
//! and its memory type is the entry of hv's PAT that its PAT index selects, which the guest's PAT
//! always combines with (AMD64 APM Vol. 2 §15.25).

use vstd::prelude::*;

use hv_paging::nested::{self, Nested};
use hv_paging::npt::{Attrs, Npt};

use super::{MemType, NestedPaging, Rights};

verus! {

/// hv-paging's memory type `m` as the interface's.
pub open spec fn from_paging(m: nested::MemType) -> MemType {
    match m {
        nested::MemType::Uncacheable => MemType::Uncacheable,
        nested::MemType::WriteCombining => MemType::WriteCombining,
        nested::MemType::WriteThrough => MemType::WriteThrough,
        nested::MemType::WriteProtected => MemType::WriteProtected,
        nested::MemType::WriteBack => MemType::WriteBack,
    }
}

/// The interface's memory type `m` as hv-paging's.
fn to_paging(m: MemType) -> (p: nested::MemType)
    ensures
        from_paging(p) == m,
{
    match m {
        MemType::Uncacheable => nested::MemType::Uncacheable,
        MemType::WriteCombining => nested::MemType::WriteCombining,
        MemType::WriteThrough => nested::MemType::WriteThrough,
        MemType::WriteProtected => nested::MemType::WriteProtected,
        MemType::WriteBack => nested::MemType::WriteBack,
    }
}

impl NestedPaging for Npt {
    open spec fn rights(attrs: Attrs) -> Rights {
        let r = <Npt as Nested>::rights(attrs);
        Rights { read: r.read, write: r.write, execute: r.execute }
    }

    open spec fn memtype(attrs: Attrs) -> Option<MemType> {
        match <Npt as Nested>::memtype(attrs) {
            Some(m) => Some(from_paging(m)),
            None => None,
        }
    }

    open spec fn guest_pat(attrs: Attrs) -> bool {
        <Npt as Nested>::guest_pat(attrs)
    }

    open spec fn overrides_pat() -> bool {
        <Npt as Nested>::overrides_pat()
    }

    fn attrs(rights: Rights, memtype: MemType, guest_pat: bool) -> (attrs: Attrs) {
        let r = nested::Rights { read: rights.read, write: rights.write, execute: rights.execute };
        let m = to_paging(memtype);
        proof {
            <Npt as Nested>::lemma_page(r, m, guest_pat, false);
        }
        <Npt as Nested>::make_page(r, m, guest_pat, false)
    }
}

} // verus!
