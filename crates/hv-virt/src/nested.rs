// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Nested paging (VMX: EPT; SVM: NPT): what a leaf of a partition's nested page tables means in
//! hv-spec's terms. hv-paging owns the table core and the entry encodings, and a format
//! implements `NestedPaging` on top of them.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// Access rights, or the accesses that need them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rights {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

/// The memory type that a nested translation gives the accesses through it, which the guest's
/// PAT then combines with (VMX: the EPT memory type, with IPAT clear; SVM: the host PAT entry that
/// the nested entry selects).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemType {
    Uncacheable,
    WriteCombining,
    WriteThrough,
    WriteProtected,
    WriteBack,
}

/// A nested paging format, through the attributes of its leaves. It becomes an extension of
/// hv-paging's `format::Format`, whose leaf attributes `Attrs` are, once that lands.
pub trait NestedPaging {
    type Attrs;

    spec fn rights(attrs: Self::Attrs) -> Rights;

    spec fn memtype(attrs: Self::Attrs) -> MemType;

    /// The attributes of a leaf with `rights` and `memtype`. A format expresses every right set
    /// that hv-spec lets a translation have (`Perms::wf`): EPT, like NPT, needs read, since hv
    /// doesn't use EPT's execute-only translations, which not every CPU supports.
    fn attrs(rights: Rights, memtype: MemType) -> (attrs: Self::Attrs)
        requires
            rights@.wf(),
        ensures
            Self::rights(attrs) == rights,
            Self::memtype(attrs) == memtype,
    ;
}

} // verus!
