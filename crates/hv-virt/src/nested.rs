// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Nested paging (VMX: EPT; SVM: NPT): what a leaf of a partition's nested page tables means in
//! hv-spec's terms. hv-paging owns the table engine and the entry encodings (`Format`), and a
//! nested format extends them with the meaning of its leaves' attributes. hv-virt implements the
//! extension for hv-paging's formats (EPT: `ept`; NPT: `npt`), since hv-paging depends on neither
//! hv-spec nor hv-virt.

use vstd::prelude::*;

use hv_paging::format::Format;

pub mod ept;
pub mod npt;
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

/// The memory type that a nested translation gives the accesses through it (VMX: the EPT memory
/// type; SVM: the host PAT entry that the nested entry selects). The guest's PAT combines with it,
/// unless the translation overrides the guest's PAT (`NestedPaging::guest_pat`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemType {
    Uncacheable,
    WriteCombining,
    WriteThrough,
    WriteProtected,
    WriteBack,
}

/// A nested paging format: hv-paging's format of the partition's tables, with the rights and the
/// memory type of its pages' attributes.
pub trait NestedPaging: Format {
    /// The accesses that a page with `attrs` allows.
    spec fn rights(attrs: Self::Attrs) -> Rights;

    /// The memory type of a page with `attrs`: none if the format doesn't define the encoding.
    spec fn memtype(attrs: Self::Attrs) -> Option<MemType>;

    /// The guest's PAT combines with the memory type of a page with `attrs`. Otherwise every
    /// access through the page gets that type, whatever the guest's PAT says (EPT: IPAT set),
    /// which hv uses only for child RAM on CPUs without self-snoop (docs/abi.md, "Memory").
    spec fn guest_pat(attrs: Self::Attrs) -> bool;

    /// The format can make a page's memory type override the guest's PAT (EPT can; NPT can't).
    spec fn overrides_pat() -> bool;

    /// The attributes of a page with `rights` and `memtype`, with the guest's PAT combining with
    /// the type if `guest_pat`, valid for the format. A format expresses every right set that
    /// hv-spec lets a translation have (`Perms::wf`): EPT, like NPT, needs read, since hv doesn't
    /// use EPT's execute-only translations, which not every CPU supports.
    fn attrs(rights: Rights, memtype: MemType, guest_pat: bool) -> (attrs: Self::Attrs)
        requires
            rights@.wf(),
            guest_pat || Self::overrides_pat(),
        ensures
            Self::rights(attrs) == rights,
            Self::memtype(attrs) == Some(memtype),
            Self::guest_pat(attrs) == guest_pat,
            Self::attrs_wf(attrs),
    ;
}

} // verus!
