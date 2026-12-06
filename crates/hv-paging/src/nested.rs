// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Nested paging formats (VMX: EPT; SVM: NPT): what a page's attributes say about a guest's
//! accesses through it, as hv-ept's address spaces build and read them. A nested format extends
//! [`Format`] with views of a page's rights, memory type, and software mark, and builds a page's
//! attributes from them, so that hv-ept's tables, specs, and proofs serve either format
//! (docs/PLAN.md §9.4).

use vstd::prelude::*;

use crate::format::Format;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// Access rights of a guest page, or the accesses that need them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rights {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

/// The memory type of a nested translation (VMX: the EPT memory type; SVM: the type of the host
/// PAT entry that the nested entry selects). The guest's PAT combines with it, unless the
/// translation overrides the guest's PAT (`Nested::guest_pat`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemType {
    Uncacheable,
    WriteCombining,
    WriteThrough,
    WriteProtected,
    WriteBack,
}

impl MemType {
    /// The type's code in an MTRR or an EPT memory-type field (SDM Vol. 3A Table 14-8), which
    /// hv-ept's runs of the root's frames use.
    pub open spec fn spec_code(self) -> u8 {
        match self {
            MemType::Uncacheable => 0,
            MemType::WriteCombining => 1,
            MemType::WriteThrough => 4,
            MemType::WriteProtected => 5,
            MemType::WriteBack => 6,
        }
    }

    /// The type that `code` encodes, if any: the MTRRs' other codes are reserved.
    pub open spec fn of_code(code: u8) -> Option<MemType> {
        if code == 0 {
            Some(MemType::Uncacheable)
        } else if code == 1 {
            Some(MemType::WriteCombining)
        } else if code == 4 {
            Some(MemType::WriteThrough)
        } else if code == 5 {
            Some(MemType::WriteProtected)
        } else if code == 6 {
            Some(MemType::WriteBack)
        } else {
            None
        }
    }

    /// The type's code (`spec_code`).
    pub fn code(self) -> (code: u8)
        ensures
            code == self.spec_code(),
    {
        match self {
            MemType::Uncacheable => 0,
            MemType::WriteCombining => 1,
            MemType::WriteThrough => 4,
            MemType::WriteProtected => 5,
            MemType::WriteBack => 6,
        }
    }

    /// The type that `code` encodes, if any (`of_code`).
    pub fn from_code(code: u8) -> (m: Option<MemType>)
        ensures
            m == MemType::of_code(code),
    {
        if code == 0 {
            Some(MemType::Uncacheable)
        } else if code == 1 {
            Some(MemType::WriteCombining)
        } else if code == 4 {
            Some(MemType::WriteThrough)
        } else if code == 5 {
            Some(MemType::WriteProtected)
        } else if code == 6 {
            Some(MemType::WriteBack)
        } else {
            None
        }
    }
}

/// A nested paging format: a paging format whose pages carry a guest's access rights, a memory
/// type, and a mark that software keeps, as hv-ept builds and reads them. An instance keeps what
/// hv-ept's proofs and hv's run loop rest on:
/// - hardware never writes an entry that the format calls well formed (`Format::wf`): hv's tables
///   change only by hv's stores (NPT presets the accessed and dirty flags for that);
/// - an entry that references a table grants every right, so a page's rights are its own entry's
///   (`Format`'s convention);
/// - the processor ignores the bit that holds the mark (EPT and NPT: bit 11);
/// - the tables have 4 levels.
pub trait Nested: Format {
    /// The accesses that a page with `attrs` allows.
    spec fn rights(attrs: Self::Attrs) -> Rights;

    /// The memory type of a page with `attrs`: none if the format gives it a type outside
    /// [`MemType`].
    spec fn memtype(attrs: Self::Attrs) -> Option<MemType>;

    /// The guest's PAT combines with the memory type of a page with `attrs`. Otherwise every access
    /// through the page gets that type, whatever the guest's PAT says (EPT: IPAT set).
    spec fn guest_pat(attrs: Self::Attrs) -> bool;

    /// The mark that software keeps in a page's entry, such as the one that tells a large
    /// mapping's pages from 4 KiB mappings.
    spec fn mark(attrs: Self::Attrs) -> bool;

    /// The format can make a page's memory type override the guest's PAT (EPT can; NPT can't).
    spec fn overrides_pat() -> bool;

    /// The attributes of a page with `rights` and `memtype`, with the guest's PAT combining with
    /// the type if `guest_pat`, and marked if `mark`.
    spec fn page(rights: Rights, memtype: MemType, guest_pat: bool, mark: bool) -> Self::Attrs;

    /// A page's attributes are valid and say what they were built from, when the format can
    /// express them (`page_ok`).
    proof fn lemma_page(rights: Rights, memtype: MemType, guest_pat: bool, mark: bool)
        requires
            rights.read,
            guest_pat || Self::overrides_pat(),
        ensures
            Self::attrs_wf(Self::page(rights, memtype, guest_pat, mark)),
            Self::rights(Self::page(rights, memtype, guest_pat, mark)) == rights,
            Self::memtype(Self::page(rights, memtype, guest_pat, mark)) == Some(memtype),
            Self::guest_pat(Self::page(rights, memtype, guest_pat, mark)) == guest_pat,
            Self::mark(Self::page(rights, memtype, guest_pat, mark)) == mark,
    ;

    /// Builds the attributes of a page (`page`).
    fn make_page(rights: Rights, memtype: MemType, guest_pat: bool, mark: bool) -> (attrs:
        Self::Attrs)
        requires
            rights.read,
            guest_pat || Self::overrides_pat(),
        ensures
            attrs == Self::page(rights, memtype, guest_pat, mark),
    ;

    /// The accesses that a page with `attrs` allows (`rights`).
    fn rights_of(attrs: Self::Attrs) -> (rights: Rights)
        ensures
            rights == Self::rights(attrs),
    ;

    /// The memory type of a page with `attrs` (`memtype`), for code that checks a page's type
    /// before it reads the page through hv's direct map.
    fn memtype_of(attrs: Self::Attrs) -> (m: Option<MemType>)
        ensures
            m == Self::memtype(attrs),
    ;

    /// The mark of a page with `attrs` (`mark`).
    fn marked(attrs: Self::Attrs) -> (mark: bool)
        ensures
            mark == Self::mark(attrs),
    ;
}

/// Whether format `F` can express a page with `rights`, whose memory type the guest's PAT combines
/// with if `guest_pat`: every format needs reads, which rules out write-only and execute-only
/// pages, and only some can override the guest's PAT. Every format expresses every memory type.
pub open spec fn page_ok<F: Nested>(rights: Rights, guest_pat: bool) -> bool {
    rights.read && (guest_pat || F::overrides_pat())
}

} // verus!
