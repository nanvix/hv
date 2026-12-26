// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Evidence of the 8-byte stores that hv's glue made to one of the root's pages, for the pages
//! that hv writes for a child's guest (hv-spec's `abi::pages`): the hypercall page and the
//! reference TSC page.
//!
//! A [`Stores`] starts empty, and nothing but the glue's trusted store (hv-vp's
//! `Blocks::write_root_word`, docs/TRUSTED.md) adds to its log, since its fields are private to
//! this module. So a writer that returns one whose log holds a page's stores made those stores,
//! in that order, through it: one that dropped a store, reordered them, or added one through it
//! wouldn't verify. The log doesn't see stores through another `Stores` for the same page, or
//! through the glue's other root writes (`Blocks::write_root`): that the writers make none, so
//! that the log is every store to the page while they write it, is review's (docs/TRUSTED.md).

use vstd::prelude::*;

verus! {

/// The 8-byte stores, in order, by word index and value, that hv's glue made to the root's page
/// `page()`, by page number. Its log is ghost: in plain builds it holds only the page.
pub struct Stores {
    page: u64,
    #[allow(dead_code)]
    log: Ghost<Seq<(nat, u64)>>,
}

impl Stores {
    /// No stores yet, to the root's page `page`, by page number.
    pub fn new(page: u64) -> (s: Self)
        ensures
            s.page() == page,
            s.log() == Seq::<(nat, u64)>::empty(),
    {
        Stores { page, log: Ghost(Seq::empty()) }
    }

    /// The root's page that the stores went to, by page number.
    pub closed spec fn spec_page(&self) -> u64 {
        self.page
    }

    /// The root's page that the stores went to, by page number, as `spec_page` says.
    #[verifier::when_used_as_spec(spec_page)]
    pub fn page(&self) -> (r: u64)
        ensures
            r == self.page(),
    {
        self.page
    }

    /// The stores, in order, by word index and value.
    pub closed spec fn log(&self) -> Seq<(nat, u64)> {
        self.log@
    }
}

} // verus!
