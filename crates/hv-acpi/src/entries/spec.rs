// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Spec functions for entry lists.
use super::{Entries, EntryKind};
use crate::bytes::spec::*;
use vstd::prelude::*;

verus! {

/// The size of an entry's type and length fields.
pub open spec fn header_len(wide: bool) -> int {
    if wide {
        4
    } else {
        2
    }
}

/// The length field of the entry at `t[pos]`.
pub open spec fn entry_len(t: Seq<u8>, pos: int, wide: bool) -> int {
    if wide {
        spec_u16(t, pos + 2) as int
    } else {
        t[pos + 1] as int
    }
}

/// An entry header fits in `t[pos..end]`, and the entry covers its header and ends by `end`.
pub open spec fn has_entry(t: Seq<u8>, pos: int, end: int, wide: bool) -> bool {
    &&& pos + header_len(wide) <= end
    &&& header_len(wide) <= entry_len(t, pos, wide) <= end - pos
}

/// Entries of kind `K` exactly cover `t[pos..end]`, and each passes its type-specific checks.
pub open spec fn entries_valid<'a, K: EntryKind<'a>>(t: Seq<u8>, pos: int, end: int) -> bool
    decreases end - pos,
{
    if pos >= end {
        pos == end
    } else if has_entry(t, pos, end, K::spec_wide()) {
        let next = pos + entry_len(t, pos, K::spec_wide());
        K::spec_valid(t, pos, next) && entries_valid::<K>(t, next, end)
    } else {
        false
    }
}

/// `start..end` lies within `t`, and valid entries of kind `K` exactly cover it.
pub open spec fn parses<'a, K: EntryKind<'a>>(t: Seq<u8>, start: int, end: int) -> bool {
    0 <= start <= end <= t.len() && entries_valid::<K>(t, start, end)
}

/// The decoded entries of `t[pos..end]`, up to the first one whose header doesn't fit.
pub open spec fn entries<'a, K: EntryKind<'a>>(t: &'a [u8], pos: int, end: int) -> Seq<K::Item>
    decreases end - pos,
{
    if has_entry(t@, pos, end, K::spec_wide()) {
        let next = pos + entry_len(t@, pos, K::spec_wide());
        seq![K::spec_decode(t, pos, next)] + entries::<K>(t, next, end)
    } else {
        seq![]
    }
}

impl<'a, K: EntryKind<'a>> vstd::std_specs::iter::IteratorSpecImpl for Entries<'a, K> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    open spec fn remaining(&self) -> Seq<K::Item> {
        self.spec_items()
    }

    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(self.spec_items().len(), |i: int| true)
    }

    open spec fn decrease(&self) -> Option<nat> {
        Some(self.spec_measure())
    }

    open spec fn peek(&self, index: int) -> Option<K::Item> {
        None
    }
}

} // verus!
