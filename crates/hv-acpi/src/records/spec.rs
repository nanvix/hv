// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Spec functions for record arrays.
use super::{RecordKind, Records};
use vstd::prelude::*;

verus! {

/// The `count` records that start at `t[pos]`.
pub open spec fn records<K: RecordKind>(t: Seq<u8>, pos: int, count: int) -> Seq<K::Item> {
    Seq::new(count as nat, |i: int| K::spec_decode(t, pos + i * K::spec_size()))
}

impl<'a, K: RecordKind> vstd::std_specs::iter::IteratorSpecImpl for Records<'a, K> {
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
