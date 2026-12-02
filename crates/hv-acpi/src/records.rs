// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Arrays of fixed-size records: the RSDT and XSDT entries, the MCFG allocations, and the paths of
//! DMAR device scopes.
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

use core::marker::PhantomData;
use vstd::prelude::*;

verus! {

/// The size and decoding of one record.
pub trait RecordKind {
    type Item;

    spec fn spec_size() -> nat;

    fn size() -> (r: usize)
        ensures
            r == Self::spec_size(),
            r > 0,
    ;

    spec fn spec_decode(t: Seq<u8>, pos: int) -> Self::Item;

    fn decode(t: &[u8], pos: usize) -> (r: Self::Item)
        requires
            pos + Self::spec_size() <= t.len(),
        ensures
            r == Self::spec_decode(t@, pos as int),
    ;
}

/// An iterator over `count` consecutive records that start at `table[pos]`.
#[derive(Debug)]
pub struct Records<'a, K: RecordKind> {
    table: &'a [u8],
    pos: usize,
    count: usize,
    kind: PhantomData<K>,
}

impl<'a, K: RecordKind> Records<'a, K> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.pos + self.count * K::spec_size() <= self.table.len()
    }

    /// The records that the iterator has yet to yield.
    pub closed spec fn spec_items(self) -> Seq<K::Item> {
        spec::records::<K>(self.table@, self.pos as int, self.count as int)
    }

    /// Decreases with every record the iterator yields.
    pub closed spec fn spec_measure(self) -> nat {
        self.count as nat
    }

    pub closed spec fn spec_new(table: &'a [u8], pos: int, count: int) -> Self {
        Records { table, pos: pos as usize, count: count as usize, kind: PhantomData }
    }

    pub(crate) fn new(table: &'a [u8], pos: usize, count: usize) -> (r: Self)
        requires
            pos + count * K::spec_size() <= table.len(),
        ensures
            r == Self::spec_new(table, pos as int, count as int),
            r.spec_items() == spec::records::<K>(table@, pos as int, count as int),
    {
        Records { table, pos, count, kind: PhantomData }
    }
}

impl<'a, K: RecordKind> Iterator for Records<'a, K> {
    type Item = K::Item;

    fn next(&mut self) -> (r: Option<K::Item>) {
        proof { use_type_invariant(&*self) }
        if self.count == 0 {
            return None;
        }
        let size = K::size();
        proof { proofs::lemma_next::<K>(self.table@, self.pos as int, self.count as int) }
        let item = K::decode(self.table, self.pos);
        self.count -= 1;
        self.pos += size;
        Some(item)
    }
}

} // verus!
