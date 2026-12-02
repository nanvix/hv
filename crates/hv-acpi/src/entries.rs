// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lists of variable-length entries that each start with a type and a length: the DMAR remapping
//! structures (16-bit fields), and the MADT, SRAT, and DMAR device-scope entries (8-bit fields).
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::bytes::read_u16;
use core::marker::PhantomData;
use vstd::prelude::*;

verus! {

/// The header width, checks, and decoding of the entries of one kind of list.
pub trait EntryKind<'a>: Sized {
    type Item;

    /// Whether the type and length fields are 16 bits wide rather than 8.
    spec fn spec_wide() -> bool;

    fn wide() -> (r: bool)
        ensures
            r == Self::spec_wide(),
    ;

    /// Type-specific checks on the entry `t[start..end]`.
    spec fn spec_valid(t: Seq<u8>, start: int, end: int) -> bool;

    fn valid(t: &[u8], start: usize, end: usize) -> (r: bool)
        requires
            start + spec::header_len(Self::spec_wide()) <= end <= t.len(),
        ensures
            r == Self::spec_valid(t@, start as int, end as int),
    ;

    spec fn spec_decode(t: &'a [u8], start: int, end: int) -> Self::Item;

    fn decode(t: &'a [u8], start: usize, end: usize) -> (r: Self::Item)
        requires
            start + spec::header_len(Self::spec_wide()) <= end <= t.len(),
            Self::spec_valid(t@, start as int, end as int),
        ensures
            r == Self::spec_decode(t, start as int, end as int),
    ;
}

/// The length of the entry at `t[pos]`, if its header fits before `end` and the entry ends by `end`.
fn entry_len<'a, K: EntryKind<'a>>(t: &[u8], pos: usize, end: usize) -> (r: Option<usize>)
    requires
        pos <= end <= t.len(),
    ensures
        r is Some <==> spec::has_entry(t@, pos as int, end as int, K::spec_wide()),
        r matches Some(n) ==> n == spec::entry_len(t@, pos as int, K::spec_wide()),
{
    let wide = K::wide();
    let header = if wide {
        4
    } else {
        2
    };
    if end - pos < header {
        return None;
    }
    let len = if wide {
        read_u16(t, pos + 2) as usize
    } else {
        t[pos + 1] as usize
    };
    if len < header || len > end - pos {
        return None;
    }
    Some(len)
}

/// Whether the valid entries of kind `K` exactly cover `t[start..end]`.
pub(crate) fn validate<'a, K: EntryKind<'a>>(t: &[u8], start: usize, end: usize) -> (r: bool)
    requires
        start <= end <= t.len(),
    ensures
        r == spec::entries_valid::<K>(t@, start as int, end as int),
{
    let mut pos = start;
    while pos < end
        invariant
            start <= pos <= end <= t.len(),
            spec::entries_valid::<K>(t@, start as int, end as int) == spec::entries_valid::<K>(
                t@,
                pos as int,
                end as int,
            ),
        decreases end - pos,
    {
        let len = match entry_len::<K>(t, pos, end) {
            Some(len) => len,
            None => return false,
        };
        if !K::valid(t, pos, pos + len) {
            return false;
        }
        pos += len;
    }
    true
}

/// An iterator over the entries of `table[pos..end]`.
#[derive(Debug)]
pub struct Entries<'a, K: EntryKind<'a>> {
    table: &'a [u8],
    pos: usize,
    end: usize,
    kind: PhantomData<K>,
}

impl<'a, K: EntryKind<'a>> Entries<'a, K> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.pos <= self.end <= self.table.len()
        &&& spec::entries_valid::<K>(self.table@, self.pos as int, self.end as int)
    }

    /// The entries that the iterator has yet to yield.
    pub closed spec fn spec_items(self) -> Seq<K::Item> {
        spec::entries::<K>(self.table, self.pos as int, self.end as int)
    }

    /// Decreases with every entry the iterator yields.
    pub closed spec fn spec_measure(self) -> nat {
        (self.end - self.pos) as nat
    }

    pub closed spec fn spec_new(table: &'a [u8], start: int, end: int) -> Self {
        Entries { table, pos: start as usize, end: end as usize, kind: PhantomData }
    }

    /// The entries of `t[start..end]`, if valid entries of kind `K` exactly cover that range.
    pub fn parse(t: &'a [u8], start: usize, end: usize) -> (r: Option<Self>)
        ensures
            r is Some <==> spec::parses::<K>(t@, start as int, end as int),
            r matches Some(e) ==> e.spec_items() == spec::entries::<K>(t, start as int, end as int),
    {
        if start <= end && end <= t.len() && validate::<K>(t, start, end) {
            Some(Entries::new(t, start, end))
        } else {
            None
        }
    }

    pub(crate) fn new(table: &'a [u8], start: usize, end: usize) -> (r: Self)
        requires
            start <= end <= table.len(),
            spec::entries_valid::<K>(table@, start as int, end as int),
        ensures
            r == Self::spec_new(table, start as int, end as int),
            r.spec_items() == spec::entries::<K>(table, start as int, end as int),
    {
        Entries { table, pos: start, end, kind: PhantomData }
    }
}

impl<'a, K: EntryKind<'a>> Iterator for Entries<'a, K> {
    type Item = K::Item;

    fn next(&mut self) -> (r: Option<K::Item>) {
        proof { use_type_invariant(&*self) }
        let len = entry_len::<K>(self.table, self.pos, self.end)?;
        let item = K::decode(self.table, self.pos, self.pos + len);
        self.pos += len;
        Some(item)
    }
}

} // verus!
