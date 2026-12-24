// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for what the firmware's WSMTs promise together.
use super::Wsmt;
use super::spec::*;
use crate::root_view::AcpiMemory;
use vstd::prelude::*;

verus! {

/// Taking `a` and `b` together first, then `c`, is taking `a` with the two others.
pub(super) proof fn lemma_both(a: Option<Wsmt>, b: Option<Wsmt>, c: Option<Wsmt>)
    ensures
        both(both(a, b), c) == both(a, both(b, c)),
{
    if let (Some(a), Some(b), Some(c)) = (a, b, c) {
        let (a, b, c) = (a.flags, b.flags, c.flags);
        assert((a & b) & c == a & (b & c)) by (bit_vector);
    }
}

/// Where the WSMTs among the tables at `addresses` promise `flags` together, each of them does.
pub proof fn lemma_each<M: AcpiMemory>(mem: &M, addresses: Seq<u64>, flags: u32, i: int)
    requires
        together(mem, addresses) matches Some(all) && all.flags & flags == flags,
        0 <= i < addresses.len(),
    ensures
        promise(mem, addresses[i]) matches Some(one) ==> one.flags & flags == flags,
    decreases addresses.len(),
{
    let rest = addresses.drop_first();
    if let (Some(first), Some(others)) = (promise(mem, addresses[0]), together(mem, rest)) {
        let (a, b) = (first.flags, others.flags);
        assert((a & b) & flags == flags ==> a & flags == flags && b & flags == flags)
            by (bit_vector);
    }
    if i > 0 {
        assert(rest[i - 1] == addresses[i]);
        if together(mem, rest) is Some {
            lemma_each(mem, rest, flags, i - 1);
        } else {
            lemma_none(mem, rest, i - 1);
        }
    }
}

/// Where no table at `addresses` promises anything, none of them is a WSMT.
proof fn lemma_none<M: AcpiMemory>(mem: &M, addresses: Seq<u64>, i: int)
    requires
        together(mem, addresses) is None,
        0 <= i < addresses.len(),
    ensures
        promise(mem, addresses[i]) is None,
    decreases addresses.len(),
{
    if i > 0 {
        assert(addresses.drop_first()[i - 1] == addresses[i]);
        lemma_none(mem, addresses.drop_first(), i - 1);
    }
}

} // verus!
