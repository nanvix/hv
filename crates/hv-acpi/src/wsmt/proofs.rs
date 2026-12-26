// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for what the firmware's WSMTs promise together.
use super::spec::*;
use super::{NEEDED, Wsmt};
use crate::root_view::AcpiMemory;
use crate::root_view::spec::{listed, primary, root_table};
use crate::rsdp::Rsdp;
use crate::sdt::HEADER_LEN;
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

/// Where the WSMTs among the tables at `addresses` promise something together, one of the tables is
/// a WSMT, and each one that is has every flag that they promise. Otherwise, none is.
proof fn lemma_together<M: AcpiMemory>(mem: &M, addresses: Seq<u64>)
    ensures
        match together(mem, addresses) {
            Some(all) => {
                &&& exists|i: int|
                    0 <= i < addresses.len() && #[trigger] promise(mem, addresses[i]) is Some
                &&& forall|i: int|
                    0 <= i < addresses.len() ==> (#[trigger] promise(
                        mem,
                        addresses[i],
                    ) matches Some(one) ==> one.flags & all.flags == all.flags)
            },
            None => forall|i: int|
                0 <= i < addresses.len() ==> #[trigger] promise(mem, addresses[i]) is None,
        },
    decreases addresses.len(),
{
    if addresses.len() > 0 {
        let rest = addresses.drop_first();
        lemma_together(mem, rest);
        assert(forall|i: int| 0 < i < addresses.len() ==> #[trigger] addresses[i] == rest[i - 1]);
        if let Some(all) = together(mem, addresses) {
            assert forall|i: int|
                0 <= i < addresses.len() && #[trigger] promise(
                    mem,
                    addresses[i],
                ) is Some implies promise(mem, addresses[i]).unwrap().flags & all.flags
                == all.flags by {
                let c = promise(mem, addresses[i]).unwrap().flags;
                assert(c & c == c) by (bit_vector);
                if let (Some(first), Some(others)) = (
                    promise(mem, addresses[0]),
                    together(mem, rest),
                ) {
                    let (a, b) = (first.flags, others.flags);
                    assert(c == a || c & b == b ==> c & (a & b) == a & b) by (bit_vector);
                }
            }
        }
        if together(mem, rest) is Some {
            let i = choose|i: int| 0 <= i < rest.len() && #[trigger] promise(mem, rest[i]) is Some;
            assert(promise(mem, addresses[i + 1]) is Some);
        }
    }
}

/// Where the WSMTs that the firmware lists promise every flag that hv needs together, as `check`
/// asks, the firmware vouches for its SMI handlers.
pub proof fn lemma_vouched<M: AcpiMemory>(mem: &M, rsdp: Rsdp)
    requires
        promises(mem, rsdp) matches Some(all) && all.flags & NEEDED == NEEDED,
    ensures
        vouched(mem, rsdp),
{
    if let Some((root, wide)) = primary(rsdp) {
        if let Some(t) = root_table(mem, root, wide) {
            lemma_together(mem, listed(t, HEADER_LEN as int, wide));
            let all = promises(mem, rsdp).unwrap().flags;
            assert forall|one: u32| #[trigger] (one & all) == all implies one & NEEDED
                == NEEDED by {
                assert(one & all == all && all & NEEDED == NEEDED ==> one & NEEDED == NEEDED)
                    by (bit_vector);
            }
        }
    }
}

} // verus!
