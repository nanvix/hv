// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the root's view of the ACPI tables.
use super::AcpiMemory;
use super::spec::*;
use vstd::prelude::*;

verus! {

/// The entry at `pos` comes first in the addresses that `t` lists from `pos` on, and they're all
/// valid exactly when it is and the ones after it are.
pub(super) proof fn lemma_listed<M: AcpiMemory>(mem: &M, t: Seq<u8>, pos: int, wide: bool)
    requires
        0 <= pos,
        pos + width(wide) <= t.len(),
    ensures
        listed(t, pos, wide) == seq![entry_at(t, pos, wide)] + listed(t, pos + width(wide), wide),
        all_valid(mem, listed(t, pos, wide)) == (table(mem, entry_at(t, pos, wide)) is Some
            && all_valid(mem, listed(t, pos + width(wide), wide))),
{
    let all = listed(t, pos, wide);
    let rest = listed(t, pos + width(wide), wide);
    assert(all == seq![entry_at(t, pos, wide)] + rest);
    if table(mem, entry_at(t, pos, wide)) is Some && all_valid(mem, rest) {
        assert forall|i: int| 0 <= i < all.len() implies (#[trigger] table(
            mem,
            all[i],
        )) is Some by {
            if i > 0 {
                assert(all[i] == rest[i - 1]);
            }
        }
    }
    if all_valid(mem, all) {
        assert(all[0] == entry_at(t, pos, wide));
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] table(
            mem,
            rest[i],
        )) is Some by {
            assert(all[i + 1] == rest[i]);
        }
    }
}

} // verus!
