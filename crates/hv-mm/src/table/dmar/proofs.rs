// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::lemma_div_is_ordered;
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

/// A unit's registers take from one page to 2^15 pages.
pub(super) proof fn lemma_register_bytes(size: u8)
    ensures
        ((size & 0xf) as u64) < 64,
        0x1000 <= spec::register_bytes(size) <= 0x800_0000,
{
    let n = (size & 0xf) as u64;
    assert(n <= 15) by (bit_vector)
        requires
            n == (size & 0xf) as u64,
    ;
    assert(0x1000 <= 0x1000u64 << n <= 0x800_0000) by (bit_vector)
        requires
            n <= 15,
    ;
}

/// The frames that bytes `base..=last` touch start at `base`'s frame and end after `last`'s,
/// below the frame of the address space's end.
pub(super) proof fn lemma_touched(base: nat, last: nat)
    requires
        base <= last <= u64::MAX,
    ensures
        touched(base, last).start == base / 0x1000,
        touched(base, last).end() == last / 0x1000 + 1,
        touched(base, last).end() <= 0x10_0000_0000_0000,
{
    lemma_div_is_ordered(base as int, last as int, 0x1000);
    lemma_div_is_ordered(last as int, u64::MAX as int, 0x1000);
    assert(u64::MAX as int / 0x1000 == 0xf_ffff_ffff_ffff);
}

} // verus!
