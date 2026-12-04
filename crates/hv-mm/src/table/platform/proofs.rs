// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::spec::{address_bits, frame_limit};
use super::*;

verus! {

/// The processor's physical addresses reach from 4 GiB to 2^52 bytes.
pub(super) proof fn lemma_frame_limit(address_sizes: u32)
    ensures
        LOW_FRAMES <= frame_limit(address_sizes) <= hv_boot::info::MAX_FRAMES,
{
    let n = (address_bits(address_sizes) - 12) as u64;
    assert(hv_boot::info::MAX_FRAMES == 0x100_0000_0000) by (compute);
    assert(0x10_0000 <= 1u64 << n <= 0x100_0000_0000) by (bit_vector)
        requires
            20 <= n <= 40,
    ;
}

} // verus!
