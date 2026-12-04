// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What SVM permission maps intercept (§15.10.1), and what the backend builds from a policy.

use hv_hwspec::bits::bit;
use hv_virt::filter::spec as virt;
use vstd::prelude::*;

verus! {

/// Bit `i` of a map that `words` hold: bit `i % 64` of word `i / 64`, which in memory is bit
/// `i % 8` of byte `i / 8`, as the processor reads it.
pub open spec fn bit_set(words: Seq<u64>, i: int) -> bool {
    bit(words[i / 64], (i % 64) as u64)
}

/// Bit `i` of an IOPM filled from `policy`: port `i`'s decision, and set after the ports.
pub open spec fn filled_io_bit(policy: virt::Filter, i: int) -> bool {
    i >= 0x1_0000 || (policy.port)(i as u16)
}

/// IOPM `io` decides every port as `policy` does, and sets every bit after the ports.
pub open spec fn io_filled(io: Seq<u64>, policy: virt::Filter) -> bool {
    forall|i: int| 0 <= i < 0x1_8000 ==> #[trigger] bit_set(io, i) == filled_io_bit(policy, i)
}

} // verus!
