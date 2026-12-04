// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The little-endian bytes of an output element. hv-spec's decoding gives the little-endian values
//! of an input page's bytes (`hv_spec::abi::decode::le_u64` and the narrower ones).

use vstd::prelude::*;

verus! {

/// The little-endian bytes of `v`.
pub open spec fn le_bytes(v: u64) -> Seq<u8> {
    seq![
        v as u8,
        (v >> 8u64) as u8,
        (v >> 16u64) as u8,
        (v >> 24u64) as u8,
        (v >> 32u64) as u8,
        (v >> 40u64) as u8,
        (v >> 48u64) as u8,
        (v >> 56u64) as u8,
    ]
}

} // verus!
