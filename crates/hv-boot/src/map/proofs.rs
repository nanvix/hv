// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where the memory map's descriptors lie.

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

/// In a map of `len` bytes that holds whole `size`-byte descriptors, descriptor `index` lies
/// within the map.
pub proof fn lemma_descriptor_in_map(len: nat, size: nat, index: nat)
    requires
        size > 0,
        len % size == 0,
        index < len / size,
    ensures
        index * size + size <= len,
{
    let (len, size, index) = (len as int, size as int, index as int);
    lemma_fundamental_div_mod(len, size);
    lemma_mul_inequality(index + 1, len / size, size);
    assert(index * size + size <= len) by (nonlinear_arith)
        requires
            (index + 1) * size <= (len / size) * size,
            len == size * (len / size) + len % size,
            len % size == 0,
    ;
}

} // verus!
