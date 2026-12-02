// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the control word.

use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest};
use vstd::prelude::*;

use hv_abi_verus::hypercall::control;
use hv_spec::abi;

verus! {

/// The fields that the dispatcher takes from control word `x` with masks and shifts are hv-spec's,
/// and `x` sets no reserved bit exactly when it is its fields.
pub(super) proof fn lemma_fields(x: u64)
    ensures
        control::FAST == 0x1_0000,
        (x & 0xffff) as nat == abi::code(x as nat),
        (x & 0x1_0000 != 0) == abi::fast(x as nat),
        ((x >> 32u32) & 0xfff) as nat == abi::rep_count(x as nat),
        ((x >> 48u32) & 0xfff) as nat == abi::rep_start(x as nat),
        (x & 0xf000_f000_fffe_0000 == 0) == abi::control_wf(x as nat),
{
    lemma2_to64();
    lemma2_to64_rest();
    assert(control::FAST == 0x1_0000) by (compute_only);
    assert((x & 0xffff) == x % 0x1_0000) by (bit_vector);
    assert((x & 0x1_0000 != 0) == ((x / 0x1_0000) % 2 == 1)) by (bit_vector);
    assert(((x >> 32u32) & 0xfff) == (x / 0x1_0000_0000) % 0x1000) by (bit_vector);
    assert(((x >> 48u32) & 0xfff) == (x / 0x1_0000_0000_0000) % 0x1000) by (bit_vector);
    let (c, f, n, s) = (x & 0xffff, x & 0x1_0000, (x >> 32u32) & 0xfff, (x >> 48u32) & 0xfff);
    assert(c <= 0xffff && (f == 0 || f == 0x1_0000) && n <= 0xfff && s <= 0xfff) by (bit_vector)
        requires
            c == x & 0xffff,
            f == x & 0x1_0000,
            n == (x >> 32u32) & 0xfff,
            s == (x >> 48u32) & 0xfff,
    ;
    assert((x & 0xf000_f000_fffe_0000 == 0) == (x == add(
        add(add(c, f), mul(n, 0x1_0000_0000)),
        mul(s, 0x1_0000_0000_0000),
    ))) by (bit_vector)
        requires
            c == x & 0xffff,
            f == x & 0x1_0000,
            n == (x >> 32u32) & 0xfff,
            s == (x >> 48u32) & 0xfff,
    ;
    assert(add(add(add(c, f), mul(n, 0x1_0000_0000)), mul(s, 0x1_0000_0000_0000)) == c + f + n
        * 0x1_0000_0000 + s * 0x1_0000_0000_0000);
}

/// An address is page aligned exactly when its bits below the page are clear.
pub(super) proof fn lemma_aligned(x: u64)
    ensures
        (x & 0xfff == 0) == (x as nat % 4096 == 0),
{
    assert((x & 0xfff == 0) == (x % 4096 == 0)) by (bit_vector);
}

/// Replacing the rep start index of well-formed control word `x` with `s` gives the control word
/// with `x`'s other fields and rep start index `s`.
pub(super) proof fn lemma_with_start(x: u64, s: u16)
    requires
        abi::control_wf(x as nat),
        s <= 0xfff,
    ensures
        ((x & 0xffff_ffff_ffff) | ((s as u64) << 48u64)) as nat == abi::control_word(
            abi::code(x as nat),
            abi::fast(x as nat),
            abi::rep_count(x as nat),
            s as nat,
        ),
{
    lemma_fields(x);
    lemma2_to64();
    lemma2_to64_rest();
    let t = s as u64;
    let (c, f, n) = (x & 0xffff, x & 0x1_0000, (x >> 32u32) & 0xfff);
    assert(c <= 0xffff && (f == 0 || f == 0x1_0000) && n <= 0xfff) by (bit_vector)
        requires
            c == x & 0xffff,
            f == x & 0x1_0000,
            n == (x >> 32u32) & 0xfff,
    ;
    assert(((x & 0xffff_ffff_ffff) | (t << 48u64)) == add(
        add(add(c, f), mul(n, 0x1_0000_0000)),
        mul(t, 0x1_0000_0000_0000),
    )) by (bit_vector)
        requires
            x & 0xf000_f000_fffe_0000 == 0,
            t <= 0xfff,
            c == x & 0xffff,
            f == x & 0x1_0000,
            n == (x >> 32u32) & 0xfff,
    ;
    assert(add(add(add(c, f), mul(n, 0x1_0000_0000)), mul(t, 0x1_0000_0000_0000)) == c + f + n
        * 0x1_0000_0000 + t * 0x1_0000_0000_0000);
}

} // verus!
