// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::{lemma_basic_div, lemma_div_by_self, lemma_div_is_ordered};
use vstd::arithmetic::power2::{
    lemma_pow2_pos, lemma_pow2_strictly_increases, lemma2_to64, lemma2_to64_rest, pow2,
};
use vstd::bits::{lemma_u64_pow2_no_overflow, lemma_u64_shl_is_mul, lemma_u64_shr_is_div};
use vstd::prelude::*;

verus! {

/// 2^`w` is at least 2^64 for `w` from 64 up.
pub proof fn lemma_pow2_wide(w: nat)
    requires
        w >= 64,
    ensures
        pow2(w) >= 0x1_0000_0000_0000_0000,
{
    lemma2_to64();
    lemma2_to64_rest();
    if w > 64 {
        lemma_pow2_strictly_increases(64, w);
    }
}

/// `1 << s` is 2^`s`, a 64-bit value.
pub proof fn lemma_half(s: u64)
    requires
        s < 64,
    ensures
        (1u64 << s) as int == pow2(s as nat),
        0 < pow2(s as nat) < 0x1_0000_0000_0000_0000,
{
    lemma_u64_pow2_no_overflow(s as nat);
    lemma_u64_shl_is_mul(1, s);
}

/// `x >> width` is zero exactly when `x` is below 2^`width`.
pub proof fn lemma_below(x: u64, width: u64)
    requires
        width < 64,
    ensures
        (x >> width == 0) == ((x as int) < pow2(width as nat)),
{
    lemma_u64_shr_is_div(x, width);
    lemma_pow2_pos(width as nat);
    let p = pow2(width as nat) as int;
    if (x as int) < p {
        lemma_basic_div(x as int, p);
    } else {
        lemma_div_is_ordered(p, x as int, p);
        lemma_div_by_self(p);
    }
}

/// The fields of a pending interruption, `registers::interruption_valid`'s quotients, as bits.
pub proof fn lemma_interruption_fields(v: u64)
    ensures
        v % 2 == v & 1,
        (v / 2) % 8 == (v >> 1u64) & 7,
        ((v / 0x10) % 2 == 1) == (v & 0x10 != 0),
        (v / 0x20) % 0x10 == (v >> 5u64) & 0xf,
        (v / 0x200) % 0x80 == (v >> 9u64) & 0x7f,
        (v / 0x1_0000) % 0x1_0000 == (v >> 16u64) & 0xffff,
        v / 0x1_0000_0000 == v >> 32u64,
{
    assert(v % 2 == v & 1 && (v / 2) % 8 == (v >> 1u64) & 7 && ((v / 0x10) % 2 == 1) == (v & 0x10
        != 0)) by (bit_vector);
    assert((v / 0x20) % 0x10 == (v >> 5u64) & 0xf && (v / 0x200) % 0x80 == (v >> 9u64) & 0x7f)
        by (bit_vector);
    assert((v / 0x1_0000) % 0x1_0000 == (v >> 16u64) & 0xffff && v / 0x1_0000_0000 == v >> 32u64)
        by (bit_vector);
}

/// The fields of a pending exception event, `registers::exception_valid`'s quotients, as bits.
pub proof fn lemma_exception_fields(value: u128)
    ensures
        value % 2 == value & 1,
        (value / 2) % 0x80 == (value >> 1u128) & 0x7f,
        ((value / 0x100) % 2 == 1) == (value & 0x100 != 0),
        (value / 0x200) % 0x80 == (value >> 9u128) & 0x7f,
        (value / 0x1_0000) % 0x1_0000 == (value >> 16u128) & 0xffff,
        (value / 0x1_0000_0000) % 0x1_0000_0000 == (value >> 32u128) & 0xffff_ffff,
        value / 0x1_0000_0000_0000_0000 == value >> 64u128,
{
    assert(value % 2 == value & 1 && (value / 2) % 0x80 == (value >> 1u128) & 0x7f) by (bit_vector);
    assert(((value / 0x100) % 2 == 1) == (value & 0x100 != 0) && (value / 0x200) % 0x80 == (value
        >> 9u128) & 0x7f) by (bit_vector);
    assert((value / 0x1_0000) % 0x1_0000 == (value >> 16u128) & 0xffff) by (bit_vector);
    assert((value / 0x1_0000_0000) % 0x1_0000_0000 == (value >> 32u128) & 0xffff_ffff)
        by (bit_vector);
    assert(value / 0x1_0000_0000_0000_0000 == value >> 64u128) by (bit_vector);
}

/// The fields of a segment register's value, `registers::segment_valid`'s quotients, as bits.
pub proof fn lemma_segment_fields(value: u128)
    ensures
        value % 0x1_0000_0000_0000_0000 == (value as u64) as u128,
        (value / 0x1_0000_0000_0000_0000) % 0x1_0000_0000 == ((value >> 64u128) as u32) as u128,
        value / 0x1_0000_0000_0000_0000_0000_0000_0000 == ((value >> 112u128) as u16) as u128,
        ({
            let a = (value >> 112u128) as u16;
            &&& ((a / 0x80) % 2 == 1) == (a & 0x80 != 0)
            &&& ((a / 0x100) % 0x10 == 0) == (a & 0xf00 == 0)
            &&& (a / 0x8000 == 1) == (a & 0x8000 != 0)
        }),
        ({
            let l = (value >> 64u128) as u32;
            &&& (l % 0x1000 != 0xfff) == (l & 0xfff != 0xfff)
            &&& (l / 0x10_0000 != 0) == (l >> 20u32 != 0)
        }),
{
    assert(value % 0x1_0000_0000_0000_0000 == (value as u64) as u128) by (bit_vector);
    assert((value / 0x1_0000_0000_0000_0000) % 0x1_0000_0000 == ((value >> 64u128) as u32) as u128)
        by (bit_vector);
    assert(value / 0x1_0000_0000_0000_0000_0000_0000_0000 == ((value >> 112u128) as u16) as u128)
        by (bit_vector);
    let a = (value >> 112u128) as u16;
    assert(((a / 0x80) % 2 == 1) == (a & 0x80 != 0) && ((a / 0x100) % 0x10 == 0) == (a & 0xf00 == 0)
        && (a / 0x8000 == 1) == (a & 0x8000 != 0)) by (bit_vector);
    let l = (value >> 64u128) as u32;
    assert((l % 0x1000 != 0xfff) == (l & 0xfff != 0xfff) && (l / 0x10_0000 != 0) == (l >> 20u32
        != 0)) by (bit_vector);
}

/// The fields of a table register's value, `registers::table_valid`'s quotients, as bits.
pub proof fn lemma_table_fields(value: u128)
    ensures
        (value % 0x1_0000_0000_0000 == 0) == (value & 0xffff_ffff_ffff == 0),
        value / 0x1_0000_0000_0000_0000 == ((value >> 64u128) as u64) as u128,
{
    assert((value % 0x1_0000_0000_0000 == 0) == (value & 0xffff_ffff_ffff == 0)) by (bit_vector);
    assert(value / 0x1_0000_0000_0000_0000 == ((value >> 64u128) as u64) as u128) by (bit_vector);
}

} // verus!
