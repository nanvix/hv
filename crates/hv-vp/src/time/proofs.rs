// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
use vstd::prelude::*;

use super::*;

verus! {

/// The product of two 64-bit values fits in 128 bits, and shifted down by 64 bits, in 64.
pub(super) proof fn lemma_product(tsc: u64, scale: u64)
    ensures
        tsc as nat * scale as nat <= u128::MAX,
        tsc as nat * scale as nat / TWO_64 as nat <= u64::MAX,
{
    assert(tsc as nat * scale as nat <= u128::MAX) by (nonlinear_arith)
        requires
            tsc <= u64::MAX,
            scale <= u64::MAX,
    ;
    assert(tsc as nat * scale as nat / 0x1_0000_0000_0000_0000 <= u64::MAX) by (nonlinear_arith)
        requires
            tsc <= u64::MAX,
            scale <= u64::MAX,
    ;
}

/// A quotient is at least `n` exactly if the dividend is at least `n` times the divisor.
proof fn lemma_at_least(dividend: int, divisor: int, n: int)
    requires
        0 < divisor,
    ensures
        n <= dividend / divisor <==> n * divisor <= dividend,
{
    let q = dividend / divisor;
    lemma_fundamental_div_mod(dividend, divisor);
    lemma_mod_bound(dividend, divisor);
    if n <= q {
        assert(n * divisor <= divisor * q) by (nonlinear_arith)
            requires
                n <= q,
                0 < divisor,
        ;
    } else {
        assert(divisor * q + divisor <= n * divisor) by (nonlinear_arith)
            requires
                q + 1 <= n,
                0 < divisor,
        ;
    }
}

/// For a time below the scale, `reached_at`'s arithmetic doesn't overflow, and gives the first TSC
/// value at which the clock has reached it.
pub(super) proof fn lemma_reached_at(time: u128, scale: u64)
    requires
        0 < time < scale,
    ensures
        time * TWO_64 + (scale - 1) <= u128::MAX,
        ({
            let first = (time * TWO_64 + (scale - 1)) / scale as int;
            &&& first <= u64::MAX
            &&& forall|tsc: u64|
                first <= tsc <==> time as nat <= #[trigger] spec_scaled(tsc as nat, scale as nat)
        }),
{
    let (product, s) = (time * TWO_64, scale as int);
    let first = (product + (s - 1)) / s;
    assert forall|tsc: u64|
        first <= tsc <==> time as nat <= #[trigger] spec_scaled(tsc as nat, scale as nat) by {
        lemma_at_least(product + (s - 1), s, tsc + 1);
        lemma_at_least(tsc * s, TWO_64 as int, time as int);
        assert((tsc + 1) * s == tsc * s + s) by (nonlinear_arith);
    }
    lemma_at_least(product + (s - 1), s, TWO_64 as int);
}

/// The clock doesn't reach a time of at least its scale, but for 0.
pub(super) proof fn lemma_never_reached(time: u128, scale: u64)
    requires
        0 < time,
        scale <= time,
    ensures
        forall|tsc: u64| #[trigger] spec_scaled(tsc as nat, scale as nat) < time as nat,
{
    assert forall|tsc: u64| #[trigger] spec_scaled(tsc as nat, scale as nat) < time as nat by {
        lemma_at_least(tsc * scale, TWO_64 as int, time as int);
        assert(tsc * scale <= u64::MAX * scale) by (nonlinear_arith)
            requires
                tsc <= u64::MAX,
        ;
    }
}

} // verus!
