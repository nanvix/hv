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

/// `scaled_up`'s arithmetic doesn't overflow, and its time is at most one above the clock's at
/// `tsc`, at least the clock's at every TSC up to `tsc`, and above the clock's at every one before.
pub(super) proof fn lemma_scaled_up(tsc: u64, scale: u64)
    ensures
        tsc * scale + (TWO_64 - 1) <= u128::MAX,
        ({
            let t = spec_scaled_up(tsc as nat, scale as nat);
            &&& t <= u64::MAX
            &&& t <= spec_scaled(tsc as nat, scale as nat) + 1
            &&& forall|u: u64| u <= tsc ==> #[trigger] spec_scaled(u as nat, scale as nat) <= t
            &&& scale != 0 ==> forall|u: u64|
                t <= #[trigger] spec_scaled(u as nat, scale as nat) ==> tsc <= u
        }),
{
    let (r, product) = (TWO_64 as int, tsc * scale);
    let t = (product + (r - 1)) / r;
    assert(product + (r - 1) <= u128::MAX && product + (r - 1) < r * r) by (nonlinear_arith)
        requires
            product == tsc * scale,
            tsc <= u64::MAX,
            scale <= u64::MAX,
            r == 0x1_0000_0000_0000_0000,
    ;
    lemma_at_least(product + (r - 1), r, 0);
    lemma_at_least(product + (r - 1), r, r);
    // So `t * r` is the product or more, and less than `r` above it.
    lemma_at_least(product + (r - 1), r, t);
    lemma_at_least(product + (r - 1), r, t + 1);
    assert((t + 1) * r == t * r + r && (t - 1) * r == t * r - r) by (nonlinear_arith);
    lemma_at_least(product, r, t - 1);
    assert forall|u: u64| u <= tsc implies #[trigger] spec_scaled(u as nat, scale as nat) <= t by {
        lemma_at_least(u * scale, r, t + 1);
        assert(u * scale <= product) by (nonlinear_arith)
            requires
                product == tsc * scale,
                u <= tsc,
        ;
    }
    if scale != 0 {
        assert forall|u: u64| t <= #[trigger] spec_scaled(u as nat, scale as nat) implies tsc
            <= u by {
            lemma_at_least(u * scale, r, t);
            assert(tsc <= u) by (nonlinear_arith)
                requires
                    tsc * scale <= u * scale,
                    0 < scale,
            ;
        }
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
