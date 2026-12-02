// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The arithmetic behind the bump allocator's alignment.

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};
use vstd::prelude::*;

verus! {

/// Rounding `n` up to a multiple of `align` gives a multiple of `align`.
pub proof fn lemma_round_up(n: nat, align: nat)
    requires
        align > 0,
    ensures
        (n + if n % align == 0 {
            0
        } else {
            (align - n % align) as nat
        }) % align == 0,
{
    let (n, align) = (n as int, align as int);
    if n % align != 0 {
        lemma_fundamental_div_mod(n, align);
        lemma_mod_multiples_basic(n / align + 1, align);
        assert(n + (align - n % align) == (n / align + 1) * align) by (nonlinear_arith)
            requires
                n == align * (n / align) + n % align,
        ;
    }
}

} // verus!
