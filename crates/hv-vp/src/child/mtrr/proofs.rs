// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::MTRR_MSRS;
use hv_spec::hypercall::fast_path::fast_msrs;
use hv_spec::hypercall::fast_path::proofs::lemma_mtrr_msrs;

use super::spec::answered;

verus! {

/// hv answers a child's accesses to MSR `m` in the run (`answered`) exactly when `m` is one of fast
/// path 5's MSRs (hv-spec's `fast_path::fast_msrs(5)`, hv-abi's `MTRR_MSRS`): the MSRs that a policy
/// holds only for a VMM that opts into the fast path.
pub proof fn lemma_answered(m: u32)
    ensures
        answered(m) == fast_msrs(5).contains(m as nat),
{
    reveal(answered);
    lemma_mtrr_msrs();
    if fast_msrs(5).contains(m as nat) {
        let j = choose|j: int| 0 <= j < MTRR_MSRS@.len() && MTRR_MSRS@[j] as nat == m as nat;
        assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4 || j == 5 || j == 6 || j == 7 || j
            == 8 || j == 9 || j == 10 || j == 11 || j == 12 || j == 13 || j == 14 || j == 15 || j
            == 16 || j == 17 || j == 18 || j == 19 || j == 20 || j == 21 || j == 22 || j == 23 || j
            == 24 || j == 25 || j == 26 || j == 27 || j == 28 || j == 29);
    }
    if answered(m) {
        let j: int = if m == 0xfe {
            0
        } else if 0x200 <= m <= 0x20f {
            m - 0x1ff
        } else if m == 0x250 {
            17
        } else if m == 0x258 || m == 0x259 {
            m - 0x258 + 18
        } else if 0x268 <= m <= 0x26f {
            m - 0x268 + 20
        } else if m == 0x2ff {
            28
        } else {
            29
        };
        assert(0x200 <= m <= 0x20f ==> m == 0x200 || m == 0x201 || m == 0x202 || m == 0x203 || m
            == 0x204 || m == 0x205 || m == 0x206 || m == 0x207 || m == 0x208 || m == 0x209 || m
            == 0x20a || m == 0x20b || m == 0x20c || m == 0x20d || m == 0x20e || m == 0x20f);
        assert(0x268 <= m <= 0x26f ==> m == 0x268 || m == 0x269 || m == 0x26a || m == 0x26b || m
            == 0x26c || m == 0x26d || m == 0x26e || m == 0x26f);
        assert(MTRR_MSRS@[j] == m);
        assert(fast_msrs(5).contains(MTRR_MSRS@[j] as nat));
    }
}

} // verus!
