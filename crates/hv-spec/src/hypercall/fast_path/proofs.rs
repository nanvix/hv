// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::power2::{lemma_pow2_pos, lemma_pow2_unfold, lemma2_to64, pow2};
use vstd::prelude::*;

use super::*;

verus! {

/// Fast path `f`, which needs another, isn't one of those with MSRs, fast paths 0, 3, 4, and 5,
/// which need none, so it has no MSRs.
proof fn lemma_needing(f: nat, g: nat)
    requires
        needs(f, g),
    ensures
        f != 0 && f != 3 && f != 4 && f != 5,
        fast_msrs(f) == Set::<nat>::empty(),
{
    reveal(fast_msrs);
    lemma_pow2_pos(g);
    if f == 0 || f == 3 || f == 4 || f == 5 {
        assert(FAST_PATH_NEEDS@[f as int] == 0);
        assert(0nat / pow2(g) == 0) by (nonlinear_arith)
            requires
                pow2(g) > 0,
        ;
    }
}

/// A partition without a hypercall policy uses no fast path that needs another: such a fast path
/// has no MSRs, and none of its calls are in an empty policy.
pub proof fn lemma_needs_met_plain(part: Partition)
    requires
        part.hypercall_policy.is_empty(),
    ensures
        needs_met(part),
{
    assert forall|f: nat, g: nat| #[trigger] needs(f, g) && uses(part, f) implies uses(part, g) by {
        lemma_needing(f, g);
        if calls(f).subset_of(part.hypercall_policy) {
            assert(calls(f) =~= Set::<nat>::empty());
        }
    }
}

/// Fast path 5's MSRs are those of hv-abi's list of them, `MTRR_MSRS`: each MSR of the list, and
/// only those.
pub proof fn lemma_mtrr_msrs()
    ensures
        forall|j: int|
            0 <= j < MTRR_MSRS@.len() ==> #[trigger] fast_msrs(5).contains(MTRR_MSRS@[j] as nat),
        forall|m: nat| #[trigger]
            fast_msrs(5).contains(m) ==> exists|j: int|
                0 <= j < MTRR_MSRS@.len() && MTRR_MSRS@[j] as nat == m,
{
    reveal(mtrr_msrs);
    reveal(fast_msrs);
    let list = MTRR_MSRS@.map_values(|m: u32| m as nat);
    list.to_set_ensures();
    assert forall|j: int| 0 <= j < MTRR_MSRS@.len() implies #[trigger] fast_msrs(5).contains(
        MTRR_MSRS@[j] as nat,
    ) by {
        assert(list[j] == MTRR_MSRS@[j] as nat);
        assert(list.contains(list[j]));
    }
    assert forall|m: nat| #[trigger] fast_msrs(5).contains(m) implies exists|j: int|
        0 <= j < MTRR_MSRS@.len() && MTRR_MSRS@[j] as nat == m by {
        let j = choose|j: int| 0 <= j < list.len() && list[j] == m;
        assert(MTRR_MSRS@[j] as nat == m);
    }
}

/// The remote TLB flush's calls (fast path 1) are the four of its hv-abi list, and none of them is
/// a call of fast path 2, the IPIs, which has some.
pub proof fn lemma_flush_calls()
    ensures
        forall|c: nat| #[trigger]
            calls(1).contains(c) <==> exists|j: int|
                0 <= j < 4 && c == REMOTE_FLUSH_HYPERCALLS@[j] as nat,
        calls(1).disjoint(calls(2)),
        !calls(2).is_empty(),
{
    let flush = REMOTE_FLUSH_HYPERCALLS@.map_values(|c: u16| c as nat);
    let ipis = IPI_HYPERCALLS@.map_values(|c: u16| c as nat);
    flush.to_set_ensures();
    ipis.to_set_ensures();
    assert forall|c: nat| #[trigger]
        calls(1).contains(c) <==> exists|j: int|
            0 <= j < 4 && c == REMOTE_FLUSH_HYPERCALLS@[j] as nat by {
        if calls(1).contains(c) {
            let j = choose|j: int| 0 <= j < flush.len() && flush[j] == c;
            assert(c == REMOTE_FLUSH_HYPERCALLS@[j] as nat);
        }
        if exists|j: int| 0 <= j < 4 && c == REMOTE_FLUSH_HYPERCALLS@[j] as nat {
            let j = choose|j: int| 0 <= j < 4 && c == REMOTE_FLUSH_HYPERCALLS@[j] as nat;
            assert(flush[j] == c);
        }
    }
    assert(calls(2).contains(ipis[0]));
    assert forall|c: nat| !(calls(1).contains(c) && calls(2).contains(c)) by {
        if calls(2).contains(c) {
            let j = choose|j: int| 0 <= j < ipis.len() && ipis[j] == c;
            assert(c == 0x000b || c == 0x0015);
        }
    }
}

/// A partition whose hypercall policy is the remote TLB flush's calls, or none, meets every fast
/// path's needs exactly when, with the flush's calls, its MSR policy holds the hypercall page's
/// MSRs: fast path 1 needs the hypercall page, which a partition uses only by its MSRs, and no
/// other fast path that needs another is in use.
pub proof fn lemma_needs_met_flush(part: Partition)
    requires
        part.hypercall_policy == calls(1) || part.hypercall_policy.is_empty(),
    ensures
        part.hypercall_policy.is_empty() ==> needs_met(part),
        part.hypercall_policy == calls(1) ==> needs_met(part) == page_msrs().subset_of(
            part.policy.msrs,
        ),
{
    reveal(fast_msrs);
    lemma_flush_calls();
    assert(calls(1).contains(REMOTE_FLUSH_HYPERCALLS@[0] as nat));
    if part.hypercall_policy.is_empty() {
        lemma_needs_met_plain(part);
    } else {
        lemma2_to64();
        assert(calls(0) =~= Set::<nat>::empty());
        assert(msrs(0).contains(HYPERCALL_PAGE_MSRS@[0] as nat)) by {
            HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat).to_set_ensures();
            assert(HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat)[0]
                == HYPERCALL_PAGE_MSRS@[0] as nat);
        }
        assert(needs(1, 0) && uses(part, 1));
        if page_msrs().subset_of(part.policy.msrs) {
            assert forall|f: nat, g: nat| #[trigger] needs(f, g) && uses(part, f) implies uses(
                part,
                g,
            ) by {
                lemma_needing(f, g);
                if f == 2 {
                    assert(calls(2).disjoint(part.hypercall_policy));
                } else if f != 1 {
                    assert(calls(f) =~= Set::<nat>::empty());
                }
                if g != 0 {
                    lemma_pow2_pos((g - 1) as nat);
                    lemma_pow2_unfold(g);
                    assert(1nat / pow2(g) == 0) by (nonlinear_arith)
                        requires
                            pow2(g) == 2 * pow2((g - 1) as nat),
                            pow2((g - 1) as nat) > 0,
                    ;
                    assert(FAST_PATH_NEEDS@[1] == 1);
                }
            }
        }
    }
}

} // verus!
