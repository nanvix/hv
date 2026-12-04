// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's VPs may hold and see: so far, the MSRs that hv can handle for a child, the
//! policy words that the directory keeps of them, checks of single register values (`values`), and
//! the CPUID results that hv can virtualize and accepts (`cpuid`).

use vstd::prelude::*;

use hv_abi_verus::policy::HANDLEABLE_MSRS;
#[cfg(verus_only)]
use hv_partition::ports::spec::msr_set;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::handleable_msrs;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::proofs::lemma_handleable_msrs;
#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::*;

pub mod cpuid;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
pub mod values;

pub use cpuid::{allowed, supported};

verus! {

/// Whether hv can handle every MSR from `first` to `last`.
pub fn handles(first: u32, last: u32) -> (r: bool)
    requires
        first <= last,
    ensures
        r == forall|m: nat| first <= m <= last ==> #[trigger] handleable_msrs().contains(m),
{
    let mut m = first;
    loop
        invariant
            first <= m <= last,
            forall|x: nat| first <= x < m ==> #[trigger] handleable_msrs().contains(x),
        decreases last - m,
    {
        if !handleable(m) {
            return false;
        } else if m == last {
            return true;
        }
        m += 1;
    }
}

/// Whether hv can handle MSR `m`.
fn handleable(m: u32) -> (r: bool)
    ensures
        r == handleable_msrs().contains(m as nat),
{
    let mut k: usize = 0;
    while k < HANDLEABLE_MSRS.len()
        invariant
            k <= HANDLEABLE_MSRS@.len(),
            forall|j: int| 0 <= j < k ==> HANDLEABLE_MSRS@[j] != m,
        decreases HANDLEABLE_MSRS@.len() - k,
    {
        if HANDLEABLE_MSRS[k] == m {
            proof {
                lemma_handleable_msrs(m as nat);
                assert(HANDLEABLE_MSRS@[k as int] as nat == m as nat);
            }
            return true;
        }
        k += 1;
    }
    proof {
        lemma_handleable_msrs(m as nat);
    }
    false
}

/// The policy word of a new child, which holds every MSR that hv can handle (hv-abi's default
/// policy): a bit for each of hv-abi's `HANDLEABLE_MSRS`.
pub fn all() -> (w: u64)
    ensures
        policy_holds(w, handleable_msrs()),
{
    let mut w: u64 = 0;
    let mut k: usize = 0;
    proof {
        assert(0u64 >> 0u64 == 0) by (bit_vector);
    }
    while k < HANDLEABLE_MSRS.len()
        invariant
            k <= HANDLEABLE_MSRS@.len() <= 64,
            w >> k as u64 == 0,
            forall|j: int| 0 <= j < k ==> #[trigger] bit_holds(w, j, handleable_msrs()),
        decreases HANDLEABLE_MSRS@.len() - k,
    {
        let ghost before = w;
        w |= 1 << k as u64;
        proof {
            lemma_handleable_msrs(HANDLEABLE_MSRS@[k as int] as nat);
            lemma_bits_step(before, w, k as u64, true, handleable_msrs());
        }
        k += 1;
    }
    w
}

/// The policy word of the MSRs of `ranges`, each from its first MSR to its last: bit `k` for
/// hv-abi's `HANDLEABLE_MSRS[k]` if a range holds it.
pub fn bits(ranges: &[(u32, u32)]) -> (w: u64)
    ensures
        policy_holds(w, msr_set(ranges@)),
{
    let mut w: u64 = 0;
    let mut k: usize = 0;
    proof {
        assert(0u64 >> 0u64 == 0) by (bit_vector);
    }
    while k < HANDLEABLE_MSRS.len()
        invariant
            k <= HANDLEABLE_MSRS@.len() <= 64,
            w >> k as u64 == 0,
            forall|j: int| 0 <= j < k ==> #[trigger] bit_holds(w, j, msr_set(ranges@)),
        decreases HANDLEABLE_MSRS@.len() - k,
    {
        let held = holds(ranges, HANDLEABLE_MSRS[k]);
        let ghost before = w;
        if held {
            w |= 1 << k as u64;
        }
        proof {
            lemma_bits_step(before, w, k as u64, held, msr_set(ranges@));
        }
        k += 1;
    }
    w
}

/// Whether a range of `ranges` holds MSR `m`.
fn holds(ranges: &[(u32, u32)], m: u32) -> (r: bool)
    ensures
        r == msr_set(ranges@).contains(m as nat),
{
    let mut found = false;
    let mut r: usize = 0;
    while r < ranges.len()
        invariant
            r <= ranges.len(),
            found == msr_set(ranges@.take(r as int)).contains(m as nat),
        decreases ranges.len() - r,
    {
        proof {
            lemma_msr_set_take(ranges@, r as int);
        }
        if ranges[r].0 <= m && m <= ranges[r].1 {
            found = true;
        }
        r += 1;
    }
    proof {
        assert(ranges@.take(ranges.len() as int) =~= ranges@);
    }
    found
}

} // verus!
