// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP calls but DispatchVp, and the translation, event, and policy calls (classes 2 to 4), as
//! hv's dispatcher hands them over (hv-hypercall's `VpCalls`). Each decodes its input page as
//! hv-spec's decoding does, and refuses an invalid field with `INVALID_PARAMETER` before the table
//! sees the call; the table's failures take the statuses of their reasons, as the other classes'
//! do.

use hv_abi_verus::event::interrupt_type;
use hv_abi_verus::hypercall::{Status, status as code};
use hv_abi_verus::policy::{HYPERCALL_POLICY_MAX, MSR_POLICY_MAX};
#[cfg(verus_only)]
use hv_abi_verus::{
    event::call_code::ASSERT_INTERRUPT,
    policy::call_code::{SET_HYPERCALL_POLICY, SET_MSR_POLICY},
    vp::call_code::CREATE_VP,
};
#[cfg(verus_only)]
use hv_hypercall::call::spec::simple_ran;
use hv_hypercall::page::{Page, read_u16, read_u32, read_u64};
#[cfg(verus_only)]
use hv_spec::abi::code as call_code;
#[cfg(verus_only)]
use hv_spec::abi::decode::{self, Inputs, le_u16, le_u32, le_u64, value};
#[cfg(verus_only)]
use hv_spec::hypercall::partition::handleable_msrs;
#[cfg(verus_only)]
use hv_spec::hypercall::{Call, Output};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
use hv_spec::state::State;
use vstd::prelude::*;

#[cfg(verus_only)]
use super::spec::{range_at, result_status};
use super::status;
use crate::partition::{Error, Partitions};
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// The ABI status of result `r` of a call without an output.
fn status_of(r: Result<(), Error>) -> (st: Status)
    ensures
        st == result_status(r),
{
    match r {
        Ok(()) => code::SUCCESS,
        Err(e) => status(e),
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// CREATE_VP from input page `input`: the VP that the header names, and its run page's frames
    /// at offsets 16 and 24, which must differ; the flags at 12 must be zero.
    pub fn create_vp_call(&mut self, pre: Ghost<State>, input: &Page) -> (r: (Status, Ghost<State>))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(CREATE_VP) ==> simple_ran(
                    pre@,
                    r.1@,
                    #[trigger] decode::vp::decode(pre@, i),
                    r.0,
                    Output::None,
                ),
    {
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let run_page = [read_u64(input, 16), read_u64(input, 24)];
        if read_u32(input, 12) != 0 || run_page[0] == run_page[1] {
            return (code::INVALID_PARAMETER, pre);
        }
        proof {
            proofs::lemma_max_vps();
        }
        let (r, post) = self.create_vp(p, index, run_page, pre);
        proof {
            let v = VpRef { partition: p as nat, index: index as nat };
            let pages = set![run_page[0] as nat, run_page[1] as nat];
            proofs::lemma_create_refused(pre@, v, pages, r);
            proofs::lemma_ran(pre@, post@, Call::CreateVp { vp: v, run_page: pages }, r);
        }
        (status_of(r), post)
    }

    /// ASSERT_INTERRUPT from input page `input`: the VP that the header names, and the event's type
    /// at offset 12 and vector at 16: a fixed interrupt's vector, 16 to 255, or zero for an NMI,
    /// which the model calls vector 2; the reserved field at 20 must be zero.
    pub fn assert_interrupt_call(&mut self, pre: Ghost<State>, input: &Page) -> (r: (
        Status,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(ASSERT_INTERRUPT) ==> simple_ran(
                    pre@,
                    r.1@,
                    #[trigger] decode::event::decode(i),
                    r.0,
                    Output::None,
                ),
    {
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (kind, vector) = (read_u32(input, 12), read_u32(input, 16));
        let fixed = kind == interrupt_type::FIXED.0 && (16..=255).contains(&vector);
        let nmi = kind == interrupt_type::NMI.0 && vector == 0;
        if read_u32(input, 20) != 0 || !(fixed || nmi) {
            return (code::INVALID_PARAMETER, pre);
        }
        let vector = if nmi {
            2
        } else {
            vector
        };
        let (r, post) = self.assert_interrupt(p, index, vector, pre);
        proof {
            let v = VpRef { partition: p as nat, index: index as nat };
            proofs::lemma_ran(
                pre@,
                post@,
                Call::AssertInterrupt { vp: v, vector: vector as nat },
                r,
            );
        }
        (status_of(r), post)
    }

    /// SET_MSR_POLICY from input page `input`: the child at offset 0, and as many MSR ranges after
    /// the header as the count at 8 says, up to `MSR_POLICY_MAX`, each from its first MSR to its
    /// last, which can't be below the first; the reserved field at 12 must be zero.
    pub fn msr_policy_call(&mut self, pre: Ghost<State>, input: &Page) -> (r: (
        Status,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
            V::handleable() == handleable_msrs(),
        ensures
            final(self).refines(r.1@),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(SET_MSR_POLICY) ==> simple_ran(
                    pre@,
                    r.1@,
                    #[trigger] decode::policy::decode(i),
                    r.0,
                    Output::None,
                ),
    {
        let count = read_u32(input, 8);
        if read_u32(input, 12) != 0 || count > MSR_POLICY_MAX {
            return (code::INVALID_PARAMETER, pre);
        }
        let mut ranges = [(0u32, 0u32);MSR_POLICY_MAX as usize];
        let mut k: usize = 0;
        while k < count as usize
            invariant
                self.refines(pre@),
                count == le_u32(input@, 8),
                le_u32(input@, 12) == 0,
                count <= MSR_POLICY_MAX,
                k <= count,
                ranges@.len() == MSR_POLICY_MAX,
                forall|j: int|
                    0 <= j < k ==> #[trigger] ranges@[j] == range_at(input@, j) && ranges@[j].0
                        <= ranges@[j].1,
            decreases count - k,
        {
            let (first, last) = (read_u32(input, 16 + 8 * k), read_u32(input, 16 + 8 * k + 4));
            if last < first {
                proof {
                    assert(le_u32(input@, 16 + 8 * k + 4) < le_u32(input@, 16 + 8 * k));
                }
                return (code::INVALID_PARAMETER, pre);
            }
            ranges[k] = (first, last);
            k += 1;
        }
        let all: &[(u32, u32)] = &ranges;
        let ranges = &all[..count as usize];
        proof {
            proofs::lemma_msr_ranges(input@, all@, count as nat);
            assert forall|k: int| 0 <= k < count implies !(#[trigger] le_u32(input@, 16 + 8 * k + 4)
                < le_u32(input@, 16 + 8 * k)) by {
                assert(all@[k] == range_at(input@, k));
            }
        }
        let (r, post) = self.set_msr_policy(read_u64(input, 0), ranges, pre);
        proof {
            let msrs = decode::policy::msr_ranges(input@, count as nat);
            let call = Call::SetMsrPolicy { partition: le_u64(input@, 0) as nat, msrs };
            proofs::lemma_ran(pre@, post@, call, r);
        }
        (status_of(r), post)
    }

    /// SET_HYPERCALL_POLICY from input page `input`: the child at offset 0, and as many TLFS call
    /// codes after the header, two bytes each, as the count at 8 says, up to
    /// `HYPERCALL_POLICY_MAX`; the reserved field at 12 must be zero.
    pub fn hypercall_policy_call(&mut self, pre: Ghost<State>, input: &Page) -> (r: (
        Status,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(SET_HYPERCALL_POLICY) ==> simple_ran(
                    pre@,
                    r.1@,
                    #[trigger] decode::policy::decode(i),
                    r.0,
                    Output::None,
                ),
    {
        let count = read_u32(input, 8);
        if read_u32(input, 12) != 0 || count > HYPERCALL_POLICY_MAX {
            return (code::INVALID_PARAMETER, pre);
        }
        let mut codes = [0u16;HYPERCALL_POLICY_MAX as usize];
        let mut k: usize = 0;
        while k < count as usize
            invariant
                self.refines(pre@),
                count == le_u32(input@, 8),
                le_u32(input@, 12) == 0,
                count <= HYPERCALL_POLICY_MAX,
                k <= count,
                codes@.len() == HYPERCALL_POLICY_MAX,
                forall|j: int| 0 <= j < k ==> #[trigger] codes@[j] == le_u16(input@, 16 + 2 * j),
            decreases count - k,
        {
            codes[k] = read_u16(input, 16 + 2 * k);
            k += 1;
        }
        let all: &[u16] = &codes;
        let codes = &all[..count as usize];
        proof {
            proofs::lemma_tlfs_codes(input@, all@, count as nat);
        }
        let (r, post) = self.set_hypercall_policy(read_u64(input, 0), codes, pre);
        proof {
            let codes = decode::policy::tlfs_codes(input@, count as nat);
            let call = Call::SetHypercallPolicy { partition: le_u64(input@, 0) as nat, codes };
            proofs::lemma_ran(pre@, post@, call, r);
        }
        (status_of(r), post)
    }
}

} // verus!
