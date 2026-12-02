// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The state calls as hv's dispatcher hands them over: GET_VP_STATE and SET_VP_STATE, whose XSAVE
//! state is in root pages that the input lists, besides the VP's register page, which the decoding
//! reads as `Inputs::registers`, and the state's copy, which it reads as `Inputs::state`.
//!
//! Interim: both calls fail with `INVALID_PARAMETER` until hv-spec's XSAVE specs (#702) are in
//! this branch's base, and their contracts are trusted until then.

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::hypercall::{Status, status as code};
#[cfg(verus_only)]
use hv_abi_verus::vp::call_code::{GET_VP_STATE, SET_VP_STATE};
#[cfg(verus_only)]
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
use hv_hypercall::page::Page;
#[cfg(verus_only)]
use hv_spec::abi::code as call_code;
#[cfg(verus_only)]
use hv_spec::abi::decode::{self, Inputs, value};
#[cfg(verus_only)]
use hv_spec::env::runs_settle;
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::invariant::inv;
use hv_spec::state::State;
use vstd::prelude::*;

use crate::partition::Partitions;
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};

verus! {

/// What a state call returns: what a register call does (`registers::Ran`), and the copy of the
/// state that SET_VP_STATE's decoding reads.
pub type StateRan = (
    Status,
    usize,
    Ghost<State>,
    Ghost<Output>,
    Ghost<State>,
    Ghost<State>,
    Ghost<Seq<u8>>,
    Ghost<Seq<u8>>,
);

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// GET_VP_STATE from input page `input`, from CPU `me`, into `output`: the XSAVE state of the
    /// VP that the header names, into the root pages that the input lists, and its size in the
    /// output page. It returns what GET_VP_REGISTERS does, and an empty state copy.
    #[verifier::external_body]
    pub fn get_vp_state_call(
        &mut self,
        pre: Ghost<State>,
        me: u32,
        input: &Page,
        output: &mut Page,
    ) -> (r: StateRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.2@),
            r.1 <= PAGE_SIZE,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_settle(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && i.state == r.7@ && call_code(i.rcx)
                    == value(GET_VP_STATE) ==> {
                    &&& simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@)
                    &&& simple_wrote(
                        r.4@,
                        i,
                        decode::vp::decode(r.4@, i),
                        r.0,
                        r.3@,
                        final(output)@,
                        r.1 as nat,
                    )
                },
    {
        let _ = (me, input, output);
        (
            code::INVALID_PARAMETER,
            0,
            pre,
            Ghost(Output::None),
            pre,
            pre,
            Ghost(Seq::empty()),
            Ghost(Seq::empty()),
        )
    }

    /// SET_VP_STATE from input page `input`, from CPU `me`: the XSAVE state of the VP that the
    /// header names, from the root pages that the input lists. It returns what GET_VP_STATE does,
    /// with no output, and the state copy that it decoded.
    #[verifier::external_body]
    pub fn set_vp_state_call(&mut self, pre: Ghost<State>, me: u32, input: &Page) -> (r: StateRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.2@),
            r.1 == 0,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_settle(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && i.state == r.7@ && call_code(i.rcx)
                    == value(SET_VP_STATE) ==> simple_ran(
                    r.4@,
                    r.5@,
                    #[trigger] decode::vp::decode(r.4@, i),
                    r.0,
                    r.3@,
                ),
    {
        let _ = (me, input);
        (
            code::INVALID_PARAMETER,
            0,
            pre,
            Ghost(Output::None),
            pre,
            pre,
            Ghost(Seq::empty()),
            Ghost(Seq::empty()),
        )
    }
}

} // verus!
